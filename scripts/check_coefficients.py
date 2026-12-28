#!/usr/bin/env python3
"""Dyadic interval proof of the finite inequalities for boundary KdV.

Python standard library only. Each interval stores integers enclosing the
quantity after multiplication by SCALE. No floating-point operations occur.
Run without -O. All formulae use the signed frequency convention of the paper.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import factorial, isqrt

BITS = 4096
SCALE = 1 << BITS
SQUARES = 28
ORDER = 500


def ceildiv(n, d):
    return -((-n) // d)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = exact(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, int):
            if other < 0:
                return (-self) * (-other)
            return Interval(self.lo * other, self.hi * other)
        prod = [x * y for x in (self.lo, self.hi)
                for y in (other.lo, other.hi)]
        return Interval(min(prod) // SCALE, ceildiv(max(prod), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            if other < 0:
                return (-self) / (-other)
            assert other > 0
            return Interval(self.lo // other, ceildiv(self.hi, other))
        if other.hi < 0:
            return (-self) / (-other)
        assert other.lo > 0, "division interval contains zero"
        return self * Interval(SCALE**2 // other.hi, ceildiv(SCALE**2, other.lo))

    def __rtruediv__(self, other):
        return exact(other) / self

    def sqrt(self):
        assert self.lo >= 0
        return Interval(isqrt(self.lo * SCALE), isqrt(self.hi * SCALE) + 1)

    def positive(self):
        return self.lo > 0

    def bounds(self, digits=21):
        """Outward rounding to the requested number of decimal places."""
        assert (self.hi - self.lo) * 10**digits < SCALE
        def fmt(a):
            sign = "-" if a < 0 else ""
            whole, part = divmod(abs(a), 10**digits)
            return f"{sign}{whole}.{part:0{digits}d}"
        return ("[" + fmt(self.lo * 10**digits // SCALE) + ", "
                + fmt(ceildiv(self.hi * 10**digits, SCALE)) + "]")


def exact(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, int)
    return Interval(x * SCALE, x * SCALE)


def atan_reciprocal(m):
    """Alternating series with a final interval for the tail."""
    k, power, total = 0, m, exact(0)
    while (2 * k + 1) * power <= SCALE:
        total += exact((-1)**k) / ((2 * k + 1) * power)
        k += 1
        power *= m * m
    return total + Interval(-1, 1)


PI = 16 * atan_reciprocal(5) - 4 * atan_reciprocal(239)
ANGLE = 2 * PI / 3
ZERO, ONE = exact(0), exact(1)


@dataclass(frozen=True)
class Complex:
    real: Interval
    imag: Interval

    def __add__(self, other):
        return Complex(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Complex(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Complex(self.real * other.real - self.imag * other.imag,
                       self.real * other.imag + self.imag * other.real)

    def square_norm(self):
        return self.real * self.real + self.imag * self.imag


def propagator(N, t):
    """Compute exp(2 pi i M / 3), with M the scaled companion matrix."""
    r = 3 * N
    # Induced infinity norm is bounded by 1/2 after scaling.
    a = ANGLE / (1 << SQUARES)
    assert 2 * a.hi * max(1, abs(t) + r) <= SCALE
    # Remainder <= 2 * (1/2)^(ORDER+1) / (ORDER+1)! <= 2^(-BITS).
    assert SCALE <= (1 << ORDER) * factorial(ORDER + 1)
    term = [[exact(int(i == j)) for j in range(3)] for i in range(3)]
    real = [row[:] for row in term]
    imag = [[ZERO] * 3 for _ in range(3)]
    for k in range(1, ORDER + 1):
        # term <- (a/k) M term, before the factor i^k.
        last = [-t * term[0][j] + r * term[1][j] for j in range(3)]
        term = [[v * a / k for v in row] for row in (term[1], term[2], last)]
        dest = imag if k % 2 else real
        for i in range(3):
            for j in range(3):
                dest[i][j] += term[i][j] if k % 4 < 2 else -term[i][j]
    tail = Interval(-1, 1)
    E = [[Complex(real[i][j] + tail, imag[i][j] + tail)
          for j in range(3)] for i in range(3)]
    for _ in range(SQUARES):
        E = [[sum((E[i][k] * E[k][j] for k in range(3)), Complex(ZERO, ZERO))
              for j in range(3)] for i in range(3)]
    return E


def gamma_squared(N, t):
    """Squared modulus of h_x(0). Put xi=x/rho, rho^2=3N."""
    E = propagator(N, t)
    alpha = (Complex(ONE, ZERO) if t % 3 == 0 else
             Complex(-ONE / 2, exact(3).sqrt() * (1 if t % 3 == 2 else -1) / 2))
    det = E[0][1] * E[1][2] - E[0][2] * E[1][1]
    num = (E[0][0] - alpha) * E[1][2] - E[0][2] * E[1][0]
    assert det.square_norm().positive() and num.square_norm().positive()
    return num.square_norm() / det.square_norm() / (3 * N)


def pairs(N):
    """All positive pairs with k>=l in increasing k order."""
    for k in range(1, isqrt(N) + 1):
        D = 4 * N - 3 * k**2
        r = isqrt(D)
        if r * r == D and k < r <= 3 * k and (r - k) % 2 == 0:
            yield k, (r - k) // 2


def P(k, l):
    return (2 * k + l) * (k - l) * (k + 2 * l)


def frequencies(N, expected):
    data = list(pairs(N))
    assert data == expected
    pos = [P(*pair) for pair in data if P(*pair) > 0]
    signed = sorted({P(*pair) * sign for pair in data for sign in (-1, 1)})
    assert len(signed) == 2 * len(pos) + (len(data) - len(pos))
    sums = {}
    for p, q in combinations_with_replacement(signed, 2):
        if p + q > 0:
            assert p + q not in sums, "nontrivial four-frequency relation"
            sums[p + q] = (p, q)
    print(f"\nN={N}, k>=l pairs={data}, signed numerators={signed}")
    print(f"dimension={len(signed)}, distinct positive sums={len(sums)}")
    return pos, (0 in signed)


def coefficients(N, expected):
    pos, stationary = frequencies(N, expected)
    size = len(pos)
    r = 3 * N
    L2 = r * ANGLE * ANGLE
    C = [[ZERO] * size for _ in pos]
    d2 = [exact(4 * r**3) / (p * p) - 27 for p in pos]
    b = [(4 - exact(27 * p * p) / r**3) / 36 for p in pos]
    for i, p in enumerate(pos):
        for j in range(i + 1):
            q = pos[j]
            for t in ([q] if i == j else [q, -q]):
                G = gamma_squared(N, p + t)
                print(f" |Gamma|^2 for numerator {p+t} = {G.bounds()}")
                loss = G * d2[i] * d2[j] / L2 / 72
                if i == j:
                    C[i][i] = loss / 36
                else:
                    loss = loss / 9
                    C[i][j] += loss * p / (p + t)
                    C[j][i] += loss * t / (p + t)
    for i, row in enumerate(C):
        assert C[i][i].positive()
        print(f" b[{i+1}] = {b[i].bounds()}")
        for j, entry in enumerate(row):
            print(f" C[{i+1},{j+1}] = {entry.bounds()}")
        print(" pure norm coefficient =", (1 / C[i][i]).sqrt().bounds(15))
    if size == 1 and stationary:
        assert (b[0] - 2 * C[0][0]).positive()
        mixed = (9 + (1 - 9 * b[0]) / C[0][0]).sqrt()
        print(" mixed norm coefficient =", mixed.bounds(15))
    if size == 2:
        a, beta = C[0]
        c, d = C[1]
        for X in ([0, 9] if stationary else [0]):
            g, h = [1 - X * bi for bi in b]
            det = a * d - beta * c
            u, v = (g * d - beta * h) / det, (a * h - c * g) / det
            print(f" X={X}, two-coordinate linear solution", u.bounds(13), v.bounds(13))
            print(" single-pair norm coefficients", (X + g / a).sqrt().bounds(13),
                  (X + h / d).sqrt().bounds(13))
            if u.positive() and v.positive():
                print(" coexistence norm coefficient", (X + u + v).sqrt().bounds(13))
            else:
                assert min(u.hi, v.hi) < 0
            if N == 91:
                assert (-beta).positive() and c.positive() and u.positive() and v.positive()
    if N == 27979:
        verify_cycle(C)


def verify_cycle(C):
    D = [C[i][i] for i in range(3)]
    assert (D[0] - D[1]).positive() and (D[1] - D[2]).positive()
    R = [[1 - v / D[j] for j, v in enumerate(row)] for row in C]
    ratio = ONE
    for i, j in ((0, 2), (2, 1), (1, 0)):
        average = (C[i][j] + C[j][i]) / 2
        assert (D[0] - average).positive() and (average - D[2]).positive()
        gain, loss = R[j][i], -R[i][j]
        assert gain.positive() and loss.positive()
        ratio = ratio * loss / gain
        print(f" directed edge {i+1}->{j+1}, gain={gain.bounds(13)}, loss={loss.bounds(13)}")
    assert (100 * ratio - 156).positive() and (157 - 100 * ratio).positive()
    print(" product ratio =", ratio.bounds(15))


def verify_resonance():
    N = 447811
    data = [(450, 319), (471, 295), (565, 174), (594, 131)]
    assert all(pair in list(pairs(N)) for pair in data)
    t = [P(*pair) for pair in data]
    assert t[0] + t[3] == t[1] + t[2] == 696498264
    assert (t[0] + t[3])**2 > 4 * N**3
    print(f"\nN={N}, witness={data}, numerators={t}, same sum above cutoff")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(f"Dyadic interval certificate, bits={BITS}, squares={SQUARES}, order={ORDER}")
    print("pi =", PI.bounds(30))
    for N, expected in [
        (7, [(2, 1)]), (21, [(4, 1)]), (147, [(7, 7), (11, 2)]),
        (91, [(6, 5), (9, 1)]), (273, [(11, 8), (16, 1)]),
        (7203, [(49, 49), (71, 23), (77, 14)]),
        (27979, [(103, 90), (145, 38), (147, 35)]),
    ]:
        coefficients(N, expected)
    verify_resonance()
    print("PASS")
