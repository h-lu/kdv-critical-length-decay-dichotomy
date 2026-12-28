#!/usr/bin/env python3
"""Cross-check the exchange coefficients using the spatial integrals.

This uses dyadic interval primitives and the bisection and bounded
exponential routines only. The complementary boundary problem is solved
column by column. No energy splitting ratio p/(p+s) is used for C.
A separate calculation treats an integer root and a resonant quartet.
"""
from fractions import Fraction
from itertools import permutations, combinations_with_replacement
from pathlib import Path
import re

from check_coefficients import (SCALE, Complex, Interval, ZERO, ONE, exact,
                                ANGLE, pairs, P, ceildiv)
from check_cycles import endpoint, negative_root

ROOT = Path(__file__).resolve().parents[1] / "evidence"
Z = Complex(ZERO, ZERO)
UNIT = Complex(ONE, ZERO)
I = Complex(ZERO, ONE)


def real(v):
    return Complex(exact(v), ZERO)


def div(x, y):
    z = x * conj(y)
    norm = y.square_norm()
    assert norm.positive()
    return Complex(z.real / norm, z.imag / norm)


def conj(z):
    return Complex(z.real, -z.imag)


def det(rows):
    total = Z
    for perm in permutations(range(3)):
        count = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        term = UNIT
        for i in range(3):
            term *= rows[i][perm[i]]
        total = total-term if count % 2 else total+term
    return total


def phase(t):
    # exp(-2*pi*i*t/3)
    return endpoint(real(-t))


def homogeneous(N, t):
    """Return root, left and right values for each term of h, plus Gamma."""
    assert t > 0
    neg = negative_root(N, t)
    disc = 12*N - 3*neg*neg
    root = real(disc.sqrt()) if disc.positive() else Complex(ZERO, (-disc).sqrt())
    roots = [real(neg), (real(-neg)+root)*real(ONE/2),
             (real(-neg)-root)*real(ONE/2)]
    left = [UNIT if r.imag.lo >= 0 else endpoint(Z-r) for r in roots]
    right = [endpoint(r) if r.imag.lo >= 0 else UNIT for r in roots]
    rows = [left, right, [r*x for r, x in zip(roots, right)]]
    rhs = [Z-UNIT, Z-phase(t), Z]
    determinant = det(rows)
    terms = []
    for j, r in enumerate(roots):
        modified = [row[:] for row in rows]
        for i in range(3):
            modified[i][j] = rhs[i]
        weight = div(det(modified), determinant)
        terms.append((r, left[j]*weight, right[j]*weight))
    trace = div(I*sum((r*l for r, l, _ in terms), Z), real(exact(3*N).sqrt()))
    assert trace.square_norm().positive()
    return terms, trace


def signed_mode(kl, sign):
    k, l = kl
    r = [-2*k-l, k-l, k+2*l]
    numerators = [r[(i+2) % 3] - r[(i+1) % 3] for i in range(3)]
    return [(sign*x, a) for x, a in zip(r, numerators)]


def direct(N, p, q, sign):
    """Compute the two real integrals by integrating each exponential.

    A mode term has frequency r/rho and coefficient A/rho. Integration
    cancels i/rho from differentiation. The particular product has real
    integral contribution zero (all combined endpoint phases are one).
    """
    t = P(*p)+sign*P(*q)
    alpha = phase(t)
    terms, trace = homogeneous(N, t)
    left = signed_mode(p, 1)
    right = signed_mode(q, sign)
    # V_p V_s at zero divided by 6 (self) or 3 (cross).
    W = sum(Fraction(a*b, r*s) for r, a in left for s, b in right)
    W /= 6 if p == q else 3
    scale = exact(W.numerator)/W.denominator
    ip = iq = ZERO
    for r, a in left:
        for s, b in right:
            value = Z
            for z, x0, x1 in terms:
                value += div(alpha*conj(x1)-conj(x0), real(r+s)-conj(z))
            common = value.real*scale*(a*b)/(3*N)
            ip += r*common
            iq += s*common
    trace2 = trace.square_norm()*scale*scale
    discrepancy = ip+iq+trace2/(1 if p == q else 2)
    assert discrepancy.lo <= 0 <= discrepancy.hi
    assert (discrepancy.hi-discrepancy.lo)*10**45 < SCALE
    L2 = ANGLE*ANGLE*(3*N)
    return -ip/(36*L2), -iq/(36*L2)


def decimal_interval(low, high):
    x, y = Fraction(low), Fraction(high)
    return Interval(SCALE*x.numerator//x.denominator,
                    ceildiv(SCALE*y.numerator, y.denominator))


def saved_matrix(N):
    pattern = r"\[(-?[0-9.]+), (-?[0-9.]+)\]"
    if N == 11419:
        txt = (ROOT/"uniform-gap.txt").read_text()
        lines = [s for s in txt.splitlines() if re.match(r" [a-d] =", s)]
    else:
        path = "cycles.txt" if N in [27979, 40719, 714717675] else "coefficients.txt"
        txt = (ROOT/path).read_text().split(f"N={N},")[1].split("\nN=")[0]
        lines = [s for s in txt.splitlines() if s.startswith((" C row", " C["))]
    return [decimal_interval(x,y) for s in lines for x,y in re.findall(pattern,s)]


def check_matrix(N):
    modes = [k for k in pairs(N) if P(*k) > 0]
    assert all(P(*p) < P(*q) for p, q in zip(modes, modes[1:]))
    C = [[ZERO for _ in modes] for _ in modes]
    tests = 0
    for i, p in enumerate(modes):
        for j, q in enumerate(modes[:i+1]):
            for sign in ([1] if i == j else [1, -1]):
                x, y = direct(N, p, q, sign)
                C[i][j] += x
                if i != j:
                    C[j][i] += y
                tests += 1
    intervals = saved_matrix(N)
    assert len(intervals) == len(modes)**2
    for result, old in zip([v for row in C for v in row], intervals):
        assert old.lo <= result.lo <= result.hi <= old.hi, (N, result.bounds(40), old.bounds(40))
    print(f"N={N}: all {len(intervals)} entries inside saved bounds, {tests} harmonics")


def check_reducible():
    N, t = 93, 1620
    assert list(pairs(N)) == [(7, 4)] and 2*P(7, 4) == t
    assert 12**3-3*N*12+t == 0
    # The remaining roots are -6 +/- 3 sqrt(19).
    r = [real(12), real(-6+3*exact(19).sqrt()), real(-6-3*exact(19).sqrt())]
    a, b, c = [r[(i+2) % 3]-r[(i+1) % 3] for i in range(3)]
    w = endpoint(r[1])
    result = div(r[0]*r[0]*a*a*(UNIT-w)*(UNIT-w),
                 (c-b*w)*(b-c*w)*real(3*N))
    assert result.imag.lo <= 0 <= result.imag.hi
    _, trace = homogeneous(N, t)
    orig = trace.square_norm()
    assert result.real.lo <= orig.hi and orig.lo <= result.real.hi
    assert (result.real.hi-result.real.lo)*10**50 < SCALE
    print("N=93: direct trace and integer-root formula intersect in |Gamma|^2",
          result.real.bounds(24))


def check_quartet():
    N, target = 447811, 696498264
    data = list(pairs(N))
    nums = sorted(P(*k) for k in data)
    assert len(data) == 12 and min(nums)>0
    for t in nums:
        _, trace = homogeneous(N, 2*t)
        print(" doubled numerator", 2*t, "|Gamma|^2", trace.square_norm().bounds(20))
    hits = [(x, y) for x,y in combinations_with_replacement(nums, 2) if x+y == target]
    assert hits == [(173741632, 522756632), (230992432, 465505832)]
    _, trace = homogeneous(N, target)
    print("N=447811: 12 planes and both decompositions", hits)
    print(" common numerator", target, "|Gamma|^2", trace.square_norm().bounds(20))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for N in (7, 21, 147, 91, 273, 7203, 11419, 27979, 40719, 714717675):
        check_matrix(N)
    check_reducible()
    check_quartet()
    print("PASS")
