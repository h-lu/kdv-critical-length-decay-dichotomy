#!/usr/bin/env python3
"""Certify a strict gap between the uniform optimum and fixed-orbit limits.

Only imports the standard-library dyadic arithmetic and boundary solver
used for the other finite examples. The polynomial is validated by its
residual; convergence of a power series is not assumed.
"""
from check_coefficients import (SCALE, ANGLE, exact, ceildiv, frequencies,
                                gamma_squared, Interval)

N = 11419
DEGREE = 1024
Q = 10**36
LEFT, RIGHT, GRID = 903371164, 903371166, 10**9


def matrix():
    nums, stationary = frequencies(N, [(70, 53), (77, 45)])
    assert nums == [577456, 1063456] and not stationary
    p, q = nums
    d1, d2 = [exact(4 * (3 * N)**3) / (t * t) - 27 for t in nums]
    L2 = 3 * N * ANGLE * ANGLE
    a = gamma_squared(N, 2 * p) * d1 * d1 / L2 / (36 * 72)
    d = gamma_squared(N, 2 * q) * d2 * d2 / L2 / (36 * 72)
    ep = gamma_squared(N, q + p) * d1 * d2 / L2 / (9 * 72)
    em = gamma_squared(N, q - p) * d1 * d2 / L2 / (9 * 72)
    b = ep * p / (p + q) + em * p / (p - q)
    c = ep * q / (p + q) + em * q / (q - p)
    for label, entry in zip("abcd", (a, b, c, d)):
        print(f" {label} = {entry.bounds(40)}")
    assert all(v.positive() for v in [b, c - b, a - c, d - c])
    return a, b, c, d


def polynomial(entries):
    # Integer coefficients of Q times the approximating polynomial.
    a, b, c, d = (v.lo * Q // SCALE for v in entries)
    g, u, ell = a + d - b - c, d - b, b + c - 2 * d
    coeff = [Q**2 // d]
    for n in range(1, DEGREE + 1):
        prev2 = coeff[-2] if n > 1 else 0
        coeff.append((((u + g) * (n - 1) - ell) * coeff[-1]
                      - g * (n - 1) * prev2) // (d + n * u))
    return coeff


def residual(entries, coeff):
    """Absolute coefficient majorant at 91/100 of F P' + D P - 1."""
    a, b, c, d = entries
    g, u, ell = a + d - b - c, d - b, b + c - 2 * d
    padded = [0, 0] + coeff + [0, 0]
    bound = 0
    for n in range(DEGREE + 2, -1, -1):
        z = ((d + n * u) * padded[n + 2]
             + (ell - (n - 1) * (u + g)) * padded[n + 1]
             + (n - 1) * g * padded[n])
        if n == 0:
            z -= Q
        bound = ceildiv(91 * bound, 100) + max(abs(z.lo), abs(z.hi))
    print(" Absolute residual bound on [0,0.91] <",
          ceildiv(bound * 10**24, Q * SCALE) + 1, "x 10^(-24)")
    assert bound * 10**18 < Q * SCALE
    assert (10000 * (d - ell * ell / (4 * g)) - 1).positive()


def evaluate(coeff, numerator):
    result = exact(0)
    for term in reversed(coeff):
        result = result * numerator / GRID + term
    # D >= 10^(-4); absolute residual <= 10^(-18).
    return result / Q + Interval(-1, 1) * ceildiv(SCALE, 10**14)


def main():
    entries = matrix()
    a, b, c, d = entries
    g, u, ell = a + d - b - c, d - b, b + c - 2 * d
    equilibrium = u / g
    minimum = -ell / (2 * g)
    mu = (a * d - b * c) / g
    lam = u * (a - c) / g
    assert (mu - lam).positive()
    print(" x_* =", equilibrium.bounds(18))
    print(" minimum of D at", minimum.bounds(18))
    print(" ratio lambda/mu =", (lam / mu).bounds(18))
    print(" fixed norm limits", [(1 / v).sqrt().bounds(15) for v in [d, a, mu]])
    assert (exact(LEFT) / GRID - minimum).positive()
    assert (equilibrium - exact(91) / 100).positive()
    assert LEFT < RIGHT < 91 * (GRID // 100)
    coeff = polynomial(entries)
    residual(entries, coeff)
    for n, sign in [(LEFT, 1), (RIGHT, -1)]:
        x = exact(n) / GRID
        J = evaluate(coeff, n)
        D = d + x * (ell + x * g)
        diff = 1 - J * D
        print(f" x = {n}/{GRID}, 1-DJ = {diff.bounds(17)}")
        assert (sign * diff).positive()
        C = (1 / D).sqrt()
        print("   1/sqrt(D) =", C.bounds(13))
        assert (C * 10**7 - 823775201).positive()
        assert (823775203 - C * 10**7).positive()
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
