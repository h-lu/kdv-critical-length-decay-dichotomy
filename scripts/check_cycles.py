#!/usr/bin/env python3
"""Interval check of the three cyclic-transfer examples.

The boundary solver uses the three spatial roots directly. Exponentials
with nonzero imaginary wavenumber are normalized at the end where they
are largest. Only standard-library integers and the interval primitives
of check_coefficients.py are used.
"""
from math import factorial, isqrt
from pathlib import Path
import re

from check_coefficients import (Interval, Complex, SCALE, ANGLE, ZERO, ONE,
                                ceildiv, exact, frequencies)

ORDER = 80
TAIL = ceildiv(SCALE, 2**ORDER * factorial(ORDER + 1))
PAD = Interval(-TAIL, TAIL)
BITS_ROOT = 300
UNIT = Complex(ONE, ZERO)


def small_exp(z):
    """exp(z) for a complex rectangle of 1-norm at most 1/2."""
    assert 2 * (max(-z.real.lo, z.real.hi) + max(-z.imag.lo, z.imag.hi)) <= SCALE
    value = UNIT
    for k in range(ORDER, 0, -1):
        v = z * value
        value = UNIT + Complex(v.real / k, v.imag / k)
    return value + Complex(PAD, PAD)


def endpoint(r):
    """exp(2 pi i r/3) with Im r nonnegative."""
    assert r.imag.lo >= 0
    x = r.real - 3 * (r.real.lo // (3 * SCALE))
    z = Complex(-ANGLE * r.imag, ANGLE * x)
    s = 0
    while 2 * (max(-z.real.lo, z.real.hi) + max(-z.imag.lo, z.imag.hi)) > SCALE:
        z = Complex(z.real / 2, z.imag / 2)
        s += 1
    y = small_exp(z)
    for _ in range(s):
        y = y * y
    return y


def negative_root(N, t):
    # X^3-3NX+t has exactly one negative root for t>0.
    assert t > 0
    d = 1 << BITS_ROOT
    lo, hi = -2 * (1 + isqrt(3 * N)) * d, 0

    def test(k):
        return k**3 - 3 * N * k * d**2 + t * d**3

    assert test(lo) < 0 < test(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if test(mid) > 0:
            hi = mid
        else:
            lo = mid
    return Interval(lo * (SCALE // d), hi * (SCALE // d))


def gamma_root(N, t):
    x = negative_root(N, t)
    rad = 12 * N - 3 * x * x
    if rad.positive():
        h = rad.sqrt()
        roots = [Complex(q, ZERO) for q in (x, (-x + h) / 2, (-x - h) / 2)]
    else:
        assert (-rad).positive()
        h = (-rad).sqrt()
        roots = [Complex(x, ZERO), Complex(-x / 2, h / 2), Complex(-x / 2, -h / 2)]
    # Columns of the boundary system for value at left, value at right,
    # and derivative at right divided by i/rho.
    left, right, deriv = [], [], []
    for root in roots:
        if root.imag.lo >= 0:
            left.append(UNIT)
            right.append(endpoint(root))
        else:
            left.append(endpoint(Complex(-root.real, -root.imag)))
            right.append(UNIT)
        deriv.append(root * right[-1])
    phase = (UNIT if t % 3 == 0 else
             Complex(-ONE / 2, exact(3).sqrt() * (1 if t % 3 == 2 else -1) / 2))
    det = Complex(ZERO, ZERO)
    numerator = Complex(ZERO, ZERO)
    for j in range(3):
        l, m = (j + 1) % 3, (j + 2) % 3
        minor = right[l] * deriv[m] - right[m] * deriv[l]
        other = left[l] * deriv[m] - left[m] * deriv[l]
        det += left[j] * minor
        numerator += roots[j] * left[j] * (phase * other - minor)
    assert numerator.square_norm().positive() and det.square_norm().positive()
    return numerator.square_norm() / det.square_norm() / (3 * N)


def original_bounds():
    """Read the saved matrix-exponential bounds, without recomputing them."""
    source = Path(__file__).resolve().parents[1] / "evidence" / "coefficients.txt"
    data = source.read_text(encoding="utf-8").split("N=27979,")[1].split("N=447811,")[0]
    pattern = r"numerator (\d+) = \[([0-9.]+), ([0-9.]+)\]"
    return {int(t): (int(x.replace(".", "")), int(y.replace(".", "")))
            for t, x, y in re.findall(pattern, data)}


def verify_case(N, expected, ratio_low, ratio_high, min_index):
    nums, stationary = frequencies(N, expected)
    assert len(nums) == 3 and stationary == (N == 714717675)
    r = 3 * N
    L2 = r * ANGLE * ANGLE
    d2 = [exact(4 * r**3) / (t * t) - 27 for t in nums]
    C = [[ZERO] * 3 for _ in nums]
    old = original_bounds() if N == 27979 else {}
    for i, p in enumerate(nums):
        for j in range(i + 1):
            q = nums[j]
            for s in ([q] if i == j else [q, -q]):
                G = gamma_root(N, p + s)
                print(f" |Gamma|^2 for numerator {p+s} = {G.bounds(24)}")
                if N == 27979:
                    lo, hi = old.pop(p + s)
                    assert lo * SCALE <= G.lo * 10**21 <= G.hi * 10**21 <= hi * SCALE
                e = G * d2[i] * d2[j] / (72 * L2)
                if i == j:
                    C[i][i] = e / 36
                else:
                    C[i][j] += e * p / (9 * (p + s))
                    C[j][i] += e * s / (9 * (p + s))
    assert not old
    if N == 27979:
        print(" All nine root enclosures lie in saved matrix-exponential bounds.")
    for row in C:
        print(" C row", [v.bounds(22) for v in row])
    diagonal = [row[i] for i, row in enumerate(C)]
    for i, v in enumerate(diagonal):
        print(f" delta[{i+1}]^(-1/2) = {(1/v).sqrt().bounds(14)}")
        if i != min_index:
            assert (v - diagonal[min_index]).positive()
        if i != 0:
            assert (diagonal[0] - v).positive()
    product = ONE
    for i, j in [(0, 2), (2, 1), (1, 0)]:
        gain = 1 - C[j][i] / diagonal[i]
        loss = C[i][j] / diagonal[j] - 1
        assert gain.positive() and loss.positive()
        product = product * loss / gain
        print(f" {i+1}->{j+1} gain = {gain.bounds(12)}, loss = {loss.bounds(12)}")
        average = (C[i][j] + C[j][i]) / 2
        assert (average - diagonal[min_index]).positive()
        if N == 27979:
            assert (diagonal[0] - average).positive()
    print(" product ratio", product.bounds(14))
    assert (100 * product - ratio_low).positive() and (ratio_high - 100 * product).positive()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    verify_case(27979, [(103, 90), (145, 38), (147, 35)], 156, 157, 2)
    verify_case(40719, [(118, 115), (170, 53), (182, 35)], 5227, 5228, 1)
    n = 15435
    verify_case(3 * n**2, [(n, n), (45*397, 45*286), (45*497, 45*161),
                           (45*539, 45*98)], 194, 195, 1)
    print("PASS")
