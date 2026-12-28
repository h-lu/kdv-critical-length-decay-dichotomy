#!/usr/bin/env python3
"""Reproduce finite arithmetic in the harmonic obstruction, with two group-law checks.

Only Python integer arithmetic and fractions are used. This verifies constants
and formulas, not the proof of the infinite statement about rational roots.
"""

from fractions import Fraction
from itertools import product


def require(claim, label):
    if not claim:
        raise AssertionError(label)


def finite_field_table():
    allowed = [set() for _ in range(5)]
    for a, b in product(range(5), repeat=2):
        allowed[(a*a + a*b + b*b) % 5].add((a*b*(a+b)) % 5)
    require(allowed == [{0}, {0}, {1, 4}, {2, 3}, {0}], "split residues")
    for h in (2, 3):
        compatible = [(a, b) for a in range(5) for b in sorted(allowed[a])
                      if (h*b) % 5 in allowed[a]]
        require(compatible == [(0, 0), (1, 0), (4, 0)], "mod 5 obstruction")
        print(f"h={h} compatible (A,B) modulo 5", compatible)
    require(all((a, b) == (0, 0) for a, b in product(range(5), repeat=2)
                if (a*a + a*b + b*b) % 5 == a*b*(a+b) % 5 == 0),
            "zero residues force zero roots")

    residues = {a: set() for a in (3, 7, 11, 15)}
    for a, b in product(range(1, 16, 2), repeat=2):
        if (a+b) % 4 == 2:
            residues[(a*a+a*b+b*b) % 16].add(a*b*(a+b) % 16)
    require(residues == {3: {2, 14}, 7: {6, 10}, 11: {6, 10}, 15: {2, 14}},
            "odd pairs modulo 16")
    for values in residues.values():
        require(not any(3*v % 16 in values for v in values), "triple residue")
    print("Odd roots with sum 2 modulo 4: constant terms modulo 16",
          {k: sorted(v) for k, v in residues.items()})


def curve_value(coefficients, x):
    a, b, c = coefficients
    return ((x + a) * x + b) * x + c


def discriminant(coefficients):
    a, b, c = coefficients
    return 16 * (a*a*b*b - 4*b**3 - 4*a**3*c - 27*c**2 + 18*a*b*c)


def add_points(coefficients, point, other):
    """Independent affine addition on the original (unshifted) equation."""
    if point is None or other is None:
        return point or other
    a, b, _ = coefficients
    x, y = point
    u, w = other
    if x == u and y == -w:
        return None
    if point == other:
        slope = (3*x*x + 2*a*x + b) / (2*y)
    else:
        slope = (w-y)/(u-x)
    z = slope*slope - a - x - u
    return z, slope*(x-z) - y


def triple_lift(coefficients, pair):
    a, b, c = coefficients
    x, z = pair
    f = x**3 + a*x*x*z + b*x*z*z + c*z**3
    fx = 3*x*x + 2*a*x*z + b*z*z
    j = 4*f*(3*x+a*z) - fx*fx
    return x*j*j - 8*f*fx*j + 64*f**3, z*j*j


def double_lift(coefficients, pair):
    a, b, c = coefficients
    x, z = pair
    return (x**4 - 2*b*x*x*z*z - 8*c*x*z**3 + (b*b-4*a*c)*z**4,
            4*z*(x**3 + a*x*x*z + b*x*z*z + c*z**3))


def log_mod_25(x):
    require(x % 5 != 0, "5-adic logarithm of unit")
    return ((pow(x, 4, 25) - 1) * pow(4, -1, 25)) % 25


def curve_check(label, coefficients, lift, y0, triples, mu2, mu3, height):
    disc = discriminant(coefficients)
    rest = abs(disc)
    for prime in [2, 3]:
        while rest and rest % prime == 0:
            rest //= prime
    require(rest == 1, "bad primes")
    count = 1 + sum((y*y - curve_value(coefficients, x)) % 5 == 0
                    for x, y in product(range(5), repeat=2))
    require(count == 9, "curve order modulo five")
    print(f"{label}  discriminant={disc}  points mod 5 (including O)={count}")
    point = (Fraction(*lift), y0)
    current = None
    pair = lift
    for k in range(1, 10):
        current = add_points(coefficients, current, point)
        require(current is not None, f"{label} affine at {k}")
        x, y = current
        require(curve_value(coefficients, x) == y*y, f"{label} group law at {k}")
        if k == 2:
            xx, zz = double_lift(coefficients, lift)
            require(Fraction(xx, zz) == x, "duplication")
        if k in (3, 9):
            pair = triple_lift(coefficients, pair)
            residues = tuple(value % 125 for value in pair)
            print(f"  M_{k} mod 125 = {residues}")
            require(residues == triples[k], f"{label} tripling residues at {k}")
            require(Fraction(*pair) == x, "tripling compared to repeated addition")
    local = (log_mod_25(pair[0]) * pow(81, -1, 25)) % 25
    correction = mu2 * log_mod_25(2) + mu3 * log_mod_25(3)
    value = local - correction
    actual_height = value.numerator * pow(value.denominator, -1, 25) % 25
    require(actual_height == height, f"{label} height")
    print(f"  lambda mod 25 = {local}  H mod 25 = {actual_height}")


def check_maps():
    # Homogeneous degree-six formulas are determined by seven values at n=1.
    for h in (2, 3):
        d, g = h-1, h*h-1
        e1, e2 = equations(h)
        for m in range(1, 8):
            D = m*m + 3
            sextic = D**3 - 27*h*h*(m*m-1)**2
            x1 = Fraction(d*d*D, 4)
            x2 = Fraction(-g*d*d*D, 4*m*m)
            require(64*curve_value(e1, x1) == d**6*sextic, "map to E1")
            require(64*m**6*curve_value(e2, x2) == g*g*d**6*sextic, "map to E2")
    for u, z in product([1, 2], repeat=2):
        x2, z2 = double_lift(equations(2)[1], (3*u, z))
        require(x2 % 27 == z2 % 9 == 0 and x2 % 81 and z2 % 27,
                "recurring valuations at 3 on E2")
    print("Sextic identities and recurring valuations at 3 verified")


def equations(h):
    a, b = {2: (3, 3), 3: (9, 96)}[h]
    b_hat = (27*b - 4*a**3) // 9
    require(9*b_hat == 27*b - 4*a**3, "dual parameter")
    return (-3*a*a, -6*a*b_hat, -3*b_hat*b_hat), (a*a, 2*a*b, b*b)


def duplication_table():
    e1, e2 = equations(3)
    for curve, i, residue, vx, vz, next_unit in [
        (e1, 2, 1, 10, 8, 1),
        (e2, 3, None, 12, 8, 3),
        (e2, 4, None, 15, 10, 3),
        (e2, 5, 3, 17, 14, 3),
    ]:
        # Both coordinates are polynomials of degree <= 4 in j. Checking
        # each normalized residue at 5 consecutive j works for all integers
        # by the finite-difference formula, and hence for all 2-adic j.
        for j in range(5):
            unit = 1 + 2*j if residue is None else residue + 4*j
            x, z = double_lift(curve, (2**i * unit, 1))
            require(x % (2**vx) == 0 and z % (2**vz) == 0, "exact divisions")
            x //= 2**vx
            z //= 2**vz
            require(x % 2 and z % 2, "odd part of duplication")
            require(x % 4 == next_unit * z % 4, "unit transition")
        print(f"  i={i} valuations=({vx},{vz}) next unit={next_unit} mod 4")
    require(Fraction(8*16+10*4+14, 63) == Fraction(26, 9), "cycle from 3")
    require(Fraction(14*16+8*4+10, 63) == Fraction(38, 9), "cycle from 5")
    mu_diff = Fraction(8, 3) - Fraction(38, 9) + Fraction(26, 9)
    residue = -mu_diff.numerator * pow(mu_diff.denominator, -1, 5) % 5
    require(residue == 2 and residue not in {x*x % 5 for x in range(5)},
            "exceptional residue is a nonsquare")
    print("Exceptional ratio mod 5 =", residue)


if __name__ == "__main__":
    finite_field_table()
    check_maps()
    duplication_table()
    first, second = equations(2)
    curve_check("h=2 E1", first, (1, 1), Fraction(1),
                {3: (109, 25), 9: (14, 100)}, 0, 0, 10)
    curve_check("h=2 E2", second, (-3, 4), Fraction(3, 8),
                {3: (45, 89), 9: (14, 25)}, 0, Fraction(2, 3), 5)
    first, second = equations(3)
    curve_check("h=3 E1", first, (4, 1), Fraction(8),
                {3: (56, 100), 9: (21, 25)}, Fraction(8, 3), 0, 10)
    curve_check("h=3 E2", second, (-8, 1), Fraction(8),
                {3: (60, 31), 9: (104, 25)}, Fraction(26, 9), 0, 5)
    print("PASS")
