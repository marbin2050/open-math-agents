"""Exact certificates for the digit-density argument in SunWieferichDensity.md.

Standard library only. Integer inequalities certify the carry bounds;
printed floating-point ratios are diagnostics and are not used in assertions.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, isqrt
from time import perf_counter


def submask(x, y):
    return x & y == x


def valuation_two(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def continuation(p, w):
    return [w[r // 2] + (w[(r + p) // 2] if r % 2 == 0 else 0)
            for r in range(p)]


def elementary_checks():
    for p in (3, 5, 7, 9, 13, 1093, 3511):
        s = valuation_two(p - 1)
        d, M = (p - 1) >> s, 1 << s
        for carry in range(M):
            count = sum(B & ((d * A + carry) % M) == 0
                        for A in range(M) for B in range(M))
            assert count == 3**s
        w = [1] * p
        for k in range(13):
            direct = 0
            for x in range(1 << k):
                ok = submask(x, p * x)
                assert ok == (x & ((p - 1) * x) == 0)
                direct += ok
            assert w[0] == direct
            b, r = divmod(k, 2 * s)
            assert direct <= 2**r * 3**(s * b)
            w = continuation(p, w)
    print("submask, half-block and exact carry-count checks passed")


def carry_certificate(p, numerator, denominator):
    s = valuation_two(p - 1)
    a = s + valuation_two(p + 1) - 1
    w = [1] * p
    for _ in range(99):
        w = continuation(p, w)
    Aw = continuation(p, w)
    slack = min(numerator * x - denominator * y for x, y in zip(w, Aw))
    assert slack >= 0
    maximum = max(range(p), key=lambda r: Fraction(Aw[r], w[r]))
    ratio = Fraction(Aw[maximum], w[maximum])
    C = Fraction(w[0], min(w)) * Fraction(numerator, denominator)**(a + 1)
    Cceil = (C.numerator + C.denominator - 1) // C.denominator
    print("carry", p, "s", s, "a", a, "weight_steps", 99,
          "lambda", f"{numerator}/{denominator}", "minimum_slack", slack)
    print("max_ratio_state", maximum, "max_ratio", ratio,
          "diagnostic_decimal", float(ratio), "exponent_bound_constant", Cceil)
    for k in range(a + 1, 65):
        modulus, order = 1 << k, 1 << (k - a)
        assert pow(p, order, modulus) == 1
        assert pow(p, order // 2, modulus) != 1
    for k in range(a + 1, 17):
        modulus, order = 1 << k, 1 << (k - a)
        x, orbit = 1, set()
        for _ in range(order):
            orbit.add(x)
            x = x * p % modulus
        assert len(orbit) == order and x == 1
        count = sum(submask(x, p * x % modulus) for x in orbit)
        b, r = divmod(k, 2 * s)
        assert count <= 2**r * 3**(s * b)
    print("orders checked through k=64; exact exponent orbits through k=16")


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


def constant_certificate(p, expected):
    assert prime(p) and pow(2, p - 1, p * p) == 1
    modulus, binomial, central, value = p**3, 1, 1, 0
    for k in range(p + 1):
        coefficient = (binomial * binomial % modulus) * (central % modulus)
        value = (-2 * value + coefficient) % modulus
        if k < p:
            binomial = binomial * (p - k) // (k + 1)
            central = central * 2 * (2 * k + 1) // (k + 1)
    assert value % (p * p) == 0 and value // (p * p) == expected != 0
    print("constant", p, "h_p(-2) mod p^3", value,
          "normalized_mod_p", expected)


def choose_mod(n, k, q):
    result = 1
    while n or k:
        a, b = n % q, k % q
        if b > a:
            return 0
        result = result * comb(a, b) % q
        n //= q
        k //= q
    return result


def no_root_certificate(p, q):
    assert prime(q)
    coefficients = [choose_mod(p, k, q)**2 * choose_mod(2 * k, k, q) % q
                    for k in range(p + 1)]
    roots = []
    for x in range(q):
        value = 0
        for coefficient in coefficients:
            value = (x * value + coefficient) % q
        if value == 0:
            roots.append(x)
    assert not roots
    print("degree_one_exclusion", p, "modulus", q, "roots", roots)


def exponent_prefix(p, E):
    x, hits = 1, []
    for e in range(1, E + 1):
        ok = submask(x, p * x)
        if e % 2 == 0:
            assert not ok
        if ok:
            hits.append(e)
        x *= p
    assert [e for e in hits if e <= 4096] == [1]
    print("full_binary_prefix", p, "exponents", E, "admissible", hits)


def main():
    parser = ArgumentParser()
    parser.add_argument("--exponents", type=int, default=4096)
    args = parser.parse_args()
    assert args.exponents >= 1
    started = perf_counter()
    elementary_checks()
    for p, num, den, residue, q in (
            (1093, 38, 25, 1026, 83), (3511, 301, 200, 1271, 103)):
        carry_certificate(p, num, den)
        constant_certificate(p, residue)
        no_root_certificate(p, q)
        exponent_prefix(p, args.exponents)
    print("SUCCESS seconds", round(perf_counter() - started, 3))


if __name__ == "__main__":
    main()
