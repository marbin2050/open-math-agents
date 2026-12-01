#!/usr/bin/env python3
"""Exact finite closure for t=u*2**e, u=3,9, in A235334.

Standard library only. The written fixed-cofactor theorem covers
t>2**39*u**32. Below that threshold, a hypothetical composite lower
factor under the full factor-pair-square property has a divisor in the
explicit list checked here. No large-integer primality oracle is used.
See QuarticTwoCofactor.md and the antecedent QuarticThreeCofactor.md.
"""

import argparse
from math import isqrt
import time


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor_small(n):
    """Trial division, used only in the explicitly bounded tiny cases."""
    result = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            exponent = 0
            while n % d == 0:
                n //= d
                exponent += 1
            result.append((d, exponent))
        d += 1
    if n > 1:
        result.append((n, 1))
    return result


def tiny_case(u, e):
    t = u * (1 << e)
    A = 2 * t * t - 1
    B = A + 2
    fa, fb = factor_small(A), factor_small(B)
    factors = dict(fa)
    for p, k in fb:
        factors[p] = factors.get(p, 0) + k
    divisors = [1]
    for p, k in factors.items():
        divisors = [d * p**j for d in divisors for j in range(k + 1)]
    n = A * B
    bad = None
    for d in sorted(divisors):
        q = n // d
        if d > q:
            break
        if isqrt(d + q)**2 != d + q:
            bad = (d, q, d + q)
            break
    twin = fa == [(A, 1)] and fb == [(B, 1)]
    require((bad is None) == twin, 'Unresolved tiny equivalence: {}'.format((u, e)))
    return dict(u=u, e=e, t=t, A_factors=fa, B_factors=fb,
                property=bad is None, nonsquare_factor_pair=bad)


def finite_range(u):
    require(u in (3, 9), 'Only the documented cofactors 3,9 are supported.')
    threshold = (1 << 39) * u**32
    last_e = 0
    t = u
    while 2 * t <= threshold:
        t *= 2
        last_e += 1
    require(t <= threshold < 2 * t, 'Incorrect finite-range endpoint.')
    tiny = []
    tests = divisors = x_squares = y_squares = 0
    start = time.perf_counter()
    for e in range(1, last_e + 1):
        S = 1 << e
        t = u * S
        if S <= 4 * u:
            tiny.append(tiny_case(u, e))
            continue
        A = 2 * t * t - 1
        B = A + 2
        root = isqrt(A)
        # h=2*a-1, g=2**a, H=g**2/2. The local rule gives a>=2,
        # a<=e-1, c<=10*u**4, and c=5 mod8 (a=2), else c=1 mod8.
        for a in range(2, e):
            H = 1 << (2 * a - 1)
            cmax = min(10 * u**4, (root + 1) // H)
            residue = 5 if a == 2 else 1
            for c in range(residue, cmax + 1, 8):
                center = c * H
                for d in (center - 1, center + 1):
                    if not 1 < d <= root:
                        continue
                    tests += 1
                    if A % d:
                        continue
                    divisors += 1
                    q = A // d
                    x2, y2 = d + B * q, q + B * d
                    xs = isqrt(x2)**2 == x2
                    ys = isqrt(y2)**2 == y2
                    x_squares += xs
                    y_squares += ys
                    require(not (xs and ys),
                            'UNRESOLVED two-square candidate: {}'.format((u, e, a, c, d)))
    return dict(u=u, last_e=last_e, candidate_tests=tests,
                divisors=divisors, x_squares=x_squares, y_squares=y_squares,
                both_squares=0, tiny_cases=tiny,
                seconds=round(time.perf_counter() - start, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cofactors', nargs='+', type=int, choices=[3, 9], default=[3, 9])
    args = parser.parse_args()
    require(48 * 352**2 < (1 << 39), 'Small-H constant failed.')
    require(1056 * 2 * 11616**2 < (1 << 39), 'Large-H constant failed.')
    start = time.perf_counter()
    for u in sorted(set(args.cofactors)):
        print(finite_range(u), flush=True)
    print('SUCCESS: finite closure for every requested cofactor; seconds={:.3f}.'.format(
        time.perf_counter() - start), flush=True)
    print('The unrestricted-exponent conclusion also uses the written fixed-cofactor theorem.')


if __name__ == '__main__':
    main()
