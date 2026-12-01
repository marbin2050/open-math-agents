"""Exact finite checks for PolygonFixedWSinks.md; standard-library Python 3.

No analytic conclusion is inferred from this finite enumeration. For bounded
inputs, every nonnegative fixed-w competitor is included, including even pairs.
"""

import argparse
from collections import defaultdict
from math import gcd, isqrt
from time import perf_counter


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def score(u, v, w):
    odd = u % 2 == v % 2 == w % 2 == 1
    bv = int(not (odd and v % 6 == 1))
    bw = int(not (odd and w % 10 == 1))
    rv = 0 if odd and u % 4 != v % 4 else bv
    rw = 0 if (u+w) % 3 == 0 else bw
    return 5*(bv+bw)+rv+rw+(0 if odd else 2)


def norm(u, v, w):
    return 15*u*u+5*v*v+3*w*w


def rank(u, v, w):
    return score(u, v, w)*(3*norm(u, v, w)+1)+u+v+w


def all_competitors(bound):
    groups = defaultdict(list)
    for x in range(isqrt(4*bound*bound//3)+1):
        limit = isqrt(4*bound*bound-3*x*x)
        for y in range(x % 2, limit+1, 2):
            m = (3*x*x+y*y)//4
            if m % 6 == 1:
                groups[m].append((x, y))
    return groups


def bounded_checks(bound, ws):
    groups = all_competitors(bound)
    for w in ws:
        require(w > 0 and w % 10 == 1, 'Invalid w')
        best = {m: min(rank(x, y, w) for x, y in pairs if gcd(x, y, w) == 1)
                for m, pairs in groups.items() if any(gcd(x, y, w) == 1 for x, y in pairs)}
        inputs = 0
        sinks = {}
        coprime_progression = 0
        for u in range(1, bound+1, 2):
            for v in range(5, min(bound, 3*u)+1, 6):
                if u % 4 != v % 4 or gcd(u, v, w) != 1:
                    continue
                require(score(u, v, w) == 6, 'Input score mismatch')
                require((norm(u, v, w)-23) % 120 == 0, 'Input progression mismatch')
                inputs += 1
                m = (3*u*u+v*v)//4
                if rank(u, v, w) == best[m]:
                    require(m not in sinks, ('Two H1 sinks', w, m, sinks.get(m), (u, v)))
                    sinks[m] = (u, v)
        for u in range(5, bound+1, 12):
            for v in range(5, u, 12):
                if gcd(u, v) == 1:
                    coprime_progression += 1
                    require(gcd(u, v, w) == 1, 'Uniform lower-family primitivity failed')
        print('BOUNDED', 'H='+str(bound), 'w='+str(w), 'inputs='+str(inputs),
              'sinks='+str(len(sinks)), 'coprime_progression='+str(coprime_progression),
              'first_sinks='+str(list(sinks.items())[:5]))
    return groups


def family_checks(groups):
    base = []
    for x in range(isqrt(268//3)+1):
        y = isqrt(268-3*x*x)
        if 3*x*x+y*y == 268:
            base.append((x, y))
    require(base == [(2, 16), (7, 11), (9, 5)], 'Base competitor classification failed')
    scales = sorted({1, 25, 55, 85, 121, 289} | {25**k for k in range(1, 13)})
    checked = 0
    for s in scales:
        require(s % 6 == 1, 'Scale congruence failed')
        for w in [1, 11, 31, 101]:
            if gcd(s, w) != 1:
                continue
            original = (9*s, 5*s, w)
            candidates = [(s*x, s*y, w) for x, y in base]
            require(score(*original) == 6, 'Family input score failed')
            require((norm(*original)-23) % 120 == 0, 'Family input norm progression failed')
            for candidate in candidates:
                require(norm(*candidate) == norm(*original), 'Family norm failed')
                require(gcd(*candidate) == 1, 'Family primitivity failed')
                require(rank(*candidate) >= rank(*original), 'Family fixed-w escape found')
            m = 67*s*s
            if m in groups:
                require(set(groups[m]) == {(s*x, s*y) for x, y in base},
                        'Exhaustive family competitor check failed')
            checked += 1
    for p in [2, 5, 11, 17, 23, 29, 41]:
        zeros = [(a, b) for a in range(p) for b in range(p)
                 if (a*a-a*b+b*b) % p == 0]
        require(zeros == [(0, 0)], ('Inert norm check failed', p))
    print('FAMILY', 'base='+str(base), 'scale_w_checks='+str(checked), 'inert_primes=7')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=300)
    parser.add_argument('--w', type=int, nargs='+', default=[1, 11, 101, 1001])
    args = parser.parse_args()
    require(args.bound > 0, 'The bound must be positive')
    start = perf_counter()
    groups = bounded_checks(args.bound, args.w)
    family_checks(groups)
    print('SUCCESS seconds=%.3f' % (perf_counter()-start))


if __name__ == '__main__':
    main()
