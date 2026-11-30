#!/usr/bin/env python3
"""Exact finite-scale scan for OEIS A228518; no assertion about untested scales.

Requires Python 3, NumPy and SymPy.  Example:
    python FermiScaleScan.py 100000000 --max-scale 48 --oeis
The default cross-check independently trial-divides every candidate for n<=10000.
Memory is O(N); the main sieve stores only odd numbers, through approximately 4N.
"""

import argparse
import math
import time
import urllib.request

import numpy as np
import sympy

KNOWN = (1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56)


def trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, math.isqrt(n) + 1, 2))


def trial_fermi(n):
    # p^(2^k): repeatedly take an EXACT square root until a prime is reached.
    while n >= 2:
        if trial_prime(n):
            return True
        s = math.isqrt(n)
        if s * s != n:
            return False
        n = s
    return False


def known_small_intervals():
    """Finite part of the classical positive direction; see the companion note."""
    exceptions = []
    pairs = 0
    for n in KNOWN:
        for r in range(2, 3274 // n + 1):
            pairs += 1
            interval = range(n * r + 1, (n + 1) * r)
            if not any(trial_prime(q) for q in interval):
                witnesses = [q for q in interval if trial_fermi(q)]
                assert witnesses, (n, r)
                exceptions.append((n, r, witnesses[0]))
    expected = [(4, 2, 9), (6, 4, 25), (12, 2, 25), (12, 4, 49),
                (24, 2, 49), (24, 5, 121), (56, 3, 169)]
    assert pairs == 9070 and exceptions == expected
    # Also cover equality in case the analytic threshold is read as x>3275.
    assert trial_prime(3299)
    assert all(3275 < 3299 < 3275 + 3275 // n for n in KNOWN if 3275 % n == 0)
    print('known-positive finite check:', pairs, 'pairs; prime-free intervals', exceptions)
    print('boundary nr=3275: prime 3299 lies strictly inside every relevant interval')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('N', nargs='?', type=int, default=100_000_000)
    ap.add_argument('--max-scale', type=int, default=48)
    ap.add_argument('--chunk', type=int, default=500_000)
    ap.add_argument('--check', type=int, default=10_000)
    ap.add_argument('--oeis', action='store_true')
    args = ap.parse_args()
    nmax, rmax = args.N, args.max_scale
    assert nmax >= 1 and rmax >= 2 and args.chunk >= 1 and args.check >= 0
    qmax = rmax * (nmax + 1)
    assert qmax < 2 ** 63, 'All primality calls must be below 2^63.'
    start = time.perf_counter()
    bound = max(min(4 * nmax + 1, qmax), math.isqrt(qmax) + 1)
    sieve = np.ones((bound + 1) // 2, dtype=np.bool_)
    sieve[0] = False
    for p in range(3, math.isqrt(bound) + 1, 2):
        if sieve[p // 2]:
            sieve[p * p // 2::p] = False
    bases = [2] + (2 * np.flatnonzero(sieve[:(math.isqrt(qmax) + 1) // 2]) + 1).tolist()
    nonlinear = set()
    for p in bases:
        q = p * p
        while q <= qmax:
            nonlinear.add(q)
            q *= q
    powers = np.array(sorted(nonlinear), dtype=np.int64)
    late_calls = 0

    def prime_mask(values):
        nonlocal late_calls
        ans = values == 2
        odd = values % 2 == 1
        small = odd & (values <= bound)
        ans[small] = sieve[values[small] // 2]
        large = np.flatnonzero(odd & (values > bound))
        late_calls += len(large)
        # SymPy isprime is deterministic for inputs <2^64; the guard is stricter.
        for i in large:
            ans[i] = bool(sympy.isprime(int(values[i])))
        return ans

    # At scale two the only interior integer is 2*n+1.
    survivors = np.flatnonzero(sieve[:nmax + 1]).astype(np.int64)
    extra = powers[(powers % 2 == 1) & (powers <= 2 * nmax + 1)]
    survivors = np.union1d(survivors, (extra - 1) // 2)
    check = min(args.check, nmax)
    first = np.full(check + 1, 2, dtype=np.int64)
    first[0] = 0
    first[survivors[survivors <= check]] = 0
    last = nmax
    for v in survivors[::-1]:
        if int(v) != last:
            break
        last -= 1
    print('Python/NumPy/SymPy:', __import__('sys').version.split()[0], np.__version__, sympy.__version__)
    print('N =', nmax, 'R =', rmax, 'odd sieve through', bound,
          'nonlinear Fermi powers =', len(powers), 'max candidate =', qmax)
    print('scale,survivors,first_empty_count,max_first_empty')
    print(2, len(survivors), nmax - len(survivors), last if last else '-', sep=',')
    largest_empty_scale = 2 if len(survivors) < nmax else 0
    for r in range(3, rmax + 1):
        kept = []
        removed_count = 0
        max_removed = None
        offsets = [j for j in range(1, r) if math.gcd(r, j) == 1]
        for begin in range(0, len(survivors), args.chunk):
            ns = survivors[begin:begin + args.chunk]
            low, high = r * ns, r * (ns + 1)
            pos = np.searchsorted(powers, low, side='right')
            alive = np.zeros(len(ns), dtype=np.bool_)
            ok = pos < len(powers)
            alive[ok] = powers[pos[ok]] < high[ok]
            for j in offsets:
                pending = np.flatnonzero(~alive)
                if not len(pending):
                    break
                alive[pending] = prime_mask(low[pending] + j)
            gone = ns[~alive]
            if len(gone):
                removed_count += len(gone)
                max_removed = int(gone[-1])
                small_gone = gone[gone <= check]
                first[small_gone] = r
            kept.append(ns[alive])
        survivors = np.concatenate(kept) if kept else np.array([], dtype=np.int64)
        if removed_count:
            largest_empty_scale = r
        print(r, len(survivors), removed_count,
              max_removed if max_removed is not None else '-', sep=',', flush=True)
    print('survivors through tested scales:', survivors.tolist())
    print('equals known eleven restricted to N:', survivors.tolist() == [n for n in KNOWN if n <= nmax])
    print('maximum observed first-empty scale:', largest_empty_scale)
    print('late deterministic primality calls:', late_calls)
    for n in range(1, check + 1):
        expected = next((r for r in range(2, rmax + 1)
                         if not any(trial_fermi(q) for q in range(r * n + 1, r * (n + 1)))), 0)
        assert int(first[n]) == expected, (n, int(first[n]), expected)
    print('independent trial-division cross-check: all n<=', check, 'passed')
    if args.oeis:
        request = urllib.request.Request('https://oeis.org/A228518/b228518.txt',
                                         headers={'User-Agent': 'Mozilla/5.0'})
        with urllib.request.urlopen(request, timeout=60) as response:
            data = response.read().decode('utf-8')
        count = 0
        for line in data.splitlines():
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            n, value = map(int, line.split()[:2])
            if 1 <= n <= check:
                assert int(first[n]) == (value if 2 <= value <= rmax else 0), (n, value, int(first[n]))
                count += 1
        print('OEIS b-file cross-check:', count, 'rows; zero means finite-scale survival only')
    known_small_intervals()
    print('elapsed seconds:', round(time.perf_counter() - start, 3))
    print('No surviving integer is claimed to have a(n)=0 solely from this finite scan.')


if __name__ == '__main__':
    main()
