#!/usr/bin/env python3
"""Independent original-definition checks for the A354516 C++ certificate.

Python 3, standard library only. Pass --exe PATH to check the search
implementation against the direct minima. Optional --bound reruns the
large search and requires no witness with five or more solutions.
"""

import argparse
from array import array
from math import isqrt
from pathlib import Path
import subprocess
import time


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor(n):
    result = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            exponent = 0
            while n % q == 0:
                n //= q
                exponent += 1
            result.append((q, exponent))
        q += 1
    if n > 1:
        result.append((n, 1))
    return result


def direct_minima(limit):
    # A positive gap m-gpf(m)=k implies m is composite, hence m<=2*k.
    # Therefore the finite original-definition enumeration is complete.
    gpf = array('I', [0]) * (2 * limit + 1)
    for p in range(2, len(gpf)):
        if gpf[p] == 0:
            for m in range(p, len(gpf), p):
                gpf[m] = p
    counts = array('I', [0]) * (limit + 1)
    for m in range(2, len(gpf)):
        k = m - gpf[m]
        if 1 <= k <= limit:
            counts[k] += 1
    minima = {}
    for k in range(1, limit + 1):
        minima.setdefault(counts[k], k)
    return minima


def run(exe, limit, target):
    proc = subprocess.run([str(exe), str(limit), str(target)],
                          text=True, capture_output=True)
    require(proc.returncode == 0, 'C++ search failed: ' + proc.stderr)
    lines = proc.stdout.splitlines()
    require(lines and lines[-1].startswith('SUCCESS '), 'Missing completion guard.')
    fields = dict(item.split('=', 1) for item in lines[-1].split()[1:])
    require(int(fields['target']) == target and int(fields['limit']) == limit,
            'Mismatched completion range.')
    return int(fields['minimum']), lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path)
    parser.add_argument('--bound', type=int)
    args = parser.parse_args()
    require(args.bound is None or args.exe is not None, '--bound needs --exe.')
    start = time.perf_counter()
    minima = direct_minima(1660577)
    expected = {0: 1, 1: 2, 2: 6, 3: 483, 4: 1660577}
    require(minima == expected, 'Original-definition minima disagree: ' + str(minima))
    print('DIRECT_ORIGINAL_DEFINITION:', minima, flush=True)
    k = 1660577
    require(factor(k) == [(17, 1), (23, 1), (31, 1), (137, 1)], 'Incorrect k factorization.')
    for p in [17, 23, 31, 137]:
        factors = factor(k + p)
        require(factors[-1][0] == p, 'Incorrect published four-solution witness.')
        print('EXACT_WITNESS m={} gpf={} factorization={}'.format(k + p, p, factors), flush=True)
    if args.exe:
        exe = args.exe.resolve()
        for target in [2, 3, 4]:
            first = expected[target]
            for limit, answer in [(first - 1, 0), (first, first)]:
                actual, _ = run(exe, limit, target)
                require(actual == answer, 'C++ minimum/boundary mismatch.')
                print('CPP_SMALL_CHECK target={} limit={} minimum={}'.format(
                    target, limit, actual), flush=True)
        if args.bound:
            minimum, lines = run(exe, args.bound, 5)
            require(minimum == 0 and not any(s.startswith('WITNESS ') for s in lines),
                    'A new five-or-more-solution witness was found; inspect full output.')
            print('\n'.join(lines), flush=True)
    print('SUCCESS seconds={:.3f}.'.format(time.perf_counter() - start), flush=True)


if __name__ == '__main__':
    main()
