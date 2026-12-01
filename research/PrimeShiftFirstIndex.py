"""Finite sanity check of the short-period congruence lemma in the note.

This verifies complete periods, not a prime-density or all-n statement.
Standard-library Python 3; no probable-prime test or external data.
"""

import argparse
from math import gcd, isqrt
import time


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def odd_squarefree(d):
    if d % 2 == 0:
        return False
    return all(d % (q * q) for q in range(3, isqrt(d) + 1, 2))


def order_two(d):
    if d == 1:
        return 1
    value = 2 % d
    order = 1
    while value != 1:
        value = (2 * value) % d
        order += 1
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-modulus', type=int, default=501)
    args = parser.parse_args()
    require(1 <= args.max_modulus <= 10001, 'Use a modest finite modulus bound.')
    start = time.perf_counter()
    tested = steps = largest_period = 0
    for d in range(1, args.max_modulus + 1, 2):
        if not odd_squarefree(d):
            continue
        order = order_two(d)
        period = d // gcd(d, order) * order
        require(period <= d * d, 'Period bound failed.')
        counts = [0] * d
        power = 1 % d
        for j in range(period):
            counts[(j + power) % d] += 1
            power = 2 * power % d
        require(power == 1 % d, 'Power failed to return.')
        require(all(count == period // d for count in counts),
                'Nonuniform full period at d={}.'.format(d))
        tested += 1
        steps += period
        largest_period = max(largest_period, period)
    print('ODD_SQUAREFREE_MODULI', tested)
    print('ALL_RESIDUES_IN_COMPLETE_PERIODS_VERIFIED', steps)
    print('LARGEST_PERIOD', largest_period)
    print('SUCCESS bound={} seconds={:.3f}'.format(
        args.max_modulus, time.perf_counter() - start))


if __name__ == '__main__':
    main()
