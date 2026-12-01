#!/usr/bin/env python3
"""Exact A088995 minimality certificates; Python 3.8+, standard library only.

Download the published n=1..1000 b-file, or pass its unchanged local copy
with --bfile PATH. The default also independently computes a(1001) and a(2000).
"""

import argparse
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
import hashlib
from math import gcd, isqrt
from pathlib import Path
import random
import time
from urllib.request import Request, urlopen

BFILE_URL = 'https://oeis.org/A088995/b088995.txt'
BFILE_SHA256 = 'fc9075f7930bc4588417b8edaa6e5b4130d64da8c939f121801f6e5c236107e8'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) for 0<=i<n; all arguments nonnegative, m>0."""
    total = 0
    while True:
        aq, a = divmod(a, m)
        bq, b = divmod(b, m)
        total += aq * n * (n - 1) // 2 + bq * n
        top = a * n + b
        if top < m:
            return total
        n, b = divmod(top, m)
        m, a = a, m


def count_interval(first, stop, m, a, left, right):
    """Count left<=a*k mod m<=right for first<=k<stop (closed residue window)."""
    require(0 <= first <= stop and 0 <= left <= right < m, 'Invalid counting interval.')
    size = stop - first
    return (floor_sum(size, m, a, a * first + m - left)
            - floor_sum(size, m, a, a * first + m - right - 1))


def ln_bounds(value, precision):
    with localcontext() as ctx:
        ctx.prec = precision
        rounded = Decimal(value).ln()  # Specified correctly rounded, ROUND_HALF_EVEN.
        return rounded.next_minus(), rounded.next_plus()


def divide_bound(numerator, denominator, precision, rounding):
    with localcontext() as ctx:
        ctx.prec = precision
        ctx.rounding = rounding
        return numerator / denominator


def alpha_bounds(precision):
    l2, u2 = ln_bounds(2, precision)
    l10, u10 = ln_bounds(10, precision)
    return (divide_bound(l2, u10, precision, ROUND_FLOOR),
            divide_bound(u2, l10, precision, ROUND_CEILING))


def width_bounds(n):
    d = isqrt(10 ** (2 * n - 1))
    require(d * d < 10 ** (2 * n - 1) < (d + 1) ** 2, 'Non-square root bounds failed.')
    precision = n + 80
    while True:
        ld, ud = ln_bounds(d, precision)
        ld1, ud1 = ln_bounds(d + 1, precision)
        l10, u10 = ln_bounds(10, precision)
        with localcontext() as ctx:
            ctx.prec = precision
            center = Decimal(n) - Decimal('0.5')
            ctx.rounding = ROUND_FLOOR
            alo = center - divide_bound(ud, l10, precision, ROUND_CEILING)
            blo = divide_bound(ld1, u10, precision, ROUND_FLOOR) - center
            ctx.rounding = ROUND_CEILING
            ahi = center - divide_bound(ld, u10, precision, ROUND_FLOOR)
            bhi = divide_bound(ud1, l10, precision, ROUND_CEILING) - center
            lo, hi = min(alo, blo), min(ahi, bhi)
        if lo > 0:
            require(lo <= hi, 'Reversed width bounds.')
            return lo.as_integer_ratio(), hi.as_integer_ratio()
        require(precision < 2 * n + 200, 'Unable to resolve the positive window.')
        precision = 2 * n + 200


def ceil_ratio(n, d):
    return -(-n // d)


def grid(n, alpha):
    scale = 10 ** (2 * n + 120)
    low, high = (v.as_integer_ratio() for v in alpha)
    a = low[0] * scale // low[1]
    error = ceil_ratio(high[0] * scale, high[1]) - a
    require(error > 0, 'Nonpositive alpha enclosure.')
    inner, outer = width_bounds(n)
    first = max(1, (10 ** (n - 1) - 1).bit_length())
    return scale, a, error, inner, outer, first


def is_inner_hit(k, data):
    scale, a, error, inner, _, first = data
    distance = abs((a * k) % scale - scale // 2)
    return k >= first and (distance + k * error) * inner[1] < inner[0] * scale


def outer_window(bound, data):
    scale, _, error, _, outer, _ = data
    radius = ceil_ratio(outer[0] * scale, outer[1]) + bound * error
    require(0 < radius < scale // 2, 'Outer window wraps; increase precision.')
    return scale // 2 - radius, scale // 2 + radius


def certify(n, k, data):
    scale, a, _, _, _, first = data
    require(is_inner_hit(k, data), 'Candidate is not certified inside the inner window: n={}'.format(n))
    left, right = outer_window(k, data)
    count = count_interval(first, k, scale, a, left, right)
    # A true boundary can persist at every precision: for n=2, k=5 gives
    # the excluded upper face (prefixes 32 and 31). Handle any short outer
    # candidates literally, without assuming that boundary cases disappear.
    early = [t for t in range(first, min(k, 4 * n)) if left <= a * t % scale <= right] if count else []
    require(count == len(early), 'Unresolved earlier outer-window candidates for n={}: {}'.format(n, count))
    for t in early:
        sx, sy = str(2 ** t), str(5 ** t)
        require(not (len(sx) >= n and len(sy) >= n and sx[:n] == sy[:n]),
                'Actual earlier matching exponent n={},k={}'.format(n, t))
    return early


def candidate_from_cf(data):
    """Find an upper bound only; convergents/mediants are NOT assumed minimal."""
    scale, a, _, _, _, _ = data
    num, den = a, scale
    p0, p1, q0, q1 = 0, 1, 1, 0
    while den:
        quotient, rem = divmod(num, den)
        p, q = quotient * p1 + p0, quotient * q1 + q0
        candidates = []
        if q % 2 == 0 and p % 2 == 1:
            candidates.append(q // 2)
        if q % 2 == q1 % 2 == 1 and (p + p1) % 2 == 1:
            candidates.append((q + q1) // 2)
        for k in candidates:
            if is_inner_hit(k, data):
                return k
        p0, p1, q0, q1 = p1, p, q1, q
        num, den = den, rem
    raise RuntimeError('No certified continued-fraction upper bound; increase precision.')


def first_mod_hit(m, a, b, left, right):
    """Least x>=0 with left<=a*x+b mod m<=right, or None; Euclidean descent."""
    pending = []
    steps = 0
    while True:
        steps += 1
        a, b = a % m, b % m
        if left <= b <= right:
            result = 0
            break
        if a == 0:
            result = None
            break
        if 2 * a > m:
            # Reflection makes the slope at most m/2. If zero belongs to
            # the target, solve that singleton separately, without recursion.
            if left == 0:
                g = gcd(a, m)
                zero = ((-b // g) * pow(a // g, -1, m // g)) % (m // g) if b % g == 0 else None
                if right == 0:
                    result = zero
                    break
                pending.append(('min', zero))
                left, right = m - right, m - 1
            else:
                left, right = m - right, m - left
            a, b = m - a, (-b) % m
            continue
        level = 0 if b < left else 1
        base = m * level + left - b  # Positive, since x=0 was already excluded.
        width = right - left
        if width >= a - 1:
            result = ceil_ratio(base, a)
            break
        pending.append(('lift', m, level, left, b, a))
        m, a, b, left, right = a, (-m) % a, (-base) % a, 0, width
    for frame in reversed(pending):
        if frame[0] == 'min':
            other = frame[1]
            if other is not None:
                result = other if result is None else min(result, other)
        elif result is not None:
            _, old_m, level, old_left, old_b, old_a = frame
            result = ceil_ratio(old_m * (level + result) + old_left - old_b, old_a)
    return result, steps


def compute_minimum(n, data):
    upper = candidate_from_cf(data)
    scale, a, _, _, _, first = data
    left, right = outer_window(upper, data)
    offset, steps = first_mod_hit(scale, a, a * first, left, right)
    require(offset is not None, 'Upper bound exists but no modular hit was found.')
    k = first + offset
    require(k <= upper, 'First modular hit exceeds the certified upper bound.')
    early = certify(n, k, data)
    return k, steps, early


def self_check(table):
    rng = random.Random(88995)
    for _ in range(1500):
        m, n = rng.randrange(1, 80), rng.randrange(0, 90)
        a, b = rng.randrange(0, 160), rng.randrange(0, 160)
        require(floor_sum(n, m, a, b) == sum((a * i + b) // m for i in range(n)),
                'floor_sum direct check failed.')
        left, right = sorted((rng.randrange(m), rng.randrange(m)))
        first = rng.randrange(30)
        require(count_interval(first, first + n, m, a, left, right)
                == sum(left <= a * k % m <= right for k in range(first, first + n)),
                'Residue count direct check failed.')
    for _ in range(5000):
        m = rng.randrange(1, 150)
        a, b = rng.randrange(m), rng.randrange(m)
        left, right = sorted((rng.randrange(m), rng.randrange(m)))
        brute = next((x for x in range(m) if left <= (a * x + b) % m <= right), None)
        require(first_mod_hit(m, a, b, left, right)[0] == brute, 'First modular hit direct check failed.')
    hits = {}
    x, y = 1, 1
    for k in range(1, 2000):
        x, y = 2 * x, 5 * y
        sx, sy = str(x), str(y)
        for n in range(1, 5):
            if n not in hits and len(sx) >= n and len(sy) >= n and sx[:n] == sy[:n]:
                hits[n] = k
        if len(hits) == 4:
            break
    require(hits == {n: table[n] for n in range(1, 5)}, 'Literal minima check failed.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bfile', type=Path)
    parser.add_argument('--limit', type=int, default=1000)
    parser.add_argument('--extra', type=int, nargs='*', default=[1001, 2000],
                        help='Compute an additional minimum; 0 disables this step.')
    args = parser.parse_args()
    require(4 <= args.limit <= 1000 and all(0 <= n <= 2000 for n in args.extra), 'Unsupported range.')
    extras = sorted(set(n for n in args.extra if n))
    start = time.perf_counter()
    if args.bfile:
        raw = args.bfile.read_bytes()
    else:
        req = Request(BFILE_URL, headers={'User-Agent': 'Python A088995 independent arithmetic verification'})
        raw = urlopen(req, timeout=60).read()
    require(hashlib.sha256(raw).hexdigest() == BFILE_SHA256, 'The b-file snapshot hash changed.')
    table = {int(n): int(k) for n, k in (line.split() for line in raw.decode().splitlines()
             if line.strip() and not line.startswith('#'))}
    require(sorted(table) == list(range(1, 1001)), 'Unexpected b-file extent.')
    self_check(table)
    print('Self-checks passed: 1500 direct floor sums/counts, 5000 modular minima; literal minima n=1..4.', flush=True)
    alpha = alpha_bounds(2 * max([args.limit] + extras) + 160)
    for n in range(1, args.limit + 1):
        early = certify(n, table[n], grid(n, alpha))
        if early:
            print('Excluded short outer candidates literally: n={},k={}'.format(n, early), flush=True)
        if n % 100 == 0 or n == args.limit:
            print('Certified existing minima n=1..{}; seconds={:.3f}'.format(n, time.perf_counter() - start), flush=True)
    for n in extras:
        print('Computing independent additional minimum n={} ...'.format(n), flush=True)
        k, steps, early = compute_minimum(n, grid(n, alpha))
        print('a({})={}'.format(n, k), flush=True)
        print('Decimal digits={}; SHA256={}'.format(len(str(k)), hashlib.sha256(str(k).encode('ascii')).hexdigest()), flush=True)
        print('Euclidean descent steps={}; earlier outer count={}; excluded short candidates={}; strict inner hit=True.'.format(
            steps, len(early), early), flush=True)
    print('ACTUAL SUCCESS; total seconds={:.3f}'.format(time.perf_counter() - start))
    print('This is a numerical minimality certificate, not a proof of the asymptotic conjecture or a Lean proof.')


if __name__ == '__main__':
    main()
