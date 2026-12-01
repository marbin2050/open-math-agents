"""Independent exact checks for the two PolygonDescent research notes.

Standard-library Python 3. Mathematical formulas are implemented directly;
no authors' verification code is imported or copied. This is a finite
sanity check, not the proof of the infinite statements.
"""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import time


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def norm(state):
    x, y, z = state
    return 15*x*x + 5*y*y + 3*z*z


def defects(state):
    x, y, z = state
    odd = all(value % 2 for value in state)
    bv = int(not (odd and y % 6 == 1))
    bw = int(not (odd and z % 10 == 1))
    rv = 0 if odd and x % 4 != y % 4 else bv
    rw = 0 if (x + z) % 3 == 0 else bw
    ev = 0 if odd else 2
    return bv, bw, rv + rw + ev


def phi(state):
    bv, bw, secondary = defects(state)
    return bv+bw, secondary, sum(state)


def rank(state):
    bv, bw, secondary = defects(state)
    return (5*(bv+bw) + secondary)*(3*norm(state)+1) + sum(state)


def next_states(state):
    for signs in product([-1, 1], repeat=3):
        x, y, z = (s*v for s, v in zip(signs, state))
        proposals = [
            (2, (-x-y, -3*x+y, 2*z)),
            (3, (-2*x-z, -3*y, 5*x-2*z)),
            (4, (-4*x, -y-3*z, 5*y-z)),
        ]
        for denominator, numerators in proposals:
            if all(value % denominator == 0 for value in numerators):
                result = tuple(abs(value//denominator) for value in numerators)
                require(norm(result) == norm(state), 'Move changed Q.')
                require(gcd(gcd(*result[:2]), result[2]) == 1,
                        'Move lost primitivity.')
                yield result


def signed_word_checks(max_depth=6):
    for depth in range(max_depth+1):
        j = pow(3, depth, 7)
        u = 120*12**depth*j-1
        require(u % 7 == 0 and u % 120 == 119, 'Family congruence failed.')
        s = u//7
        original = (u, u, 1)
        good = (5*s, 11*s, 1)
        require(norm(good) == norm(original), 'Explicit good norm failed.')
        require(defects(good)[:2] == (0, 0), 'Explicit endpoint is not good.')
        require(rank(good) < rank(original), 'Explicit rank did not decrease.')
        seen = {original}
        frontier = {original}
        for _ in range(depth):
            reached = {new for old in frontier for new in next_states(old)}
            frontier = reached-seen
            seen.update(reached)
        for state in seen:
            require(state == original or defects(state)[:2] == (1, 1),
                    'Obstruction endpoint alternative failed.')
            require(phi(state) >= phi(original) and rank(state) >= rank(original),
                    'A bounded signed word escaped.')
        print('BOUNDED_WORD_CHECK depth={} u={} distinct_states={} explicit_good={}'.format(
            depth, u, len(seen), good), flush=True)


def distinct_prime_factors(value):
    factors = []
    p = 2
    while p*p <= value:
        if value % p == 0:
            factors.append(p)
            while value % p == 0:
                value //= p
        p += 1
    if value > 1:
        factors.append(value)
    return factors


def prime_representation(p):
    for b in range(1, isqrt(p//3)+1):
        a = isqrt(p-3*b*b)
        if a > 0 and a*a+3*b*b == p:
            return a, b
    raise RuntimeError('No split-prime representation found: '+str(p))


def check_rotation(a, b):
    matrix = [[a, b, Fraction(0)], [-3*b, a, Fraction(0)],
              [Fraction(0), Fraction(0), Fraction(1)]]
    weights = [15, 5, 3]
    for i in range(3):
        for j in range(3):
            entry = sum(weights[k]*matrix[k][i]*matrix[k][j] for k in range(3))
            require(entry == (weights[i] if i == j else 0), 'Gram identity failed.')


def fixed_w_checks(limit=5000):
    split_count = inert_count = pairs_checked = witnesses_checked = 0
    branches = [0, 0, 0]
    for u in range(5, limit+1, 6):
        split = [p for p in distinct_prime_factors(u) if p % 3 == 1]
        odd_pairs = []
        for x in range(1, isqrt((4*u*u-1)//3)+1, 2):
            y2 = 4*u*u-3*x*x
            y = isqrt(y2)
            if y*y == y2 and y % 2 == 1:
                odd_pairs.append((x, y))
        pairs_checked += len(odd_pairs)
        if not split:
            inert_count += 1
            require(odd_pairs == [(u, u)], 'Inert-only uniqueness failed.')
            continue
        split_count += 1
        p = split[0]
        a, b = prime_representation(p)
        cofactor = u//p
        A = 2*a*b*cofactor
        B = abs(a*a-3*b*b)*cofactor
        require(u*u == B*B+3*A*A, 'Centered norm identity failed.')
        require(A % 2 == 0 and B % 2 == 1 and B % 3 != 0,
                'Centered congruences failed.')
        if B < 3*A and B % 3 == 1:
            x, y = abs(A-B), 3*A+B
            branch = 0
        else:
            x, y = A+B, abs(3*A-B)
            branch = 1 if y % 6 == 1 else 2
        require((x, y) in odd_pairs, 'Constructed pair not present.')
        require((x, y) != (u, u), 'Constructed pair was trivial.')
        branches[branch] += 1
        if y % 6 != 1:
            require(x+y < 2*u, 'Bad-middle endpoint failed to shorten.')
        A0, B0 = 2*a*b, abs(a*a-3*b*b)
        check_rotation(Fraction(3*A0+B0, 2*p), Fraction(B0-A0, 2*p))
        check_rotation(Fraction(3*A0-B0, 2*p), Fraction(-A0-B0, 2*p))
        for w in [1, 11, 31, 101]:
            if gcd(u, w) != 1:
                continue
            original, candidate = (u, u, w), (x, y, w)
            require(norm(candidate) == norm(original), 'Fixed-w Q failed.')
            require(gcd(gcd(x, y), w) == 1, 'Fixed-w primitivity failed.')
            require(rank(candidate) < rank(original), 'Fixed-w rank failed.')
            witnesses_checked += 1
    print('FIXED_W_CHECK u_limit={} split={} inert={} odd_pairs={} primitive_witnesses={} branches={}'.format(
        limit, split_count, inert_count, pairs_checked, witnesses_checked, branches), flush=True)


def main():
    start = time.perf_counter()
    small = {(a, b, c) for a, b, c in product(range(-3, 4), repeat=3)
             if norm((a, b, c)) == 23}
    expected = set(product([-1, 1], repeat=3)) | {
        (0, b, c) for b in [-2, 2] for c in [-1, 1]}
    require(small == expected, 'Norm23 classification failed.')
    print('NORM23_SOLUTIONS', len(small), flush=True)
    for denominator in [1, 7, 12, 49, 1728]:
        M = 120*denominator
        q, A, B = 1+3*M*M, 2*M, 3*M*M-1
        for k in [1, 2, 5]:
            h = M*k-1
            original = (q*h, q*h, 1)
            good = (h*(A+B), h*(B-3*A), 1)
            require(original[0] % M == M-1, 'Finite-menu congruence failed.')
            require(norm(good) == norm(original), 'Finite-menu witness norm failed.')
            require(defects(good)[:2] == (0, 0), 'Finite-menu witness not good.')
            require(rank(good) < rank(original), 'Finite-menu witness rank failed.')
    print('GENERAL_MENU_WITNESSES', 15, flush=True)
    check_rotation(Fraction(13, 14), Fraction(-3, 14))
    signed_word_checks()
    fixed_w_checks()
    print('SUCCESS seconds={:.3f}'.format(time.perf_counter()-start), flush=True)


if __name__ == '__main__':
    main()
