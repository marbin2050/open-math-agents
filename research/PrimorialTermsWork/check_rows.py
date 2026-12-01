"""Independent exact minimality replay; ECPP primality remains PARI's check."""
import ast
from collections import Counter
from math import isqrt, prod
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def mr_failure(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    z = pow(a, d, n)
    if z in (1, n - 1):
        return False
    for _ in range(1, s):
        z = z * z % n
        if z == n - 1:
            return False
    return True


first = int(sys.argv[1]) if len(sys.argv) > 1 else 135
last = int(sys.argv[2]) if len(sys.argv) > 2 else 150
here = Path(__file__).resolve().parent
ps = [q for q in range(2, 5000) if prime(q)]
total = 0
kinds = Counter()
for n in range(first, last + 1):
    row = ast.literal_eval((here / ('row-{}.gp'.format(n))).read_text())
    index, p, c, q, r, Q, cert, rejected = row
    require(index == n and p == ps[n] and Q == prod(ps[:n]), 'Primorial/index mismatch.')
    require(prime(q) and prime(r) and p <= q <= r and c == q * r < p**3,
            'Winning rough semiprime mismatch.')
    require(isinstance(cert, list) and cert[0][0] == Q + c, 'Certificate root mismatch.')
    require((c - 1) // p < ps[-1], 'Insufficient independent small-prime list.')
    smaller = sorted(a * b for a in ps if p <= a <= isqrt(c - 1)
                     for b in ps if a <= b <= (c - 1) // a)
    require(smaller == [entry[0] for entry in rejected], 'Missing smaller semiprime.')
    for d, (kind, base, residual) in rejected:
        value = Q + d
        require(2 <= base < value, 'Invalid witness base.')
        if kind == 1:
            require(pow(base, value - 1, value) == residual != 1, 'Invalid Fermat witness.')
        else:
            require(kind == 2 and mr_failure(value, base), 'Invalid MR witness.')
        kinds[(kind, base)] += 1
    total += len(rejected)
    print('PYTHON_MINIMALITY_PASS', n, c, 'smaller', len(rejected), 'ecpp_steps', len(cert))
print('SUCCESS independent rows', last - first + 1, 'rejections', total, 'witnesses', dict(kinds))
print('Winning primality certificates must also pass PARI primecertisvalid; not reimplemented here.')
