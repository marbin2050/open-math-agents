"""Finite state-cycle certificates for the left boundary strips of A286297.

Each lower-strip certificate is used as an exact infinite translated cycle.
No numerical prefix test is used to infer an infinite period.
"""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from math import lcm


def height(s):
    return (s + 1) // 2


def bound(s):
    return 2 * s + s // 2


def channels(s):
    result = []
    for d in range(1, s + 1):
        q = s - d
        result += [(q, height(s) - height(q)),
                   (q, height(s) - d - height(q))]
    result += [(s - 2 * d, 0) for d in range(1, s // 2 + 1)]
    assert len(result) == bound(s)
    return result


@dataclass(frozen=True)
class Certificate:
    s: int
    forcing_start: int
    forcing_period: int
    start: int
    period: int
    mask: int
    values: tuple

    def at(self, t):
        assert t >= 0
        if t < len(self.values):
            return self.values[t]
        cycles, remainder = divmod(t - self.start, self.period)
        return self.values[self.start + remainder] + cycles * self.period


def certify(s, earlier, limit):
    moves = channels(s)
    B = bound(s)
    T = max([B] + [earlier[q].start - d for q, d in moves])
    P = lcm(*(earlier[q].period for q, _ in moves))

    def forbidden(t):
        return {earlier[q].at(t + d) for q, d in moves if t + d >= 0}

    used, seen, values = set(), {}, []
    head = 0
    for t in range(limit + 1):
        if t >= T:
            assert head >= t - B
            assert t + B not in used
            mask = sum(1 << j for j in range(2 * B) if t - B + j in used)
            key = t % P, mask
            if key in seen:
                a = seen[key]
                cert = Certificate(s, T, P, a, t - a, mask, tuple(values))
                break
            seen[key] = t
        blocked = forbidden(t)
        v = head
        while v in used or v in blocked:
            v += 1
        assert abs(v - t) <= B
        values.append(v)
        used.add(v)
        while head in used:
            head += 1
    else:
        raise RuntimeError(f"strip {s}: no repeated state within {limit} steps")

    # Replay the closed cycle using ONLY the finite window, never the full used set.
    state = cert.mask
    for t in range(cert.start, cert.start + cert.period):
        blocked = forbidden(t)
        candidates = [j for j in range(2 * B + 1)
                      if not (state >> j & 1) and t - B + j not in blocked]
        assert candidates
        j = min(candidates)
        assert t - B + j == cert.values[t]
        state |= 1 << j
        assert state & 1  # The discarded leftmost value has already appeared.
        state >>= 1
        assert not (state >> (2 * B))  # The new rightmost slot is unused.
    assert state == cert.mask
    assert cert.period % cert.forcing_period == 0
    return cert


def direct_board(rows):
    cols, left, right = defaultdict(set), defaultdict(set), defaultdict(set)
    board = {}
    for r in range(rows + 1):
        row = set()
        for c in range(-r, r + 1):
            blocked = row | cols[c] | left[r + c] | right[r - c]
            v = 0
            while v in blocked:
                v += 1
            board[r, c] = v
            row.add(v)
            cols[c].add(v)
            left[r + c].add(v)
            right[r - c].add(v)
    return board


def main():
    parser = ArgumentParser()
    parser.add_argument("--strips", type=int, default=8, help="largest s")
    parser.add_argument("--max-steps", type=int, default=200000)
    parser.add_argument("--rows", type=int, default=64)
    args = parser.parse_args()
    assert args.strips >= 0 and args.rows >= 5 and args.max_steps > 0
    certs = []
    print("s B forcing_start forcing_period cycle_start period state_hex max_displacement")
    for s in range(args.strips + 1):
        z = certify(s, certs, args.max_steps)
        certs.append(z)
        displacement = max(abs(v - t) for t, v in enumerate(z.values))
        print(s, bound(s), z.forcing_start, z.forcing_period,
              z.start, z.period, hex(z.mask), displacement)
    board = direct_board(args.rows)
    prefix = [0, 1, 2, 3, 2, 0, 4, 1, 5, 3, 1, 5, 6, 0, 4, 2,
              4, 5, 0, 2, 1, 7, 3, 6, 8, 5, 3, 1, 4, 6, 8, 9, 2, 7, 0, 10]
    actual = [board[r, c] for r in range(6) for c in range(-r, r + 1)]
    assert actual == prefix  # First six rows in the primary OEIS entry.
    comparisons = 0
    for (r, c), v in board.items():
        s = r + c
        if s <= args.strips:
            assert certs[s].at(r - height(s)) == v
            comparisons += 1
    print("independent full-board comparisons:", comparisons)
    print("all finite-cycle closures and OEIS initial rows verified")


if __name__ == "__main__":
    main()
