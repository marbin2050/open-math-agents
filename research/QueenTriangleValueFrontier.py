"""Exact finite diagnostics for A286297; no infinite conclusion from a prefix."""

from argparse import ArgumentParser
from time import perf_counter


def reference(rows):
    columns, xs, ys, board = {}, {}, {}, {}
    for r in range(rows + 1):
        used = set()
        for c in range(-r, r + 1):
            blocked = used | columns.get(c, set()) | xs.get(r+c, set()) | ys.get(r-c, set())
            v = 0
            while v in blocked:
                v += 1
            board[r, c] = v
            used.add(v)
            columns.setdefault(c, set()).add(v)
            xs.setdefault(r+c, set()).add(v)
            ys.setdefault(r-c, set()).add(v)
    return board


def main():
    parser = ArgumentParser()
    parser.add_argument("--rows", type=int, default=1000,
                        help="process rows 0 through this number, inclusive")
    parser.add_argument("--values", type=int, default=16)
    args = parser.parse_args()
    assert args.rows >= 5 and args.values > 0
    start = perf_counter()
    short = reference(min(args.rows, 32))
    size = 2 * args.rows + 1
    columns, xs, ys = ([0] * size for _ in range(3))
    counts, first_bad, negatives, right_first, excess = {}, None, {}, {}, {}
    prefix = []
    for r in range(args.rows + 1):
        used = 0
        for c in range(-r, r + 1):
            blocked = used | columns[c + args.rows] | xs[r + c] | ys[r - c]
            bit = (blocked + 1) & ~blocked
            v = bit.bit_length() - 1
            if r <= 32:
                assert v == short[r, c], (r, c, v, short[r, c])
            used |= bit
            columns[c + args.rows] |= bit
            xs[r + c] |= bit
            ys[r - c] |= bit
            if r < 6:
                prefix.append(v)
            if c < 0:
                j = counts.get(v, 0) + 1
                counts[v] = j
                excess[v] = max(excess.get(v, 0), -c - j)
                if -c > j + v and first_bad is None:
                    first_bad = (r, c, v, j)
                if v < args.values:
                    negatives.setdefault(v, set()).add(-c)
            s = r - c
            if v < args.values and s <= 20:
                right_first.setdefault((v, s), r)
    assert prefix == [0, 1, 2, 3, 2, 0, 4, 1, 5, 3, 1, 5, 6, 0, 4, 2,
                      4, 5, 0, 2, 1, 7, 3, 6, 8, 5, 3, 1, 4, 6, 8, 9, 2, 7, 0, 10]
    checked = 0
    for v in range(args.values):
        for s in range(21):
            bound = 39 * (v + 2 * s)
            if bound <= args.rows:
                assert (v, s) in right_first, (v, s, bound)
                assert right_first[v, s] <= bound, (v, s, right_first[v, s], bound)
                checked += 1
    print("rows", args.rows + 1, "cells", (args.rows + 1) ** 2)
    print("first frontier violation (row,column,value,negative-occurrence-number)", first_bad)
    for v in range(args.values):
        seen = negatives.get(v, set())
        missing = 1
        while missing in seen:
            missing += 1
        print("value", v, "negative_count", len(seen), "max_magnitude", max(seen, default=0),
              "first_missing", missing, "max_chronological_excess", excess.get(v, 0))
    print("fully covered right-strip bounds checked", checked)
    print("seconds", round(perf_counter() - start, 3))


if __name__ == "__main__":
    main()
