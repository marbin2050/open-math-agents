"""Exact residue checks for QuarticTernaryDivisors.md; Python standard library."""

from itertools import combinations_with_replacement


def signature(a, m):
    sign = 1 if a % 3 == 1 else -1
    v = a - sign
    h = 0
    while h < m and v % 3 == 0:
        h += 1
        v //= 3
    return sign, h, v % 3


def local_rule(a, m):
    _, h, c = signature(a, m)
    return h == m or (h % 2 == 0 and c == 2)


def subset_products(items, modulus):
    products = {1}
    for a in items:
        products |= {a * b % modulus for b in products}
    return products


def square_root_mod_three_power(a, m):
    """Return a root, or None, using exact digit lifting, not the local rule."""
    modulus = 3**m
    a %= modulus
    if a == 0:
        return 0
    v, unit = 0, a
    while unit % 3 == 0:
        v, unit = v + 1, unit // 3
    if v % 2 or unit % 3 != 1:
        return None
    z, power = 1, 3
    for _ in range(1, m - v):
        target_modulus = power * 3
        candidates = [z + d * power for d in range(3)]
        z = next(c for c in candidates if (c * c - unit) % target_modulus == 0)
        power = target_modulus
    root = z * 3 ** (v // 2)
    assert (root * root - a) % modulus == 0
    return root


def check_signature(items, e):
    m = 4 * e
    data = [signature(a, m) for a in items]
    h0 = min(h for _, h, _ in data)
    assert h0 <= 2 * e and h0 % 2 == 0
    negatives = sum(s == -1 for s, _, _ in data)
    assert negatives in (1, 3)
    assert all(h == h0 for s, h, _ in data if s == -1)
    for h in range(2, m, 2):
        assert sum(s == 1 and depth == h for s, depth, _ in data) <= 1
    positive_min = sum(s == 1 and h == h0 for s, h, _ in data)
    assert (positive_min, negatives) in ((1, 1), (0, 3))
    assert len(items) <= 2 * e + 1
    assert sum(a % 81 != 1 for a in items) <= 3


def check_mod_81():
    modulus = 81
    squares = {z * z % modulus for z in range(modulus)}
    allowed = {
        a for a in range(modulus)
        if a % 3 and (a - pow(a, -1, modulus)) % modulus in squares
    }
    assert allowed == {1, 17, 19, 44, 46, 71, 73, 80}
    assert all((a in allowed) == local_rule(a, 4)
               for a in range(modulus) if a % 3)
    expected = {
        (17, 19), (44, 46), (71, 73),
        (17, 17, 44), (17, 71, 71), (44, 44, 71),
    }
    actual, tested = set(), 0
    nontrivial = sorted(allowed - {1})
    # Do NOT impose the claimed three-factor bound in this enumeration.
    for length in range(9):
        for items in combinations_with_replacement(nontrivial, length):
            tested += 1
            if not any(signature(a, 4)[1] < 4 for a in items):
                continue
            product = 1
            for a in items:
                product = product * a % modulus
            if product != modulus - 1:
                continue
            if subset_products(items, modulus) <= allowed:
                check_signature(items, 1)
                actual.add(items)
    assert actual == expected, actual
    print("Modulo 81 admissible divisor residues:", sorted(allowed))
    print("Exhaustive non-1 residue multisets of lengths 0..8:", tested)
    print("All surviving multisets:", sorted(actual))


def check_sharp_families():
    for e in range(1, 7):
        m, modulus = 4 * e, 3 ** (4 * e)
        positives = [(1 - 3**h) % modulus for h in range(4, m, 2)]
        a = -10 % modulus
        product = a * a % modulus
        for p in positives:
            product = product * p % modulus
        c = -pow(product, -1, modulus) % modulus
        items = [a, a, c] + positives
        assert len(items) == 2 * e + 1
        total = 1
        for item in items:
            total = total * item % modulus
        assert total == modulus - 1
        products = subset_products(items, modulus)
        for d in products:
            assert local_rule(d, m)
            value = (d - pow(d, -1, modulus)) % modulus
            assert square_root_mod_three_power(value, m) is not None
        check_signature(items, e)
        print(f"Sharp residue model e={e}: {len(items)} occurrences, "
              f"{len(products)} distinct subset products; all square roots lifted")


def check_pure_power_obstruction():
    assert [pow(9, e, 11) for e in range(1, 6)] == [9, 4, 3, 5, 1]
    for e in range(1, 201):
        b = 2 * 3 ** (2 * e) + 1
        assert (b % 11 == 0) == (e % 5 == 4)
        if e % 5 == 4:
            assert b > 11
    assert 2 * 3**8 + 1 == 11 * 1193
    print("Pure-power exclusion e=4 mod5: exact order-5 certificate modulo 11;")
    print("  checked e=1..200; first B=13123=11*1193.")


if __name__ == "__main__":
    check_mod_81()
    check_sharp_families()
    check_pure_power_obstruction()
    print("SUCCESS: residue tests complete; no actual counterexample is asserted.")
