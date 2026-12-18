"""Supplementary finite checks of the local choices and savings."""
from collections import Counter
from itertools import product, permutations, combinations

COLORS = range(3)


def check(test, note):
    if not test:
        raise ValueError(note)


def records():
    # A missing record has value -1. Colors record omissions.
    tests = 0
    for marks in (3, 4):
        for rec in product((-1, 0, 1, 2), repeat=marks):
            if marks == 4 and any(rec.count(c) > 2 for c in COLORS):
                continue
            usable = [c for c in COLORS if sum(r != c for r in rec) >= 2]
            check(len(usable) >= marks - 1, ("records", rec))
            tests += 1
    return tests


def lateral():
    tests = 0
    for n in (3, 4):
        for lost in product(COLORS, repeat=n):
            # lost[i] is the one color in which the mark is omitted.
            feasible = any(all(lost[p[c]] != c for c in COLORS)
                           for p in permutations(range(n), 3))
            cost = len(set(lost))
            if not feasible:
                check(cost == 1, ("uniform exception", lost))
                rest = [c for c in COLORS if c != lost[0]]
                check(all(lost[i] != c for i, c in enumerate(rest)), "two slots")
            check(n - cost - int(not feasible) >= n - 3, ("balance", lost))
            if n == 3:
                for extra in COLORS:
                    spent = len(set(lost) | {extra})
                    check(4 - spent - int(not feasible) >= 1, ("companion", lost))
            tests += 1
    return tests


def grouped():
    # For g >= 3, 3g releases pay <= 3 purchases and <= 2g losses.
    tests = 0
    for n, k in product((3, 4), repeat=2):
        for x in product(COLORS, repeat=n):
            for y in product(COLORS, repeat=k):
                losses = 2 + int(len(set(x)) == 1) + int(len(set(y)) == 1)
                check(n + k >= len(set(x + y)) + losses, ("merged", x, y))
                tests += 1
    return tests


def slot_pairs():
    # Pair records of four-marked recipients before graph coloring.
    tests = 0
    for n in (3, 4):
        for rec in product(range(4), repeat=n):
            if max(Counter(rec).values()) > 2:
                continue
            good = any(all(rec[p[i]] != rec[p[i+1]] for i in range(0, n-1, 2))
                       for p in permutations(range(n)))
            check(good, ("pairing", rec))
            tests += 1
    return tests


def switches():
    # Two allowed omissions per contact in Section 3.
    tests = 0
    positions = range(4)
    for count in (2, 3, 4):
        active = range(count)
        pairs = list(combinations(active, 2))
        # Equal labels give identical tips. The first count labels are
        # y_0, ..., y_(count-1). The other labels are external.
        for tips in product(range(2 * count), repeat=count):
            if any(tips[i] == i for i in active):
                continue
            options = [list(combinations(set(positions)-{i, tips[i]}, 2))
                       for i in active]
            for choices in product(*options):
                def valid(c):
                    for i, j in pairs:
                        if tips[i] == tips[j] and c[i] == j and c[j] == i:
                            return False
                        if tips[i] == j and tips[j] == i and c[i] == c[j]:
                            return False
                    return True
                check(any(valid(c) for c in product(*choices)), ("tips", tips, choices))
                tests += 1
    return tests


def examples():
    # Check the packing witnesses for three sizes of each example.
    # The left-label obstruction also certifies maximal size.
    count = 0
    for n in (4, 5, 6):
        b = frozenset((-2, -1))
        rows = [b | {i, i+n} for i in range(n)]
        z = 2*n
        tests = [rows + [b | {i, z} for i in range(n)],
                 [b | {i, n + (i+t) % n} for i in range(n) for t in range(4)]]
        for family in tests:
            check(all(r in family for r in rows), "rows")
            # All sets contain b and one of n left labels. No packing
            # can repeat a left label.
            check(all(b <= t and len(t & set(range(n))) == 1 for t in family), "left")
            check(all(len(x & y) == 2 for x, y in combinations(rows, 2)), "packing")
            for r in rows:
                private = [t for t in family if t != r and len(r & t) == 3 and
                           all(len(u & t) < 3 for u in rows if u != r)]
                check(len({t & r for t in private}) <= 1, "marks")
                for f in combinations(r, 3):
                    check(sum(set(f) <= t for t in family) <= 4, "multiplicity")
            count += 1
    return count


if __name__ == "__main__":
    for test in (records, lateral, grouped, slot_pairs, switches, examples):
        print(test.__name__, test())
