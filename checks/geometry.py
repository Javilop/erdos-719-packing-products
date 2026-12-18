"""Small independent checks for Products of maximum packings of four-sets.

All loops use exact finite sets or integers. Nothing here is an input to
the mathematical proof. Run with Python 3.10+ without optimization.
"""
from itertools import combinations, product, permutations
from collections import Counter

F = frozenset
U = F(range(4))
types = ("D", "R")


def subsets(s, n):
    return [F(t) for t in combinations(sorted(s), n)]


def touches(x, y):
    return len(x & y) >= 3


def local(i, x):
    return (U - {i}) | {x}


def covered(family, marks):
    return all(any(c <= t for c in marks) for t in family)


def both_orders():
    # Build witnesses from the contact conditions alone.
    # Of the five points in the union of the two ends, at least
    # four come from the union of the two locals.
    quads = [q for q in subsets(range(7), 4) if not touches(U, q)]
    out = Counter()
    for i, j in permutations(range(4), 2):
        b = U - {i, j}
        t, u = local(i, 4), local(j, 5)
        for p, q in permutations(quads, 2):
            h = p & q
            if len(h) != 3 or not touches(t, p) or not touches(u, q):
                continue
            if touches(t, q) or touches(u, p):
                continue
            w = p | q
            if h & U == b:
                assert p - h == {4} and q - h == {5}
                out["A"] += 1
            else:
                assert len(h & b) == 1 and h - b == {4, 5}
                assert p - h == {j} and q - h == {i}
                out["B"] += 1
            # Force each of the two possible extra payments in turn.
            # Test the entire five-set plus a fresh page and both orders.
            for x in (4, 5):
                targets = subsets(w, 4) + [h | {7}, local(i, x), local(j, x), U]
                fixed = [h, b | {x}] + [U - {v} for v in b]
                assert any(covered(targets, fixed + [a]) for a in subsets(w, 3))
    return dict(sorted(out.items()))


def lists():
    # Representatives up to ordering of directions by size and renaming tips.
    def visit(a, hi):
        if len(a) == 4:
            yield a
            return
        for d in range(1, 1 + (len(a[-1]) if a else 4)):
            for r in range(1 + min(d, hi - 4)):
                for old in combinations(range(4, hi), r):
                    y = F(old) | F(range(hi, hi + d - r))
                    if d == 1 and y in a:
                        continue
                    v = a + (y,)
                    if all(sum(len(b - {x}) for b in v) - len(z) + 1 <= 3
                           for z in v for x in z):
                        yield from visit(v, hi + d - r)
    return list(visit((), 4))


def check_profiles():
    count = Counter()
    for a in lists():
        tips = F().union(*a)
        if all(len(z) == 1 for z in a) and len(tips) == 4:
            mode = "D"
        else:
            assert len(tips) == 2 and max(map(len, a)) == 2
            mode = "R"
        apps = [(i, x, local(i, x)) for i, s in enumerate(a) for x in s]
        pairs = list(combinations(range(4), 2))
        options = []
        for i, j in pairs:
            names = {F([x, y]) for x in a[i] for y in a[j] if x != y}
            assert len(names) == 1
            x, y = sorted(next(iter(names)))
            options.append((i, j, x, y, U - {i, j}))

        def extend(groups, hi):
            if len(groups) == 6:
                # Read off all contacts, including unprescribed ones.
                for i, j, x, y, b in options:
                    p, q = groups[pairs.index((i, j))]
                    assert (p & q) & U == b
                    assert p - q == {x} and q - p == {y}
                    for tip in (x, y):
                        marks = [b | {tip}, b | {y if tip == x else x}]
                        marks += [U - {t} for t in b]
                        assert covered([U] + [e for _, _, e in apps], marks)
                for i, x, t in apps:
                    adj = [(k, r) for k, g in enumerate(groups) for r in g if touches(t, r)]
                    assert sorted(k for k, _ in adj) == [k for k, p in enumerate(pairs) if i in p]
                    assert len({t & r for k, r in adj}) == 3
                count[mode] += 1
                return
            i, j, x, y, b = options[len(groups)]
            for z in range(hi + 1):
                if z in b:
                    h = F([z, x, y])
                    g = (h | {i}, h | {j})
                elif z not in U | {x, y}:
                    h = b | {z}
                    g = (h | {x}, h | {y})
                else:
                    continue
                if any(touches(r, s) for f in groups for r in f for s in g):
                    continue
                if any(all(touches(t, r) for r in g) for i0, x0, t in apps):
                    continue
                extend(groups + [g], max(hi, z + 1))
        extend([], max(tips) + 1)
    return dict(sorted(count.items()))


def shared_request():
    # Two distinct zones {0,1},{0,2} of the common group H={0,1,2}.
    # The points 3,4 are its tips. Allow all coincidences of outer pairs.
    totals = Counter()
    for c, d in permutations(range(5, 9), 2):
        u, v = F([0, 1, 5, 6]), F([0, 2, c, d])
        if touches(u, v):
            continue
        fronts = [F([0, 1, 5, 3]), F([0, 1, 6, 4]),
                  F([0, 2, c, 3]), F([0, 2, d, 4])]
        collision = [(a, b) for a, b in combinations(fronts, 2) if touches(a, b)]
        if collision:
            assert (5 == c) or (6 == d)
            assert all(len((a & b) & {3, 4}) == 1 for a, b in collision)
            assert all((a & b) & {5, 6} for a, b in collision)
            totals["same_side"] += 1
        else:
            assert 5 != c and 6 != d
            totals["compatible"] += 1
    return dict(sorted(totals.items()))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for title, f in (("ordered witnesses", both_orders),
                     ("rigid list profiles", lambda: len(lists())),
                     ("compatible six-group patterns", check_profiles),
                     ("shared request patterns", shared_request)):
        print(title, f())


if __name__ == "__main__":
    main()
