"""Independent packing, cover and closure tests on concrete families."""
from functools import lru_cache
from itertools import combinations

F = frozenset


def subsets(s, n):
    return [F(c) for c in combinations(sorted(s), n)]


def contacts(t, v):
    return len(t & v) >= 3


def check(family, groups, marks):
    assert all(len(t) == 4 for t in family)
    for g in groups:
        assert len(g) in (1, 2) and len(set(g)) == len(g)
        assert set(g) <= family
        assert all(contacts(t, s) for t, s in combinations(g, 2))
    assert all(not contacts(t, s) for g, w in combinations(groups, 2)
               for t in g for s in w)
    assert all(len(a) == 3 for a in marks)
    assert len(set(marks)) <= 3 * len(groups)
    assert all(any(a <= t for a in marks) for t in family)
    for t in family:
        hits = [g for g in groups if all(contacts(t, e) for e in g)]
        assert hits
        assert any(len(g) == 2 for g in hits) or len(hits) == 1


def packing(family):
    # Maximum independent set, with component factorization.
    t = sorted(family, key=sorted)
    adj = [sum(1 << j for j, b in enumerate(t) if contacts(a, b)) for a in t]

    @lru_cache(maxsize=None)
    def solve(s):
        if not s:
            return 0
        part, todo = 0, s & -s
        while todo:
            u = todo & -todo
            part |= u
            todo = (todo | (adj[u.bit_length() - 1] & s)) & ~part
        if part != s:
            return solve(part) + solve(s ^ part)
        i = max((i for i in range(len(t)) if (s >> i) & 1),
                key=lambda j: (s & adj[j]).bit_count())
        if s & ~adj[i] == 0:
            return 1
        return max(solve(s ^ (1 << i)), 1 + solve(s & ~adj[i]))
    return solve((1 << len(t)) - 1)


def closure(family):
    shadow = {a for t in family for a in subsets(t, 3)}
    return {t for t in subsets(F().union(*family), 4)
            if all(a in shadow for a in subsets(t, 3))}


def create(modes, extras):
    # The cores share 0,1. The connecting pages have base 0,1,2.
    family, groups, marks = set(), [], []
    spine = F([0, 1, 2])
    for n, mode in enumerate(modes):
        d = 10 + 12 * n
        u = F([0, 1, d, d+1])
        tips = {v: d+2+i for i, v in enumerate(sorted(u))}
        family.add(u)
        groups.append((u,))
        for i in u:
            use = [tips[i]] if mode == "D" else [d+2, d+3]
            family.update((u - {i}) | {x} for x in use)
        for k, (i, j) in enumerate(combinations(sorted(u), 2)):
            b = u - {i, j}
            h = b | {d+6+k}
            x, y = (tips[i], tips[j]) if mode == "D" else (d+2, d+3)
            g = (h | {x}, h | {y})
            family.update(g)
            groups.append(g)
            marks.append(h)
            if k == 0:
                marks.extend([b | {x}, b | {y}])
                marks.extend(u - {b0} for b0 in sorted(b))
        family.add(spine | {d})
    fresh = [spine | {1000+k} for k in range(extras)]
    family.update(fresh)
    groups.append(tuple(fresh[:2]))
    marks.append(spine)
    return family, groups, marks


def negative_control(test):
    try:
        test()
    except AssertionError:
        return 1
    raise AssertionError("a negative control was accepted")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for mode in ("D", "R", "DR", "DDR", "DDRR"):
        a, b, c = create(mode, 5)
        check(a, b, c)
        m = packing(a)
        assert m == len(b) == 7 * len(mode) + 1
        assert closure(a) == a
        print("cores", mode, "members", len(a), "packing", m,
              "faces in sample cover", len(set(c)))
    a, b, c = create("DR", 5)
    n = negative_control(lambda: check(a, b, c[:-1]))
    n += negative_control(lambda: check(a, b + b[:1], c))
    n += negative_control(lambda: check(a, b[:-1] + [(b[-1][0], b[-1][0])], c))
    n += negative_control(lambda: check(a | {F(range(4, 8))}, b, c))
    print("rejected mutations", n)


if __name__ == "__main__":
    main()
