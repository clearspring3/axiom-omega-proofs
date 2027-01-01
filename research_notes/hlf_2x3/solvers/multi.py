"""Generate constructive sharpness witnesses without reading the incumbent."""

from itertools import combinations
import json

E = [(0, 1), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (4, 5)]


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length() - 1
        x -= v


def rows():
    for r in range(8192):
        M = [(r & (1 << i)) for i in range(6)]
        for j, (u, v) in enumerate(E):
            if r >> (6 + j) & 1:
                M[u] |= 1 << v
                M[v] |= 1 << u
        for m in range(1, 64):
            if any((x & m).bit_count() % 2 for x in M):
                continue
            q = (m & r).bit_count() + 2 * sum(
                (r >> (6 + j)) & (m >> u) & (m >> v) & 1 for j, (u, v) in enumerate(E)
            )
            assert q % 2 == 0
            yield r, m, q // 2 % 2


def zeta(v):
    for i in range(13):
        for j in range(8192):
            if j >> i & 1:
                v[j] ^= v[j ^ (1 << i)]
    return v


def solve(P):
    # degree <=4 in other outputs, unconstrained ANF on s for j
    names = [None]
    lookup = []
    for k in range(6):
        c = [0] * 8192
        for m in range(8192):
            if not m & ~P[k] if k in P else m.bit_count() <= 4:
                c[m] = 1 << len(names)
                names.append((k, m))
        lookup.append(zeta(c))
    B = {}
    for r, m, t in rows():
        a = t
        for k in bits(m):
            a ^= lookup[k][r]
        while a > 1:
            h = a.bit_length() - 1
            if h not in B:
                B[h] = a
                break
            a ^= B[h]
        assert a != 1
    sol = 1
    for i, b in sorted(B.items()):
        if (b & sol).bit_count() % 2:
            sol |= 1 << i
    out = [[] for _ in range(6)]
    for i in bits(sol - 1):
        k, m = names[i]
        out[k].append(m)
    return out


def verify(P, out):
    assert len(out) == 6 and all(
        len(set(g)) == len(g) and all(0 <= m < 8192 for m in g) for g in out
    )
    tables = [zeta([int(m in g) for m in range(8192)]) for g in map(set, out)]
    degrees = [max((v.bit_count() for v in g), default=0) for g in out]
    assert all(degrees[k] <= 4 for k in range(6) if k not in P)
    for j, s in P.items():
        assert not any(m & ~s for m in out[j])
    count = 0
    for r, m, t in rows():
        count += 1
        assert sum(tables[k][r] for k in bits(m)) % 2 == t
    assert count == 14976
    print(P, degrees, count, flush=True)
