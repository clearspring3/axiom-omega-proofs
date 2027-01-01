"""Self-contained reproduction with threshold.py. Python 3.11+, integer arithmetic."""

from threshold import rows, zeta, bits, verify
from itertools import combinations
import json

R = list(rows())


def xor(xs):
    z = 0
    for v in xs:
        z ^= v
    return z


def quotient(n=2):
    # In the lower bound even the special output has the full degree-four space.
    M = {m: j for j, m in enumerate(m for m in range(8192) if m.bit_count() <= 4)}
    t = zeta([1 << M[m] if m in M else 0 for m in range(8192)])
    B = {}
    W = {}
    ann = []
    for i, (r, m, y) in enumerate(R):
        v = xor(t[r] << (j * len(M)) for j in bits(m))
        w = 1 << i
        while v:
            k = v.bit_length()
            if k not in B:
                B[k] = v
                W[k] = w
                break
            v ^= B[k]
            w ^= W[k]
        if not v:
            ann.append(w)
    assert len(B) + len(ann) == 14976
    print("rank and dual dimension", len(B), len(ann), flush=True)
    by = [0] * len(R)
    for k, w in enumerate(ann):
        while w:
            i = w.bit_length() - 1
            by[i] ^= 1 << k
            w ^= 1 << i
    H = [[0] * 8192 for _ in range(n)]
    y = 0
    for (r, m, t), s in zip(R, by):
        if t:
            y ^= s
        for j in range(n):
            if m >> j & 1:
                H[j][r ^ 8191] ^= s
    return y, [zeta(h)[::-1] for h in H]


def reduce(v, b):
    while v and v.bit_length() in b:
        v ^= b[v.bit_length()]
    return v


def test(h, s, d, y):
    b = {}
    m = s
    while m:
        if 5 <= m.bit_count() <= d:
            v = reduce(h[m], b)
            if v:
                b[v.bit_length()] = v
        m = (m - 1) & s
    return not reduce(y, b)


if __name__ == "__main__":
    y, H = quotient()
    assert y
    for j, h in enumerate(H):
        assert all(not x for m, x in enumerate(h) if m.bit_count() <= 4)
        threshold = 9 + j
        small = [s for s in range(8192) if s.bit_count() == threshold - 1]
        assert not any(test(h, s, 13, y) for s in small)
        print("excluded", j, len(small), flush=True)
        s = 8191 ^ sum(1 << v for v in [[2, 9, 11, 12], [10, 11, 12]][j])
        verify(j, s, json.load(open(f"threshold{j}.json")))
        for n in range(threshold, 12):
            W = [s for s in range(8192) if s.bit_count() == n]
            print(
                "degree-five relaxation",
                j,
                n,
                sum(test(h, s, 5, y) for s in W),
                flush=True,
            )
