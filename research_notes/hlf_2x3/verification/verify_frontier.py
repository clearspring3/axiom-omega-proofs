"""Check both directions, including every minimal support at each break."""

import json, functools, operator
from support_proof import quotient, test
from degree import verify

assert __debug__
y, H = quotient()
assert y and all(not x for h in H for m, x in enumerate(h) if m.bit_count() <= 4)
for j, n, d, expected in [
    (0, 9, 5, []),
    (0, 10, 5, [json.load(open("sharp0.json"))[0]]),
    (0, 9, 6, [1531, 7417, 7503]),
    (1, 10, 5, [2559, 3579, 5503, 5630, 6639, 7535]),
]:
    h = H[j]
    if j or d == 6:
        assert not any(test(h, s, 13, y) for s in range(8192) if s.bit_count() == n - 1)
    assert [
        s for s in range(8192) if s.bit_count() == n and test(h, s, d, y)
    ] == expected
    for s in expected:
        mask, o = json.load(
            open("sharp0.json" if j == 0 and d == 5 else f"anf{j}_{d}_{s}.json")
        )
        assert len(o) == 6 and all(
            len(set(g)) == len(g) and all(0 <= v < 8192 for v in g) for g in o
        )
        assert mask == s == functools.reduce(operator.or_, o[j])
        assert max(x.bit_count() for x in o[j]) == d
        verify(j, s, o)
print("PASS")
