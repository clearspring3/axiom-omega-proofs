if not __debug__:
    raise RuntimeError("Enable Python assertions")
from support_proof import quotient
from multi import verify
from check7 import check
from span_filter import project
from collections import Counter
import json, sys

y, H = quotient(6)
p, Q = project(y, H)
with open(sys.argv[1]) as rows:
    survivors = list(check(p, Q, rows))
print("after second projection", len(survivors))
R = list(check(y, H, (" ".join(map(str, t)) for t in survivors)))
assert Counter((i, j) for i, j, a, b in R) == {
    (0, 1): 5,
    (0, 2): 1,
    (0, 3): 4,
    (0, 4): 5,
    (0, 5): 7,
    (1, 4): 2,
}
assert set(R) == {tuple(map(int, l.split())) for l in open("exact7")}
assert len(R) == len(set(R)) == 24
for i, j, a, b in R:
    P = {i: a, j: b}
    verify(P, json.load(open(f"pair_{i}_{j}_{a}_{b}.json")))
    # Any support of six can be enlarged to seven in seven ways.
    assert sum(1 for u, v, r, t in R if (u, v) == (i, j) and r == a) < 7
    assert sum(1 for u, v, r, t in R if (u, v) == (i, j) and t == b) < 7
print("PASS", len(R))
