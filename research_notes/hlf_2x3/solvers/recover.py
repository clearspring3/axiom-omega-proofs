from multi import *
import sys

for l in open(sys.argv[1]):
    i, j, a, b = map(int, l.split())
    P = {i: a, j: b}
    try:
        o = solve(P)
    except AssertionError:
        print(P, "no")
        continue
    verify(P, o)
    json.dump(o, open(f"pair_{i}_{j}_{a}_{b}.json", "w"))
