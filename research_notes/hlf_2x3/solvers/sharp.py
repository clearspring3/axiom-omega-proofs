import degree as D
from support_proof import quotient, test
import json

y, H = quotient()
for j, h in enumerate(H):
    for n in range(9, 14):
        cand = [s for s in range(8192) if s.bit_count() == n and test(h, s, 5, y)]
        print("relax", j, n, len(cand), flush=True)
        found = False
        for s in cand:
            try:
                o = D.solve(j, s, 5)
            except AssertionError:
                continue
            D.verify(j, s, o)
            json.dump([s, o], open(f"sharp{j}.json", "w"))
            found = True
            break
        if found:
            break
