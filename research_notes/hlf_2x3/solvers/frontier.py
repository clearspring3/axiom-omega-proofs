import degree as D, json
from support_proof import quotient, test

y, H = quotient()
for j, n in [(0, 9), (1, 10)]:
    for d in range(5, 10):
        C = [s for s in range(8192) if s.bit_count() == n and test(H[j], s, d, y)]
        print(j, n, d, C, flush=True)
        found = False
        for s in C:
            try:
                o = D.solve(j, s, d)
            except AssertionError:
                print("failed", s)
                continue
            D.verify(j, s, o)
            json.dump([s, o], open(f"anf{j}_{d}_{s}.json", "w"))
            found = True
            assert max(m.bit_count() for m in o[j]) == d
        if found:
            break
