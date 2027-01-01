from support_proof import test, reduce


def check(y, H, rows):
    for line in rows:
        i, j, a, b = map(int, line.split())
        B = {}
        for u, s in [(i, a), (j, b)]:
            while s:
                if s.bit_count() >= 5:
                    x = reduce(H[u][s], B)
                    if x:
                        B[x.bit_length()] = x
                s = (s - 1) & (a if u == i else b)
        if not reduce(y, B):
            yield i, j, a, b
