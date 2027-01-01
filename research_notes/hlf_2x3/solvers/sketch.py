import random, sys, struct


def sketch(y, H):
    rng = random.Random(20270101)
    p = [rng.getrandbits(11097) for _ in range(64)]
    for seq in [[y]] + H:
        for v in seq:
            w = (
                sum((((v & a).bit_count() & 1) << i) for i, a in enumerate(p))
                if v
                else 0
            )
            sys.stdout.buffer.write(struct.pack("<Q", w))
