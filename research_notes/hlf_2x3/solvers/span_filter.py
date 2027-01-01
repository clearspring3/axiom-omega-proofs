"""Deterministic binary linear projections for exact one-sided span exclusion."""

import random


def project(target, columns, width=96, seed=314159):
    """Return target and columns in the same GF(2) sketch. Recheck every hit."""
    assert width > 0
    rng = random.Random(seed)
    n = max(
        [target.bit_length()]
        + [max((x.bit_length() for x in row), default=0) for row in columns]
    )
    masks = [rng.getrandbits(n) for _ in range(width)]

    def encode(x):
        return (
            sum(((x & m).bit_count() & 1) << i for i, m in enumerate(masks)) if x else 0
        )

    return encode(target), [[encode(x) for x in row] for row in columns]


def contains(target, columns):
    basis = {}
    for x in columns:
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if x:
            basis[x.bit_length()] = x
    while target and target.bit_length() in basis:
        target ^= basis[target.bit_length()]
    return target == 0
