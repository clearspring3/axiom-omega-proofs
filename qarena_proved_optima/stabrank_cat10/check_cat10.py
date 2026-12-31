#!/usr/bin/env python3
"""
ClearSpring Research Lab — AXIOM-OMEGA
Independent Zero-Float Verifier for QArena `stabrank / cat-10` (r* = 9)

Verifies:
1. Exact zero-float Gaussian-integer (Z[i]) verification of the 9-term QArena
   accepted upper-bound witness (`cat10_witness_2299.json`, Qassim-Pashayan-Gosset 2021)
   across all 1,024 computational basis states (`2 * |cat_10>` exact match), plus
   independence and affine stabilizer validity of all 9 columns.
2. Full zero-float C99 replay (`cat10_kernel.c`) of all 6 lower-bound stages from
   scratch with zero stored search outputs:
     - Stage 1: Canonical 1,415 commuting-plane orbit reduction (2x sharper than
                2,800) + exact FWHT Pauli census + exact Z[i] rank-2 solver.
     - Stage 2: 43,940 Hermitian 4x4 Gaussian-integer determinants (7q unshared)
                + Bell annihilator existence on all 1,415 planes.
     - Stage 3: Shared-check 4-term classification on all 64 6q + 1,341 7q orbits
                matching all four 12-digit physical multiplicities (549,745,328,160).
     - Stage 4: (4a) Exact ray-lift anchor elimination on all 39 rejected 6q orbits
                (1,225 maximal groups, 0 anchors) + (4b) 15,483,069 integer real
                Gram matrix exhaustion + 315 real-target checks ({5,11} disjoint {1,3,7}).
     - Stage 5: 1,780 permits, 66 oriented orbits, 146 plane orbits (13 sig==555 +
                133 non-rank-3), all 52 complete weighted quartet catalogs (256,681
                quartets), and `six_mod` + `LiftTest::classify` across all 133
                non-rank-3 plane orbits (hist[3] == 0, zero unclassified survivors).
     - Stage 6: Six-site optimal triples (16 triples, 48 distinct rays on b_+, b_-,
                Facts 1-3) + local rank-3 characterization (4, 14, 42, 5) + `local_mod`
                Lemma 12 incidence check (0 exceptions across all 65 local outcomes).

Usage:
    python check_cat10.py                 # verify witness + compile & run all stages
    python check_cat10.py --witness-only  # verify 9-term witness only (< 0.1s)
    python check_cat10.py --stage 6       # run a single stage (1..6, or all)
"""

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WITNESS_PATH = HERE / "cat10_witness_2299.json"
KERNEL_C = HERE / "cat10_kernel.c"


def verify_witness_exact() -> None:
    """Zero-float exact Z[i] verification of QArena witness #2299 on all 1,024 basis states."""
    t0 = time.perf_counter()
    data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
    n = data["n"]
    assert n == 10, f"Expected n=10, got {n}"
    dim = 1 << n
    states = data["states"]
    assert len(states) == 9, f"Expected 9 states, got {len(states)}"

    # Exact QArena target: i^(|x|/2) on even Hamming weight, 0 on odd
    IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    target = []
    for x in range(dim):
        w = x.bit_count()
        target.append(IPOW[(w >> 1) & 3] if (w & 1) == 0 else (0, 0))

    # Exact Gaussian-integer coefficients summing to 2 * target
    coeffs = [
        (8, 0), (-2, 2), (-2, -2), (-2, 2), (0, -1),
        (1, 0), (-2, -2), (1, 0), (0, 1),
    ]

    acc_r = [0] * dim
    acc_i = [0] * dim
    for idx, (st, (cr, ci)) in enumerate(zip(states, coeffs)):
        h = int(st["h"], 2)
        G = [int(g, 2) for g in st["G"]]
        Q = st["Q"]
        L = st["L"]
        k = len(G)
        assert len(L) == k, f"State {idx}: len(L) != len(G)"

        # Check F2 linear independence of G rows (valid affine subspace of dim k)
        basis = []
        for g in G:
            v = g
            for b in basis:
                v = min(v, v ^ b)
            assert v != 0, f"State {idx}: linearly dependent G rows!"
            basis.append(v)
            basis.sort(reverse=True)

        # Evaluate state exactly over Z[i]
        seen = 0
        for y in range(1 << k):
            x = h
            ph = 0
            for t in range(k):
                if (y >> t) & 1:
                    x ^= G[t]
                    ph += L[t]
            for a, b in Q:
                if ((y >> a) & 1) and ((y >> b) & 1):
                    ph += 2
            vr, vi = IPOW[ph & 3]
            acc_r[x] += cr * vr - ci * vi
            acc_i[x] += cr * vi + ci * vr
            seen += 1
        assert seen == (1 << k)

    mismatches = 0
    for x in range(dim):
        tr, ti = target[x]
        if acc_r[x] != 2 * tr or acc_i[x] != 2 * ti:
            mismatches += 1
    assert mismatches == 0, f"Witness mismatch on {mismatches}/1024 amplitudes!"
    dt = time.perf_counter() - t0
    print(f"[PASS] Exact Z[i] witness check (`cat10_witness_2299.json`, r=9): "
          f"1,024/1,024 amplitudes exact (sum == 2 * |cat_10>) in {dt:.3f}s")


def compile_and_run_kernel(stage: str) -> None:
    exe = HERE / ("cat10_kernel.exe" if os.name == "nt" else "cat10_kernel")
    if not exe.exists() or exe.stat().st_mtime < KERNEL_C.stat().st_mtime:
        cmd = ["gcc", "-O3", "-march=native", str(KERNEL_C), "-lm", "-o", str(exe)]
        print("Compiling:", " ".join(cmd))
        subprocess.run(cmd, check=True)
    cmd = [str(exe), "--stage", stage]
    print("Running:", " ".join(cmd))
    subprocess.run(cmd, check=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float verifier for QArena stabrank/cat-10 (r*=9)")
    ap.add_argument("--witness-only", action="store_true", help="Only verify the 9-term upper-bound witness")
    ap.add_argument("--stage", default="all", help="C99 lower-bound stage to run: all, 1, 2, 3, 4, 5, 6")
    args = ap.parse_args()

    verify_witness_exact()
    if not args.witness_only:
        compile_and_run_kernel(args.stage)


if __name__ == "__main__":
    main()
