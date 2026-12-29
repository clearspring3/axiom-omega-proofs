# AXIOM-OMEGA — Public Formal Proof Certificates & Verified Discovery Artifacts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25754622.svg)](https://doi.org/10.5281/zenodo.25754622)

**ClearSpring Research Lab (`clearspring3`)** · [clearspring3.github.io](https://clearspring3.github.io/) · **Zenodo Record:** [10.5281/zenodo.25754622](https://zenodo.org/records/25754622)

This repository contains the **publicly verifiable mathematical proofs, exact rational tensor decompositions, standalone SMT-LIB2 (`.smt2`) certificates, Lean 4 (`bv_decide`) specifications, C99/AVX2 headers, and LaTeX preprints** produced by ClearSpring's autonomous discovery engine **AXIOM-OMEGA**. *(Discovery engine source remains private; every artifact below is independently verifiable from scratch.)*

---

## Quick Verification

```bash
# 1. Verify all 8 purified flip-cpd#6 structured FMM schemes (96,356 exact Fraction equations, 0 dependencies):
python fmm_exact_q/verify_flip_cpd_exact.py fmm_exact_q

# 2. Independently replay all 33 standalone SMT-LIB2 formal proofs in Z3 (requires z3-solver):
python verify_all_smt2.py

# 3. Compile & run the verified AVX2 FMA Block-32 algebra benchmarks (0.0 error, up to 4.07x speedup):
gcc -O3 -mavx2 -mfma -Wall -Wextra -o bench_algebras_avx2 simd_zk/bench_algebras_avx2.c -lm && ./bench_algebras_avx2
```

## Contents

| Directory | Verified Artifacts |
| :--- | :--- |
| [`fmm_exact_q/`](fmm_exact_q/) | All 8 purified `flip-cpd#6` structured FMM records (`sw-555` lifted to pure $\mathbb{Z}$, primes `5` & `17` eradicated from `kt-666`/`uk-666`/`wt-666`, `-33.7%` NNZ) + zero-dependency `verify_flip_cpd_exact.py` |
| [`algebras/`](algebras/) | **16D Sedenion World Record `R = 108`** ($\mathbb{Z}[1/2]$), **32D Pathions `R = 432`**, **`CGA(4,1) R = 147`**, **`Cl(3,1) R = 49`**, **`Cl(1,3) R = 56`**, **`PGA(3,0,1) R = 56`**, **Split-Octonion `R = 22` ($\mathbb{Z}$)**, **Jordan $H_3(\mathbb{R})=13, H_3(\mathbb{C})=24, H_4(\mathbb{R})=26$**, **Dual-Complex `R = 7` (optimal)**, and Lie brackets $\mathfrak{sl}(3), \mathfrak{so}(5), \mathfrak{sl}(4), \mathfrak{so}(6), \mathfrak{g}_2$ |
| [`simd_zk/`](simd_zk/) | **57 Z3-proven universal zero-compare SIMD & ZK-STARK/PQC theorems** (`omega_proven_theorems.h`, `bench_algebras_avx2.c`, `bench_omega_avx2.c`, `bench_zk_throughput.c`, JSON certificates) |
| [`smt2/`](smt2/) | **33 standalone SMT-LIB2 (`.smt2`) formal proof files** (27 bit-vector/ZK theorems + 6 weight-6 BB qLDPC minimum-distance proofs), all independently replayed `unsat` |
| [`lean4/`](lean4/) | **27 Lean 4.12+ (`bv_decide`) theorem specifications** (`AxiomOmegaBitvec.lean` + `lakefile.toml`, ready for `lake build`) |
| [`quantum/`](quantum/) | Exact TODD symmetric-$\mathbb{F}_2$-tensor T-count benchmarks (`GF(2^4)` AES oracle `154 -> 49`, `2^12` exact mod-8 verified) + 9 Z3-certified weight-6 Bivariate Bicycle qLDPC codes (`[[54,8,6]]`, `[[72,12,6]]`, `[[84,12,6]]`, ...) |
| [`papers/`](papers/) | LaTeX preprints for **Paper 1** (*Exact Dyadic Bilinear Algorithms + Verified AVX2 Compilation*) and **Paper 2** (*Zero-Compare 64-Bit SIMD & ZK-STARK Arithmetic*) |
