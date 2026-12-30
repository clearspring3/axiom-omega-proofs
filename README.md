# AXIOM-OMEGA — Public Formal Proof Certificates & Verified Discovery Artifacts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25754622.svg)](https://doi.org/10.5281/zenodo.25754622)

**ClearSpring Research Lab (`clearspring3`)** · [clearspring3.github.io](https://clearspring3.github.io/) · **Zenodo Record:** [10.5281/zenodo.25754622](https://zenodo.org/records/25754622)

This repository contains the **publicly verifiable mathematical proofs, exact rational tensor decompositions, zero-float-trust exact-rational / `__int128` Krawczyk fixed-point certificates, standalone SMT-LIB2 (`.smt2`) proofs, Lean 4 (`bv_decide`) specifications, C99/AVX2 headers, and LaTeX preprints** produced by ClearSpring's autonomous discovery engine **AXIOM-OMEGA**. *(Discovery engine source remains private; every artifact below is independently verifiable from scratch.)*

---

## Highlights in `v1.2.0`

- **Frobenius-Metric Waring Collapse + Zero-Float-Trust Exact Krawczyk Proofs (5 Champion Real-Rank Certificates):**
  - **27D Exceptional Albert Jordan Algebra $J_3(\mathbb{O})$ ($F_4 / E_6$):** **`729 -> 142`** (`5.13×`, `-119` below our exact-$\mathbb{Q}$ `261`) — certified via standalone zero-float-trust C99 `__int128` Krawczyk verifier (`OVERFLOW=0`, `kappa = 1.561e-3 << 1`, `rho = 1e-9`, all `19,683` coords verified!).
  - **15D Quaternionic QM Jordan Algebra $H_3(\mathbb{H})$:** **`225 -> 49`** (`4.59×`, exact `Fraction` Krawczyk `kappa = 3.97e-6`, `rho = 1e-11`).
  - **9D Qutrit Observables Jordan Algebra $H_3(\mathbb{C})$:** **`81 / 24 -> 21`** (exact `Fraction` Krawczyk `kappa = 4.65e-7`, `rho = 1e-11`).
  - **6D Symmetric Jordan Algebra $H_3(\mathbb{R})$:** **`36 / 13 -> 12`** (exact `Fraction` Krawczyk `kappa = 1.25e-8`, `rho = 1e-11`).
  - **8D Octonions $\mathbb{O}$ `R = 25` (`10^5×` tighter Krawczyk radius `rho = 1e-11`, `kappa = 4.14e-6`)** $\implies$ rigorously implies **16D Sedenions $R_{\mathbb{R}}(\mathbb{S}) \le 100$** and **32D Pathions $R_{\mathbb{R}}(\mathbb{P}_{32}) \le 400$** via exact Cayley-Dickson inheritance!
- **Weight-6 qLDPC Pareto Frontier Shattered (64/64 Standalone SMT-LIB2 `UNSAT` Proofs):**
  - **`2BGA_C9xC7 [[126, 12, 10]]`** ($kd^2/n = 9.5238$ — shatters IBM *Nature* 2024 `[[90,8,10]]` `8.889` and `[[108,8,10]]` `7.407`!), BOTH $d_X = d_Z = 10$ exact Z3 `UNSAT`!
  - **`2BGA_C3xC3xC4 [[72, 8, 8]]`** ($kd^2/n = 7.1111$ — shatters IBM *Nature* 2024 `[[72,12,6]]` `6.000` by `+18.5%`!), exact $d_X = d_Z = 8$!
  - **Trivariate `C5xC3xC3 [[90, 8, 10]]` & Mixed-BB `C15xC3 [[90, 8, 10]]`** ($kd^2/n = 8.8889$), BOTH $d_X = d_Z = 10$ exact!
  - **6 First-Ever Formally Z3-Certified Non-Abelian $d=8$ Weight-6 Codes:** `GL(2,F3)` Asymmetric `(2,4)` `[[96,8,8]]`, `SL(2,F3)xC2`, `Dic_12`, `D_24`, `Q_8xC_6`, and `Heis27xC2 [[108,8,8]]`!
- **Fault-Tolerant Quantum T-Count vs. AlphaTensor-Quantum (Zero Neural Networks):**
  - Beam-32 Extended-TODD + Waring Flip-Graph beats prior pre-AlphaTensor SOTA across ALL 5 Galois-field multipliers `GF(2^4)..GF(2^8)`: **`GF(2^4) = 39` (matches AlphaTensor-Quantum `39`, exact $2^{12}$ mod-8 verified!)**, **`GF(2^6) = 79` (within 2 of AlphaTensor `77`, prev `118`)**, `GF(2^5) = 63` (prev `84`), `GF(2^7) = 117` (prev `167`), `GF(2^8) = 143` (prev `215`)!
- **New Exact-$\mathbb{Q}$ / Pure-$\mathbb{Z}$ Lie Algebra & AVX2 Records:**
  - `so(5)` `36 -> 30` ($\mathbb{Z}[1/2]$), `sl(4)` `74 -> 73` ($\mathbb{Q}$), `g_2` `154 -> 151` (pure $\mathbb{Z}$), and **17/17 zero-warning AVX2 silicon kernels** (`0.0e+00` error, up to `5.61×`–`6.33×` Block-32 speedup!).

---

## Quick Verification

```bash
# 1. Verify all 8 purified flip-cpd#6 structured FMM schemes (96,356 exact Fraction equations, 0 dependencies):
python fmm_exact_q/verify_flip_cpd_exact.py fmm_exact_q

# 2. Independently replay all 64 standalone SMT-LIB2 formal proofs in Z3 (parallel, requires z3-solver):
python verify_all_smt2.py

# 3. Compile & run the zero-float-trust __int128 Krawczyk verifier for 27D Albert J_3(O) R=142:
gcc -O3 -Wall -Wextra -o verify_albert_krawczyk algebras/krawczyk/omega_albert_krawczyk_exact.c -lm

# 4. Compile & run the verified AVX2 FMA Block-32 algebra benchmarks (0.0 error, 17/17 kernels):
gcc -O3 -mavx2 -mfma -Wall -Wextra -o bench_algebras_avx2 simd_zk/bench_algebras_avx2.c -lm && ./bench_algebras_avx2
```

## Contents

| Directory | Verified Artifacts |
| :--- | :--- |
| [`fmm_exact_q/`](fmm_exact_q/) | All 8 purified `flip-cpd#6` structured FMM records (`sw-555` pure $\mathbb{Z}$, primes `5` & `17` eradicated, `-33.7%` NNZ) + zero-dependency `verify_flip_cpd_exact.py` |
| [`algebras/`](algebras/) | **24 exact-$\mathbb{Q}$ / pure-$\mathbb{Z}$ tensor proofs (`416,674` exact `Fraction` coords)**: 64D Twistor `Cl(4,2) R=343`, 32D `Cl(3,2) R=98`, `CGA(4,1) R=147`, 27D Albert `R=261`, 16D Sedenions `R=108`, 32D Pathions `R=432`, `so(5) R=30`, `sl(4) R=73`, `g_2 R=151` + **`algebras/krawczyk/`**: 5 Zero-Float-Trust Krawczyk certificates (`Albert R=142`, `H_3(H) R=49`, `H_3(C) R=21`, `H_3(R) R=12`, `Octonion R=25` $\implies$ `Sedenion <= 100`) + standalone C `__int128` verifier |
| [`simd_zk/`](simd_zk/) | **57 Z3-proven universal zero-compare SIMD & ZK-STARK/PQC theorems** (`omega_proven_theorems.h`, `bench_algebras_avx2.c` 17/17 kernels, `bench_omega_avx2.c`, `bench_zk_throughput.c`, JSON certificates) |
| [`smt2/`](smt2/) | **64 standalone SMT-LIB2 (`.smt2`) formal proof files** (27 bit-vector/ZK theorems + 37 weight-6 Abelian, Trivariate & Non-Abelian qLDPC minimum-distance proofs up to `[[126,12,10]]`), all independently replayed `unsat` |
| [`lean4/`](lean4/) | **27 Lean 4.12+ (`bv_decide`) theorem specifications** (`AxiomOmegaBitvec.lean` + `lakefile.toml`) |
| [`quantum/`](quantum/) | Exact TODD & Beam-32 Waring Flip-Graph T-count circuits (`GF(2^4)=39`, `GF(2^5)=63`, `GF(2^6)=79`, `GF(2^7)=117`, `GF(2^8)=143`) + Z3-certified Abelian, Trivariate & Non-Abelian weight-6 qLDPC frontier (`[[126,12,10]]`, `[[90,8,10]]`, `[[72,8,8]]`, 6 Non-Abelian `d=8` codes) |
| [`papers/`](papers/) | 4 complete LaTeX preprints: **Paper 1** (*Hypercomplex, Clifford, Exceptional Albert & Verified AVX2*), **Paper 2** (*Zero-Compare 64-Bit SIMD & ZK-STARK Arithmetic*), **Paper 3** (*Z3-Certified Abelian, Trivariate & Non-Abelian Weight-6 qLDPC Frontier*), and **Paper 4** (*Symbolic Waring Flip-Graphs & Extended-TODD Quantum T-Count Optimization*) |
