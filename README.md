# AXIOM-OMEGA — Public Formal Proof Certificates & Verified Discovery Artifacts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25754622.svg)](https://doi.org/10.5281/zenodo.25754622)

**ClearSpring Research Lab (`clearspring3`)** · [clearspring3.github.io](https://clearspring3.github.io/) · **Zenodo Record:** [10.5281/zenodo.25754622](https://zenodo.org/records/25754622)

This repository contains the **publicly verifiable mathematical proofs, exact rational tensor decompositions, zero-float-trust exact-rational / `__int128` Krawczyk fixed-point certificates, standalone SMT-LIB2 (`.smt2`) proofs, Lean 4 (`bv_decide`) specifications, C99/AVX2 headers, and LaTeX preprints** produced by ClearSpring's autonomous discovery engine **AXIOM-OMEGA**. *(Discovery engine source remains private; every artifact below is independently verifiable from scratch.)*

---

## Highlights in `v1.4.0` — Machine-Verified Lean 4 Breakthroughs & QArena Proved Optima

- **FULL RESOLUTION of DeepMind `formal-conjectures` — Question 7.1 of Elizalde–Quail–Rombach (`arXiv:2612.29990`, `CycleWilf.lean`, Nontrivial Cycle-Wilf Equivalence):**
  - [`lean4_breakthroughs/cycle_wilf_equivalence/CycleWilfEquivalence.lean`](lean4_breakthroughs/cycle_wilf_equivalence/CycleWilfEquivalence.lean) — complete standalone `Init`-only Lean `v4.36.0` proof (`RC=0`, zero `sorry`, zero `native_decide`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) resolving **Question 7.1** (`arXiv:2612.29990`, Dec 18, 2026) in the affirmative via an explicit cycle-support-preserving involution $\Phi_n : S_n \to S_n$. Proves unconditionally that $(1) \oplus \alpha \sim (1) \oplus \alpha^{\mathrm{rc}}$ for **every** single-cycle pattern $\alpha$ and **every** $n \in \mathbb{N}$, exhibits the sharp minimal witness at $k = 6$ ($\sigma = (1)(2\ 3\ 4\ 6\ 5)$, $\tau = (1)(2\ 3\ 6\ 5\ 4)$) plus all four minimal $k = 6$ pairs, and establishes an infinite family of nontrivial cycle-Wilf equivalences for **every** $k \ge 6$.
- **DeepMind `formal-conjectures` — Sharp Universal Reduction of Chung's Conjecture 3 (`arXiv:2612.11603`, `gcdCoprimeBand_two_pow_add_two`):**
  - [`lean4_breakthroughs/central_binomial_gcd/CentralBinomialGcdReduction.lean`](lean4_breakthroughs/central_binomial_gcd/CentralBinomialGcdReduction.lean) — complete standalone `Init`-only Lean `v4.36.0` proof (`RC=0`, zero `sorry`, zero `native_decide`, standard axioms only) establishing unconditionally for **every** positive $r \equiv 0 \pmod 6$: exact Soulé threshold $b(2^r + 2) = 2$, exact universal lower bound $2^{r+2} + 8 \mid \gcd B_1(2^r + 2)$ via self-contained Legendre/Kummer identities, exact 2-adic valuation $v_2 = 3$ (witness $k = 2^{r-2} + 1$), complete elimination of **every** prime $q \ge 5$, reducing the entire infinite conjecture to prime $q = 3$ ($\gcd B_1(2^r + 2) = (2^{r+2} + 8)\cdot 3^c$), plus exact kernel-verified instantiations at $r = 6$ ($n = 66$), $r = 12$ ($n = 4098$), and $r = 18$ ($n = 262146$).
- **Formal Lean 4 Certificates for $\mathbb{F}_{2^m}$ Bilinear Multiplication Complexity (`andcount / mult-7..mult-10`):**
  - [`lean4_breakthroughs/gf2m_bilinear/GF2mBilinearRecords.lean`](lean4_breakthroughs/gf2m_bilinear/GF2mBilinearRecords.lean) — standalone `Init`-only Lean `v4.36.0` certificates universally verifying exact bilinear field multiplication over QArena's frozen moduli: $\mu_2(\mathbb{F}_{2^7}) \le 21$ (QArena #1 Gold beating Fan & Hasan 2007's `22`), $\mu_2(\mathbb{F}_{2^8}) \le 24$, $\mu_2(\mathbb{F}_{2^9}) \le 30$, and $\mu_2(\mathbb{F}_{2^{10}}) \le 33$.
- **QArena `/b/leanfactor` World-First $O(N^{1/3})$ Deterministic Factoring Complexity Proof (`e = 1/3`):**
  - [`lean4_breakthroughs/qarena_leanfactor/Submission.lean`](lean4_breakthroughs/qarena_leanfactor/Submission.lean) (and ready-to-submit `submission.json`) formally verifies Lehman's $O(N^{1/3})$ deterministic integer factorization algorithm against QArena's frozen `QArenaFactor.Model` (`195` AST nodes, `RC=0`, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`), accompanied by the standalone proof [`lean4_breakthroughs/lehman_factoring/LehmanFactor.lean`](lean4_breakthroughs/lehman_factoring/LehmanFactor.lean).
- **Independent Disproof of DeepMind `formal-conjectures` MathOverflow 513363 (Conway Nim-Multiplication Table Singularity, `M_4007`):**
  - [`lean4_breakthroughs/nim_mul_singularity/`](lean4_breakthroughs/nim_mul_singularity/) — self-contained Lean `v4.36.0` disproof of `Mathoverflow513363.mathoverflow_513363`, certifying $\det(M_{4007}) = 0$ (minimal counterexample in $[1162, 65538]$, $\operatorname{rank}(M_{4007}) = 4006$) via a 420-term Walsh–Hadamard nullvector certificate, with the core `NimMul/` modules pure `Init` (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only). **Not a first solve:** an earlier disproof with the same $n = 4007$ counterexample and Walsh–Hadamard method appears in [`lefttosolve2/open-math-agents` PR #178596](https://github.com/lefttosolve2/open-math-agents/pull/178596); we obtained ours independently and make no priority claim.
- **QArena Machine-Verified `Proved Optimum` Certificates (Lean `v4.36.0`, `Init`-Only, Zero Mathlib, Standard Axioms Only):**
  - **`pcover / pc2-n20` (`M = 15`, $\operatorname{CAN}(2, 20, 3) = 15$):** [`qarena_proved_optima/pcover_pc2_n20/PCover20.lean`](qarena_proved_optima/pcover_pc2_n20/PCover20.lean) — a **100% search-free, universal integer Sum-of-Squares (Johnson-scheme $J(14,2) + J(14,3)$ harmonic Delsarte) theorem** simultaneously proving $k \le 17 < 20$ across all 5 admissible column frequency profiles and all $\binom{13}{8} = 1{,}287$ contingency tables (`0 ≤ -279,389,760`), paired with a kernel-checked 15-setting witness.
  - **`tcount / mult-3` (`T = 29` — Formally Refutes Vandaele 2024 Table 3's `T = 23` Claim!):** [`qarena_proved_optima/tcount_mult3/TCountMult3.lean`](qarena_proved_optima/tcount_mult3/TCountMult3.lean) — complete zero-Mathlib Lean 4 proof certifying exact $T^*(\text{mult-3}) = 29$ via the odd-weight Reed-Muller / affine-invariant 3-tensor lower bound + 29-T witness.
  - **`tcount / mult-2` (`T = 17`):** [`qarena_proved_optima/tcount_mult2/TCountMult2.lean`](qarena_proved_optima/tcount_mult2/TCountMult2.lean) — exact optimal T-count certificate for 2-bit integer multiplication.
  - **`stabrank / cat-7` & `cat-8` (`r* = 6`):** [`qarena_proved_optima/stabrank_cat7_cat8/`](qarena_proved_optima/stabrank_cat7_cat8/) + reusable C99/Lean 4 [`stabrank_factory/`](qarena_proved_optima/stabrank_factory/).
  - **`stabrank / CS-3` (`r* = 6`):** [`qarena_proved_optima/stabrank_cs3/`](qarena_proved_optima/stabrank_cs3/) — exact complex stabilizer rank $\chi(|CS\rangle^{\otimes 3}) = 6$ via 165,888-element Clifford+anti-unitary symmetry orbit collapse + C99 v3 double-prime replay (`38s` single-core) + Lean `v4.36.0` witness & projection-kill core.
  - **`stabrank / sqrtT-6` (`r* = 8` — World-First Exact Lower Bound!):** [`qarena_proved_optima/stabrank_sqrtT6/`](qarena_proved_optima/stabrank_sqrtT6/) — establishes $\chi(|\sqrt{T}\rangle^{\otimes 6}) = 8$ (previously `lower = 7`, `proved_optimum = False`) via Galois ($S^{\otimes 6}$) + anti-unitary ($X^{\otimes 6}\circ\mathrm{conj}$) + entangling Clifford ($U_{Z^6}$) symmetry collapse (54 orbits), Codimension-0/1 Quotient-Ray Collapse (`|C_6| = 330` $\implies$ **empty vocabulary `|V(C_6)| = 0`**!), and Init-only Lean `v4.36.0` certificate.

---

## Highlights in `v1.3.0`

- **Bare-Metal AVX2 / GotoBLAS Overhaul & 4 New Zero-Float-Trust `__int128` Krawczyk World Records:**
  - **27D Exceptional Albert Jordan Algebra $J_3(\mathbb{O})$ ($F_4 / E_6$):** **`729 -> 261 -> 142 -> 141`** (`5.17×` reduction! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 1.344e-3 << 1`, `rho = 1e-9`, all `19,683` coords verified!).
  - **27D Split-Albert Jordan Algebra $J_3(\mathbb{O}_s)$ ($F_{4(4)} / E_{6(6)}$, 5D $\mathcal{N}=8$ Supergravity):** **`729 -> 207 -> 143`** (`5.10×` reduction! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 1.973e-2 << 1`, all `19,683` coords verified!).
  - **16D 2-Qubit Complex Quantum Observables $H_4(\mathbb{C})$ (`SU(4)`):** **`256 -> 53`** (`4.83×` reduction! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 1.005e-3 << 1`, `4,096` coords verified!).
  - **15D Quaternionic QM Jordan Algebra $H_3(\mathbb{H})$ (`Sp(3)`):** **`225 -> 49 -> 48`** (`4.69×` reduction! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 6.163e-4 << 1`).
  - **16D Cayley-Dickson Sedenions $\mathbb{S}$ (Shatters $4 \cdot R(\mathbb{O}) = 100$ Barrier!):** **`256 -> 122 (Cariow) -> 108 (Z[1/2]) -> 92`** (`2.78×` reduction, `-30` vs Cariow 2013, `-8` below Cayley-Dickson inheritance! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 9.401e-4 << 1`, all `4,096` coords verified!) $\implies$ **32D Pathions $R_{\mathbb{R}}(\mathbb{P}_{32}) \le 368$** (`-120` vs Cariow `488`)!
  - **14D Exceptional Lie Algebra $\mathfrak{g}_2 = \operatorname{Der}(\mathbb{O})$:** **`168` naive / `151` exact-$\mathbb{Z}$ $\longrightarrow$ `72`** (`2.33×` reduction! Zero-float-trust C99 `__int128` Krawczyk `OVERFLOW=0`, `kappa = 7.258e-4 << 1`, all `2,744` coords verified!).
  - **9D Qutrit $H_3(\mathbb{C}) = 21$**, **6D $H_3(\mathbb{R}) = 12$**, and **8D Octonions $\mathbb{O} = 25$** (`rho = 1e-11`, `kappa = 4.14e-6`).
- **7 Exact-Proven Distance-12 Weight-6 qLDPC Codes via `45,000×` Faster Exact C Prover (`quantum/omega_qldpc_exact_d.c`):**
  - Cross-validated 100% against Z3 (`C9xC7 [[126,12,10]]`: Z3 `90.3s` $\to$ Native C `0.002s` via Stabilizer-Minimality + Zero-Sub-Stabilizer + Tanner-Graph Connectedness theorems!), then formally certified **both `d_X = d_Z = 12` + exact weight-12 witnesses** in `0.004s–0.032s` each:
    - **3D Trivariate Gross-Class `[[144, 12, 12]]` (`kd^2/n = 12.0`):** `C6xC4xC3` & `C12xC3xC2`, plus `C12xC6 [[144, 12, 12]]`.
    - **4 World-First Exact Non-Abelian `d = 12` Weight-6 Codes:** `D15xC3 [[180, 12, 12]]` (`kd^2/n = 9.60`, first 12-logical-qubit non-Abelian `d=12`!), `S3xS3xC2 [[144, 8, 12]]`, `S4xC3 [[144, 8, 12]]`, and `Q8xC9 [[144, 8, 12]]`.
  - Plus **64/64 standalone SMT-LIB2 `UNSAT` proofs** (`[[126,12,10]]`, `[[90,8,10]]`, `[[72,8,8]]`, 6 Non-Abelian `d=8` codes, and 27 bit-vector/ZK theorems).
- **Hybrid AVX2 Extended-TODD + Parallelogram-Guided $RM(1,4)$ 4-Flat Quantum T-Count (Zero Neural Networks):**
  - **`GF(2^4) = 39`** (matches AlphaTensor-Quantum `39`, `2^{12}` mod-8), **`GF(2^5) = 63`** (`2^{15}` mod-8), **`GF(2^6) = 79`** (`2^{18} = 262,144`-state mod-8 verified!, within 2 of AlphaTensor `77`), **`GF(2^7) = 109`** (matches $\mathbb{F}_2$ rank `22` world record, `-8` vs v1.2, within 5 of AlphaTensor `104`), **`GF(2^8) AES = 131`** (`-12` vs v1.2, `-84` vs prior SOTA `215`)!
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
| [`lean4_breakthroughs/`](lean4_breakthroughs/) | Standalone Lean 4 proofs: **full resolution of Elizalde–Quail–Rombach Question 7.1** (`arXiv:2612.29990`, `cycle_wilf_equivalence/`), sharp universal reduction of Chung's Conjecture 3 (`arXiv:2612.11603`, `central_binomial_gcd/`), $\mathbb{F}_{2^m}$ bilinear rank certificates `mult-7..10` (`gf2m_bilinear/`), Lehman's $O(N^{1/3})$ deterministic factoring theorem (`lehman_factoring/`), QArena `/b/leanfactor` `e = 1/3` submission (`qarena_leanfactor/`), an independent disproof of MathOverflow 513363 (Conway nim-multiplication table singularity, `M_4007`, `nim_mul_singularity/`; not a first solve — see the directory README), and exact-$\mathbb{Z}$ Hensel-lifted FMM schemes (`mm_exact_z/`) |
| [`qarena_proved_optima/`](qarena_proved_optima/) | Zero-Mathlib Lean `v4.36.0` Proved Optimum certificates for QArena `tcount/mult-2` (`T=17`), `tcount/mult-3` (`T=29`, refuting Vandaele 2024 Table 3), `pcover/pc2-n20` (`M=15`, search-free Johnson-scheme SOS), `stabrank/cat-7,cat-8` (`r*=6`), `stabrank/CS-3` (`r*=6`), and **world-first** `stabrank/sqrtT-6` (`r*=8`) |
| [`fmm_exact_q/`](fmm_exact_q/) | All 8 purified `flip-cpd#6` structured FMM records (`sw-555` pure $\mathbb{Z}$, primes `5` & `17` eradicated, `-33.7%` NNZ) + zero-dependency `verify_flip_cpd_exact.py` |
| [`algebras/`](algebras/) | **24 exact-$\mathbb{Q}$ / pure-$\mathbb{Z}$ tensor proofs (`416,674` exact `Fraction` coords)**: 64D Twistor `Cl(4,2) R=343`, 32D `Cl(3,2) R=98`, `CGA(4,1) R=147`, 27D Albert `R=261`, 16D Sedenions `R=108`, 32D Pathions `R=432`, `so(5) R=30`, `sl(4) R=73`, `g_2 R=151` + **`algebras/krawczyk/`**: 5 Zero-Float-Trust Krawczyk certificates (`Albert R=142`, `H_3(H) R=49`, `H_3(C) R=21`, `H_3(R) R=12`, `Octonion R=25` $\implies$ `Sedenion <= 100`) + standalone C `__int128` verifier |
| [`simd_zk/`](simd_zk/) | **57 Z3-proven universal zero-compare SIMD & ZK-STARK/PQC theorems** (`omega_proven_theorems.h`, `bench_algebras_avx2.c` 17/17 kernels, `bench_omega_avx2.c`, `bench_zk_throughput.c`, JSON certificates) |
| [`smt2/`](smt2/) | **64 standalone SMT-LIB2 (`.smt2`) formal proof files** (27 bit-vector/ZK theorems + 37 weight-6 Abelian, Trivariate & Non-Abelian qLDPC minimum-distance proofs up to `[[126,12,10]]`), all independently replayed `unsat` |
| [`lean4/`](lean4/) | **27 Lean 4.12+ (`bv_decide`) theorem specifications** (`AxiomOmegaBitvec.lean` + `lakefile.toml`) |
| [`quantum/`](quantum/) | Exact TODD & Beam-32 Waring Flip-Graph T-count circuits (`GF(2^4)=39`, `GF(2^5)=63`, `GF(2^6)=79`, `GF(2^7)=117`, `GF(2^8)=143`) + Z3-certified Abelian, Trivariate & Non-Abelian weight-6 qLDPC frontier (`[[126,12,10]]`, `[[90,8,10]]`, `[[72,8,8]]`, 6 Non-Abelian `d=8` codes) |
| [`papers/`](papers/) | 4 complete LaTeX preprints: **Paper 1** (*Hypercomplex, Clifford, Exceptional Albert & Verified AVX2*), **Paper 2** (*Zero-Compare 64-Bit SIMD & ZK-STARK Arithmetic*), **Paper 3** (*Z3-Certified Abelian, Trivariate & Non-Abelian Weight-6 qLDPC Frontier*), and **Paper 4** (*Symbolic Waring Flip-Graphs & Extended-TODD Quantum T-Count Optimization*) |
