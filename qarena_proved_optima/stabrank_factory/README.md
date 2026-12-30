# AXIOM-OMEGA `stabrank` Proved-Optimum Factory

Reusable, single-threaded, zero-floating-point verification & proof-generation engine for exact complex stabilizer-rank (`stabrank`) optimality proofs on QArena.

## Architecture

- **`StabRankCore.lean`** — Self-contained Init-only Lean `v4.36.0` core (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only: `[propext, Classical.choice, Quot.sound]`). Formalizes exact Gaussian integers $\mathbb{Z}[i]$, split primes $P_1 = 2147483497 \equiv 1 \pmod 8$ and $P_2 = 2147483489 \equiv 1 \pmod 8$, linear-span preservation under $\mathbb{Z}[i]$-linear maps, `sliceMap` postselection monotonicity, the Master Projection-Kill Lemma (`rank_projection_bound`), and the Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`).
- **`pv_engine.py`** — Exact $\mathbb{Z}[i]$ and split-prime $\mathbb{F}_p$ Pauli-projection and target-vector definitions (`cat`, `CS`, `sqrtT`, etc.).
- **`pv_prover.py`** — Exact recursive Pauli-vocabulary prover with automatic qubit-swap symmetry detection, Schreier stabilizer-subgroup transport (`build_projected_orbit_fn`), canonical RREF vocabulary enumeration, and exact $k$-term quotient-pair search (`search_k_fast`). Includes an identical pure-Python fallback if `pv_kernel.dll` is not compiled.
- **`pv_kernel.c`** — Ultra-fast single-threaded C99 + AVX2/SSE4.2 v6 acceleration kernel (zero floating point, exact mod $P < 2^{31}$, portable C99 fallback when compiled without `-mavx2`):
  1. **AVX2 8-wide & 16-wide 32-bit Montgomery Arithmetic (`_mm256_mul_epu32`, `R = 2^32`)** — packs every 3-qubit vector into 1 `__m256i` register and every 4-qubit vector into 2 `__m256i` registers, with branchless `_mm256_min_epu32` modular reduction and hardware SSE4.2 `crc32q` (`_mm_crc32_u64`) 4-cycle hashing.
  2. **Barrett modular multiplication** (`__uint128_t` multiply-shift — zero 64-bit hardware divisions in scalar paths).
  3. **Montgomery Batch Inversion** — replaces up to $N$ extended-GCD `mod_inv` calls with a single `mod_inv` + $3N$ Montgomery/Barrett muls in both quotient-pair hashing and codimension-1 ray bucketing.
  4. **Codimension-0 & Codimension-1 Quotient-Ray Collapse** (`exact_codim0_or_1_c`, `exact_codim01_dim8`) — solves any $\dim(T) \ge r - 1$ span query in strictly $O(|V| \cdot D)$ linear time (used on $n=3$ in L1 cache and directly over all $36{,}720$ 4-qubit stabilizer states $V_4$ in AVX2 Montgomery, yielding a **1,620× speedup** on `sqrtT-5 >= 6`: `102.4s` $\to$ `0.063s`!).
  5. **Native C99 $n=5 \to n=4 \to n=3$ complete prover** (`batch_proj_n5_c`, `prove_n4_native`, `exact_n3_d2_le4`) — eliminates 100% of Python/NumPy overhead inside $n \le 5$ (`cat-7/8`: `94.05s` $\to$ `16.65s`; `CS-3`: `144.14s` $\to$ `16.23s` single-core!).
  6. **Pre-indexed $O(1)$ $V_3$ rank-1 hash table** + **L1-cache bitset canonical RREF vocabulary enumerator** (`enumerate_vocab_c`, hardware `popcnt`) + **incremental-RREF bitset clique search** (`search_k_c`).
- **`emit_bundle.py`** — Exact rational (`fractions.Fraction`) $\mathbb{Z}[i]$ witness coefficient solver and Lean `v4.36.0` + email generator.

## Optional C99 Kernel Compilation (Recommended for ~25x–100x Faster Replay)

Windows (MinGW-w64 GCC):
```powershell
gcc -O3 -march=native -Wall -Wextra -shared -static-libgcc -o pv_kernel.dll pv_kernel.c
```

Linux / macOS:
```bash
gcc -O3 -march=native -Wall -Wextra -shared -fPIC -o pv_kernel.so pv_kernel.c
```
*(Without compiling `pv_kernel.c`, `pv_prover.py` runs an identical pure-Python implementation.)*
