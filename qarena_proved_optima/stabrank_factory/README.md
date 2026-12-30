# AXIOM-OMEGA `stabrank` Proved-Optimum Factory

Reusable, single-threaded, zero-floating-point verification & proof-generation engine for exact complex stabilizer-rank (`stabrank`) optimality proofs on QArena.

## Architecture

- **`StabRankCore.lean`** — Self-contained Init-only Lean `v4.36.0` core (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only: `[propext, Classical.choice, Quot.sound]`). Formalizes exact Gaussian integers $\mathbb{Z}[i]$, split primes $P_1 = 2147483497 \equiv 1 \pmod 8$ and $P_2 = 2147483489 \equiv 1 \pmod 8$, linear-span preservation under $\mathbb{Z}[i]$-linear maps, `sliceMap` postselection monotonicity, the Master Projection-Kill Lemma (`rank_projection_bound`), and the Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`).
- **`pv_engine.py`** — Exact $\mathbb{Z}[i]$ and split-prime $\mathbb{F}_p$ Pauli-projection and target-vector definitions (`cat`, `CS`, `sqrtT`, etc.).
- **`pv_prover.py`** — Exact recursive Pauli-vocabulary prover with automatic qubit-swap symmetry detection, Schreier stabilizer-subgroup transport (`build_projected_orbit_fn`), canonical RREF vocabulary enumeration, and exact $k$-term quotient-pair search (`search_k_fast`). Includes an identical pure-Python fallback if `pv_kernel.dll` is not compiled.
- **`pv_kernel.c`** — Ultra-fast single-threaded C99 v4 acceleration kernel (zero floating point, exact mod $P < 2^{31}$):
  1. **Barrett modular multiplication** (`__uint128_t` multiply-shift — zero 64-bit hardware divisions in inner loops).
  2. **Montgomery Batch Inversion** — replaces up to $N$ extended-GCD `mod_inv` calls with a single `mod_inv` + $3N$ Barrett muls in both quotient-pair hashing and codimension-1 ray bucketing.
  3. **Codimension-0 & Codimension-1 Quotient-Ray Collapse** (`exact_codim0_or_1_c`) — solves any $\dim(T) \ge r - 1$ span query in strictly $O(|V| \cdot D)$ linear time (used both on $n=3$ and directly over all $36{,}720$ 4-qubit stabilizer states $V_4$ in ~1.5 ms, yielding a **615× speedup** on `sqrtT-5 >= 6`: `102.4s` $\to$ `0.166s`!).
  4. **Pre-indexed $O(1)$ $V_3$ rank-1 hash table** (~15 ns exact rank-1 checks on $n=3$).
  5. **Static reusable epoch-stamped open-addressing hash + batch workspace** ($O(1)$ table reset, zero `malloc`/`free` inside search loops).
  6. **L1-cache bitset canonical RREF stabilizer-group enumerator** (`enumerate_vocab_c`, hardware `popcnt`).
  7. **Native C99 incremental-RREF + bitset clique + 2-way/3-way Pauli-sharing search** (`search_k_c`).
  8. **Native C99 $n=4 \to n=3$ batch Pauli-projection & exact classifier** (`batch_proj_exact_n4_c`).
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
