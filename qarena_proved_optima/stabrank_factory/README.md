# AXIOM-OMEGA `stabrank` Proved-Optimum Factory

Reusable, single-threaded, zero-floating-point verification & proof-generation engine for exact complex stabilizer-rank (`stabrank`) optimality proofs on QArena.

## Architecture

- **`StabRankCore.lean`** — Self-contained Init-only Lean `v4.36.0` core (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only: `[propext, Classical.choice, Quot.sound]`). Formalizes exact Gaussian integers $\mathbb{Z}[i]$, split primes $P_1 = 2147483497 \equiv 1 \pmod 8$ and $P_2 = 2147483489 \equiv 1 \pmod 8$, linear-span preservation under $\mathbb{Z}[i]$-linear maps, `sliceMap` postselection monotonicity, the Master Projection-Kill Lemma (`rank_projection_bound`), and the Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`).
- **`pv_engine.py`** — Exact $\mathbb{Z}[i]$ and split-prime $\mathbb{F}_p$ Pauli-projection and target-vector definitions (`cat`, `CS`, `sqrtT`, etc.).
- **`pv_prover.py`** — Exact recursive Pauli-vocabulary prover with automatic qubit-swap symmetry detection, Schreier stabilizer-subgroup transport (`build_projected_orbit_fn`), canonical RREF vocabulary enumeration, and exact $k$-term quotient-pair search (`search_k_fast`). Includes an identical pure-Python fallback if `pv_kernel.dll` is not compiled.
- **`pv_kernel.c`** — Ultra-fast single-threaded C99 acceleration kernel (zero floating point, exact mod $P < 2^{31}$):
  1. Barrett modular multiplication (`__uint128_t` multiply-shift — zero hardware divisions in inner loops).
  2. Static reusable epoch-stamped open-addressing hash workspace ($O(1)$ table reset, zero `malloc`/`free` inside search loops).
  3. L1-cache bitset canonical RREF stabilizer-group enumerator (`enumerate_vocab_c`, hardware `popcnt`).
  4. Native C99 incremental-RREF + bitset clique + 2-way/3-way Pauli-sharing + quotient-pair search (`search_k_c`).
  5. Native C99 $n=4 \to n=3$ batch Pauli-projection & exact rank-$\le 3$ classifier (`batch_proj_exact_n4_c`).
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
