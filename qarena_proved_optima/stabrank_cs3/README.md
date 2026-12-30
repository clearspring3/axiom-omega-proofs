# QArena Proved Optimum: `stabrank / CS-3` ($r^* = 6$)

Machine-checked Lean `v4.36.0` + exact zero-floating-point replay proof establishing exact complex stabilizer rank optimality:
$$\chi\!\left(|CS\rangle^{\otimes 3}\right) = 6$$
matching accepted QArena baseline submission `stabrank#142` (`cs3_witness_2324.json`).

## Contents

- **`CS3.lean`** — Self-contained Init-only Lean `v4.36.0` formalization (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only):
  - Formalizes exact Gaussian integers $\mathbb{Z}[i]$ and split primes $P_1 = 2147483497 \equiv 1 \pmod 8$ ($I_1^2 \equiv -1$) and $P_2 = 2147483489 \equiv 1 \pmod 8$ ($I_2^2 \equiv -1$).
  - Proves the Master Projection-Kill Lemma (`rank_projection_bound`) and Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`).
  - Defines the exact `verifiers/stabrank.py` target vector `csTarget 3` ($n = 6$, 64 amplitudes: $i^{x_0 x_1 + x_2 x_3 + x_4 x_5}$).
  - Verifies inside the Lean kernel (`cs3_witness6_spans`) that the 6-term witness from `stabrank#142` spans `csTarget 3` over exact $\mathbb{Z}[i]$ (cleared denominator $d = 2$) on every computational basis state.
- **`check_cs3.py`** — Single-threaded, zero-floating-point exact replay (uses shared `../stabrank_factory/` engine):
  1. Verifies the 6-term witness `cs3_witness_2324.json` over exact $\mathbb{Z}[i]$ and over both split primes $P_1, P_2$.
  2. Verifies directly on all 64 amplitudes over both $\mathbb{F}_{P_1}$ and $\mathbb{F}_{P_2}$ (where $\sqrt{2}$ and $i$ exist) that all 6 symmetry generators of $|CS\rangle^{\otimes 3}$ — the 24-element local Clifford stabilizer of $|CS\rangle$, $S_3$ copy permutations, and global anti-unitary $CZ^{\otimes 3} \circ \mathrm{conj}$ (total group order $24^3 \cdot 6 \cdot 2 = 165{,}888$) — fix $|CS\rangle^{\otimes 3}$ up to scalar, collapsing the 8,190 non-identity signed 6-qubit Paulis into **12 orbits**.
  3. Recursively certifies exact 5-qubit projected lower bounds $\chi((I - g)|CS\rangle^{\otimes 3})$ on all 12 orbit representatives, yielding cheap sets $|C_4| = 594$, $|C_3| = 54$, $|C_2| = 0$.
  4. Enumerates all **64** 6-qubit stabilizer states whose 63-element signed Pauli group lies inside $C_4$ (`|V| = 64`), verifies no $\le 2$-term subset spans $|CS\rangle^{\otimes 3}$, and proves that **every pair** of distinct vocabulary states shares a forbidden Pauli in $C_4 \setminus C_3$ (`0` compatible pairs, hence `0` rank-5 decompositions exist), checked over both $P_1$ and $P_2$.
- **`cs3_witness_2324.json`** — Accepted 6-term witness from QArena `stabrank#142` (originally contributed via `unitaryfoundation/stabrank`, CC BY 4.0).

## Verification Commands

1. **Lean `v4.36.0`** (zero Mathlib, zero `sorry`, zero `native_decide`; ~11s):
   ```bash
   lean CS3.lean
   ```
   Expected `#print axioms` output:
   - `I1_sq_neg1`, `I2_sq_neg1`: no axioms
   - `cs3_witness6_spans`, `rank_projection_bound`: `[propext, Quot.sound]`
   - `vocabulary_exclusion`: `[propext, Classical.choice, Quot.sound]`

2. **Exact zero-floating-point finite exclusion replay** (single-threaded; ~40s with `pv_kernel.c` compiled, or identical pure-Python fallback):
   ```bash
   # Optional: compile C99 kernel in ../stabrank_factory/
   # gcc -O3 -march=native -Wall -Wextra -shared -fPIC -o ../stabrank_factory/pv_kernel.so ../stabrank_factory/pv_kernel.c
   python check_cs3.py
   ```

## Prior Work Attribution

- **6-term upper bound (`stabrank#142`) & prior Python lower-bound certificate:** The 6-term construction and prior Pauli-vocabulary Python lower-bound certificate for `CS-3` were developed in the Unitary Foundation `stabrank` challenge (`unitaryfoundation/stabrank`).
- **This package** provides a standalone Init-only Lean `v4.36.0` formalization of the projection-kill / vocabulary-exclusion framework and exact $\mathbb{Z}[i]$ 6-term witness verification, paired with an independent double-prime ($P_1, P_2$) exact replay powered by our single-threaded C99/Python `stabrank_factory` kernel.

## Credit & License

- **Author:** ClearSpring Research Lab (`@clearspring3`)
- **License:** Apache-2.0 / CC BY 4.0 (`cs3_witness_2324.json` retains its original CC BY 4.0 attribution).
