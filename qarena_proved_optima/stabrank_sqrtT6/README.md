# QArena Proved Optimum: `stabrank / sqrtT-6` ($r^* = 8$) — Brand-New Exact Lower Bound

Machine-checked Lean `v4.36.0` + exact zero-floating-point replay proof establishing exact complex stabilizer rank optimality:
$$\chi\!\left(|\sqrt{T}\rangle^{\otimes 6}\right) = 8$$
matching accepted QArena baseline submission `stabrank#148` (`sqrtT6_witness_2330.json`, Fedor Kuyanov).

> **Novelty:** Prior to this proof, `sqrtT-6` had `lower = 7` and `proved_optimum = False` on QArena (and no exact rank-7 exclusion certificate existed in `unitaryfoundation/stabrank`). This package establishes the exact lower bound $\chi(|\sqrt{T}\rangle^{\otimes 6}) \ge 8$, closing `stabrank / sqrtT-6` at $r^* = 8$.

## Contents

- **`SqrtT6.lean`** — Self-contained Init-only Lean `v4.36.0` formalization (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only):
  - Formalizes exact Gaussian integers $\mathbb{Z}[i]$ and split primes $P_1 = 2147483497 \equiv 1 \pmod 8$ ($I_1^2 \equiv -1$) and $P_2 = 2147483489 \equiv 1 \pmod 8$ ($I_2^2 \equiv -1$).
  - Proves the Master Projection-Kill Lemma (`rank_projection_bound`) and Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`) for arbitrary multi-component $\mathbb{Q}(i)$ target spans.
  - Defines the exact `verifiers/stabrank.py` 4-component $\mathbb{Q}(i)$ target `sqrtT6Target` ($n = 6$, basis $\{1, \eta, \eta^2, \eta^3\}$ with $\eta = e^{i\pi/8}$).
  - Verifies inside the Lean kernel (`sqrtT6_S6_eigen`) the Galois Clifford symmetry $S^{\otimes 6}$ ($\eta \mapsto i\eta$, acting as scalar $i^c$ on component $c$).
  - Verifies inside the Lean kernel (`sqrtT6_witness8_spans`) that Fedor Kuyanov's 8-term witness (`stabrank#148`) spans all 4 $\mathbb{Q}(i)$ components of `sqrtT-6` over exact $\mathbb{Z}[i]$ on every computational basis state.
- **`check_sqrtT6.py`** — Single-threaded, zero-floating-point exact replay (uses shared `../stabrank_factory/` C99 v4 / Python engine):
  1. Verifies the 8-term witness `sqrtT6_witness_2330.json` across all 4 $\mathbb{Q}(i)$ components over exact $\mathbb{Z}[i]$.
  2. Verifies all 5 symmetry generators of $T(\text{sqrtT-6})$ over both $\mathbb{F}_{P_1}$ and $\mathbb{F}_{P_2}$: $S_6$ qubit permutations, Galois Clifford $S^{\otimes 6}$, anti-unitary $X^{\otimes 6} \circ \mathrm{conj}$, and entangling Clifford $U_{Z^6} = (I + i Z^{\otimes 6})/\sqrt{2}$, collapsing all 8,190 non-identity signed 6-qubit Paulis into **54 orbits**.
  3. Recursively certifies exact 5-qubit projected lower bounds $\chi((I - g) T(\text{sqrtT-6})) \ge 7$ across all **37 non-cheap orbits** (7,860 signed Paulis), retaining the remaining 17 orbits (330 signed Paulis) in $C_6$.
  4. Proves that **zero** 6-qubit stabilizer states have their entire 63-element signed Pauli group inside $C_6$ (`|V(C_6)| = 0`, verified independently in both C99 and pure Python in `< 0.01s`). By the Lean-checked Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`), **no** rank-7 stabilizer decomposition exists!
- **`sqrtT6_witness_2330.json`** — Accepted 8-term witness from QArena `stabrank#148` (Fedor Kuyanov, CC BY 4.0).

## Verification Commands

1. **Lean `v4.36.0`** (zero Mathlib, zero `sorry`, zero `native_decide`; ~22s):
   ```bash
   lean SqrtT6.lean
   ```
   Expected `#print axioms` output:
   - `I1_sq_neg1`, `I2_sq_neg1`: no axioms
   - `sqrtT6_S6_eigen`: `[propext]`
   - `sqrtT6_witness8_spans`, `rank_projection_bound`: `[propext, Quot.sound]`
   - `vocabulary_exclusion`: `[propext, Classical.choice, Quot.sound]`

2. **Exact zero-floating-point finite exclusion replay** (single-threaded):
   ```bash
   # Optional: compile C99 v4 kernel in ../stabrank_factory/
   # gcc -O3 -march=native -Wall -Wextra -shared -fPIC -o ../stabrank_factory/pv_kernel.so ../stabrank_factory/pv_kernel.c
   python check_sqrtT6.py
   ```

## Prior Work Attribution

- **8-term upper bound (`stabrank#148`):** Fedor Kuyanov (2026-11-15, `unitaryfoundation/stabrank` / QArena `stabrank#148`).
- **Exact lower bound $\chi(|\sqrt{T}\rangle^{\otimes 6}) \ge 8$ (rank-7 exclusion) & Lean `v4.36.0` formalization:** New result by ClearSpring Research Lab (`@clearspring3`), building on the Pauli-vocabulary projection framework with Galois ($S^{\otimes 6}$) + entangling ($U_{Z^6}$) symmetry reduction and Codimension-0/1 Quotient-Ray Collapse.

## Credit & License

- **Author:** ClearSpring Research Lab (`@clearspring3`)
- **License:** Apache-2.0 / CC BY 4.0 (`sqrtT6_witness_2330.json` retains its original CC BY 4.0 attribution).
