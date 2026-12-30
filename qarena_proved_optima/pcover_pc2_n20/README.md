# QArena `pcover / pc2-n20` — Machine-Verified Proved Optimum (`M = 15`)

* **Board / Instance:** [`pcover / pc2-n20`](https://qarena.ai/b/pcover/pc2-n20) (20 qubits, strength 2, Pauli bases `{X, Y, Z}`)
* **Optimal Score:** **15 measurement settings** (`CAN(2, 20, 3) = 15`)
* **Proof File:** [`PCover20.lean`](./PCover20.lean)
* **Verifier:** Standalone Lean `v4.36.0` (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`)
* **Axioms:** strictly `[propext, Classical.choice, Quot.sound]`

## Summary

We formally certify `CAN(2, 20, 3) = 15` in Lean 4's kernel using a **completely search-free,
universal integer Sum-of-Squares (Johnson-scheme Delsarte) proof** that simultaneously bounds
`k ≤ 17 < 20` for every strength-2 covering array `CA(14; 2, k, 3)` across all 5 admissible
column frequency profiles `(3,3,8), (3,4,7), (3,5,6), (4,4,6), (4,5,5)`:

1. Any accepted `≤ 14`-row array pads to a `14 × 20` matrix over `Fin 3` in which every symbol
   appears at least 3 times per column.
2. Each column defines explicit rescaled `J(14, 2)` harmonic (`V_77`) and `J(14, 3)` harmonic
   (`V_273`) integer feature tensors using `vP = [12, 9, 4, -1, -3, -5]` and
   `vT = [-14, -9, -2, -4, -6, -5, 2]` (`vT_diff = 2`).
3. Expanding `0 ≤ 3 * ∑_{r ≠ s} (∑_c f_c(r, s))^2 + ∑_{r,s,t distinct} (∑_c g_c(r, s, t))^2`
   and verifying all 21 ordered column profiles (`Self ≤ 118,143,744`) and all
   `C(13, 8) = 1,287` ordered `3 × 3` contingency tables (`Cross ≤ -6,953,328`) inside Lean's
   kernel yields `0 ≤ 20 * 118,143,744 + 380 * (-6,953,328) = -279,389,760 < 0`, a contradiction.
4. Combined with the kernel-checked 15-setting witness `witness15_accepted`, this proves
   `ClearSpring.PCover20.pcover20_optimal`.

## Verification

```bash
lean PCover20.lean
```
