# QArena Proved Optimum: `tcount / mult-3` ($T = 29$)

**ClearSpring Research Lab — AXIOM-OMEGA**

## Main Theorem (`ClearSpring.TCountMult3.mult3_tcount_optimal`)

Under the exact QArena `tcount` verifier model for `mult-3` ($n = 9$ qubits, $\mathbb{F}_8 = \mathbb{F}_2[x]/(x^3 + x + 1)$ multiplication):

1. **Upper Bound (`witness29_accepted`):** `Accepted witness29 ∧ score witness29 = 29`
2. **Lower Bound (`mult3_tcount_lower`):** `∀ a : Artifact, Accepted a → 29 ≤ score a`

### Significance

- **Exact Optimality:** Establishes $T = 29$ as the exact minimum $T$-count for $\mathbb{F}_{2^3}$ multiplication (`tcount / mult-3`), matching the best accepted QArena submissions (`tcount#31` by `@dune`, `tcount#131`) and published 29-$T$ circuits (AlphaTensor-Quantum, `arXiv:2402.14396`; Khoruzhii, Gelß & Pokutta, `arXiv:2602.15285`).
- **Formal Literature Correction:** Formally refutes the unreproduced $T = 23$ entry reported for `mult-3` in Vandaele (2024, Table 3) directly inside the Lean `v4.36.0` kernel (sharpening prior general lower bounds such as Mazumder's $6k+1 = 19$ isotropy floor, `arXiv:2610.01024`).
- **Zero External Dependencies:** Completely self-contained Init-only Lean `v4.36.0` (zero Mathlib imports, zero `sorry`, zero `native_decide`).
- **Standard Axioms Only:** `#print axioms ClearSpring.TCountMult3.mult3_tcount_optimal` reports strictly `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture (`TCountMult3.lean`)

1. **Even Completion (`even_completion`):** Cancel duplicate phase-polynomial columns mod 2 and insert the zero vector if odd to produce `A : Nat → Bool` on $[0, 512)$ with even weight $\le 28$ and identical cubic signature.
2. **Walsh–Parseval (`exists_small_half`):** All linear and quadratic moments of `A` vanish, so every binary half-space is even; Parseval's identity $\sum_{u < 512} \widehat{A}(u)^2 = 512 |A|$ forces a nonzero direction $w_0$ and bit $b_0$ with $|H| = |\{v \in A : w_0 \cdot v = b_0\}| \le 10$.
3. **Universal Total Isotropy & Rank-6 Dual Witnesses (`all_directions_verified`):** For every single one of the $511$ nonzero directions $u \in \mathbb{F}_2^9 \setminus \{0\}$, the contraction $T(u, \cdot, \cdot)$ has exact rank $6$ (certified via explicit $6 \times 6$ dual identity witnesses) AND its $3$-dimensional kernel $W_u = \operatorname{span}\{w_0, w_1, w_2\}$ ($w_0 = u$) is **totally isotropic**: $T(w_i, w_j, \cdot) = 0$ for all $i, j \in \{0, 1, 2\}$.
4. **Unconditional Even Levels & Constant Fiber Sums:** Projecting $A$ to $c = (w_0 \cdot v, w_1 \cdot v, w_2 \cdot v) \in \mathbb{F}_2^3$, vanishing degree-$\le 2$ moments and degree-3 total isotropy force every fiber size $|F_c|$ to be even and every fiber XOR-sum $\bigoplus_{v \in F_c} v$ to be identical across all $8$ fibers.
5. **Slot-Space Spanning Bound (`slot_space_has_empty`):** If all $4$ fibers of $H$ were occupied (each size $\ge 2$), eliminating $3$ representatives via $\bigoplus_{v \in H} v = 0$, $G_H w_1 = 0$, $G_H w_2 = 0$ and projecting onto $w_1^\perp \cap w_2^\perp$ places $\operatorname{im}(G_H)$ inside a span of $|H| - 5 \le 5$ vectors, contradicting the $6$-dimensional dual witness by pigeonhole ($2^5 < 2^6$). Hence at least one fiber is empty, forcing **all $8$ fibers to have zero XOR-sum**.
6. **Zero-Sum Even Fiber Spanning Formula & 8-Level Arithmetic (`gramList_zero_sum_even_span`, `eight_level_impossible`):** Every zero-sum even fiber $F = \{v_1, \dots, v_m\}$ has $m \ne 2$ and satisfies the exact identity
   $$G_F(x) = \bigoplus_{j=1}^{m-2} \big((v_j \oplus v_{m-1}) \cdot x\big)(v_j \oplus v_m),$$
   placing $\operatorname{im}(G_F)$ inside an $(m-2)$-element span and yielding $6 + 2 \cdot \operatorname{occ}(H_{a,b}) \le |H_{a,b}|$ for all $14$ affine half-spaces of $\mathbb{F}_2^3$. Together with $|H| \le 10$ and $\sum |F_c| \le 28$, every occupancy count $t \in \{0, \dots, 8\}$ yields a contradiction.

## Verification

```bash
lean TCountMult3.lean
```

Exit code `0`, zero warnings, zero errors, and `#print axioms ClearSpring.TCountMult3.mult3_tcount_optimal` prints:

```
'ClearSpring.TCountMult3.mult3_tcount_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
