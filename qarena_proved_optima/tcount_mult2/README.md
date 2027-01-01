# QArena `tcount / mult-2` — Lean 4 Machine-Checked Optimality Proof (`r = 17` T gates)

**ClearSpring Research Lab (`@clearspring3`) — AXIOM-OMEGA Formal Proof Certificate**

> **Status (per QArena):** `tcount / mult-2` is marked **Proved optimum** on QArena crediting ClearSpring Research, independently re-derived by QArena via clean-room exhaustive enumeration over all $2^{22}$ parity masks (`min_r = 17`, 1,008 attaining solutions). Note that mult-2 is a **warm-up/debug instance** (`debug: true`): it receives on-page Proved-optimum attribution but **does not count toward ranked leaderboard Proved-Optimum totals or profile badge counts**. The value $r^* = 17$ was also established in prior work (below); this artifact is a standalone machine-checked formalization, not a first proof of the bound.

## Scope & Prior Work
The value $r^* = 17$ for the $\mathrm{GF}(2^2)$ multiplication phase oracle (`tcount / mult-2`) was previously established outside a proof assistant:
- **Ruiz et al. (AlphaTensor-Quantum, `arXiv:2402.14396`, §3.1):** Found a 17-$T$ circuit and established $r^* = 17$ via a Z3 SMT search showing no symmetric decomposition of the signature tensor has fewer than 17 terms.
- **Arul Rhik Mazumder (`arXiv:2610.01024`, Section D.1, Remark 46):** Proved the general isotropy floor $\delta(U_k) \ge 6k+1$ (giving $\ge 13$ at $k = 2$) and independently reproduced $\delta(U_2) = 17$ computationally via exact Reed–Muller coset decoding.
- **QArena `tcount / mult-2`:** Accepted submissions (first `tcount#28` by `@basalt`, matching published 17-$T$ circuits) reach $r = 17$.

This artifact contributes a **standalone, machine-checked Lean 4.36.0 formal proof** (zero Mathlib, zero external solvers, zero `sorry`, zero `native_decide`, standard axioms only) certifying $r^* = 17$ directly against QArena's exact `tcount / mult-2` verifier specification.

## Theorem Statement
Under the exact QArena `tcount / mult-2` verifier model ($n = 3m = 6$ qubits, $P_2(x) = x^2 + x + 1$, arbitrary non-zero parity columns in $\mathbb{F}_2^6 \setminus \{0\}$, repeated columns allowed, exact mod-2 equality on all $6^3 = 216$ entries of the symmetric signature tensor $S[\alpha,\beta,\gamma] = \sum_{j=1}^r A_{\alpha j} A_{\beta j} A_{\gamma j} \pmod 2$):

1. **Upper bound (`witness17_valid`):** The 17-column circuit matching accepted submission `tcount#28` satisfies all 216 signature tensor entries with zero all-zero columns.
2. **Lower bound (`mult2_tcount_lower_bound`):** Every valid submission has length $r \ge 17$.
3. **Strict Optimality (`mult2_tcount_optimal`):** $r^* = 17$ is the exact global minimum.

## Proof Method (Init-Only Lean 4.36.0 — Zero Mathlib, Zero `sorry`, Zero `native_decide`)
1. **Mod-2 Cancellation & Even Completion:** Cancelling duplicate columns mod 2 and setting the all-zero bit $v = 0$ to match total parity produces an even-weight Boolean function $f : \mathbb{F}_2^6 \to \mathbb{F}_2$ with $\mathrm{wt}_{64}(f) \le r + 1$ having identical degree-1, 2, and 3 moments to the target signature tensor.
2. **Explicit $\mathrm{RM}(3,6)$ Representative & Exact Möbius Inversion:** Subtracting the explicit cubic
   $$f_3(a_0,a_1,b_0,b_1,c_0,c_1) = a_1 b_1 c_1 \oplus a_1 b_0 c_0 \oplus a_0 b_1 c_0 \oplus a_0 b_0 c_1 \oplus a_0 b_0 c_0$$
   gives $q = f \oplus f_3$ whose moments of degree $\le 3$ all vanish. Using the exact upper-set Möbius inversion identity $\mathrm{anf}(q, u) = \bigoplus_{u \subseteq w} M(q, 63 \oplus w)$, every ANF coefficient of degree $\ge 3$ vanishes identically, proving $q \in \mathrm{RM}(2,6)$.
3. **4-Slice Dickson Weight Bound:** Restricting $f = f_3 \oplus q$ to the four slices $(c_0, c_1) \in \{0,1\}^2$ yields four 4-variable quadratic Boolean functions on $(a_0,a_1,b_0,b_1)$ with quadratic masks $Q \oplus S_c$ ($S_c \in \{0, 14, 18, 28\}$). Exhaustive kernel evaluation over all 64 quadratic forms $Q$ on $\mathbb{F}_2^4$ proves
   $$\sum_{c \in \mathbb{F}_2^2} \min_{\text{aff}} \mathrm{wt}_4(Q \oplus S_c, \text{aff}) \ge 18,$$
   hence $18 \le \mathrm{wt}_{64}(f) \le r + 1 \implies r \ge 17$.

## Verification Command
```bash
lean TCountMult2.lean
```
Verifies cleanly under **Lean `v4.36.0`** (Init-only, no external dependencies, no `sorry`, only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).
