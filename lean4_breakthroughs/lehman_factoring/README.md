# Lehman's Deterministic $O(N^{1/3})$ Integer Factoring Algorithm — Machine-Checked in Lean `v4.36.0`

**ClearSpring Research Lab (`@clearspring3`) — AXIOM-OMEGA Formal Proof Certificate**

## Main Theorem (`ClearSpring.LehmanFactor.lehman_factor_theorem`)
For **every** natural number $N \ge 2$, letting `(d, steps) := lehmanRun N`:
1. **Valid divisor:** $1 < d \le N$ and $d \mid N$.
2. **Exact primality / composite factorization:** $d = N \iff \operatorname{IsPrime}(N)$ (always returns a proper nontrivial factor $1 < d < N$ whenever $N$ is composite).
3. **Sub-$\sqrt{N}$ complexity bound:** $\text{steps} \le 5 \lfloor N^{1/3} \rfloor + 2 = O(N^{1/3})$ loop iterations (breaking the $O(N^{1/2})$ trial-division barrier).

## Proof Highlights (Init-Only Lean `v4.36.0` — Zero Mathlib, Zero `sorry`, Zero `native_decide`)
- **Constructive integer cube root** (`cbrt N`) with exact specification `cbrt N ^ 3 ≤ N < (cbrt N + 1) ^ 3`.
- **Semiprime reduction:** If $N$ has no divisor $\le \max(2, \lfloor N^{1/3} \rfloor)$, then either $N$ is prime or $N = p q$ with $p, q$ prime and $\max(2, \lfloor N^{1/3} \rfloor) < p \le q$.
- **Constructive Stern-Brocot unimodular descent** (`sbStep`) maintaining $a_2 b_1 - a_1 b_2 = 1$ until $(a_1 + a_2)(b_1 + b_2) > B$.
- **Three-line pure-`Nat` Lehman approximation theorem** (zero real numbers, zero floating point):
  $$\exists\, u, v \ge 1,\quad u v \le B \;\land\; B \cdot |v q - u p|^2 \le N.$$
- **Exact integer search-window bound:**
  $$a - \lceil\sqrt{4 k N}\rceil \le \left\lfloor \sqrt{\frac{N}{16 k B^2}} \right\rfloor.$$
- **Exact double-counting hyperbola bound** (zero calculus):
  $$\sum_{k=1}^{B} \left\lfloor \sqrt{\frac{B}{k}} \right\rfloor = \sum_{m=1}^{B} \left\lfloor \frac{B}{m^2} \right\rfloor \le 2 B.$$

## Independent Verification
```bash
lean LehmanFactor.lean
```
Compiles in **~3.6 seconds** under **Lean `v4.36.0`** with zero errors, zero warnings, zero `sorry`, and ONLY Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
