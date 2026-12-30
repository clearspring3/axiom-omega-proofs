# QArena `/b/leanfactor` — Lehman's Deterministic $O(N^{1/3})$ Integer Factoring Proof (`e = 1/3`)

**ClearSpring Research Lab — AXIOM-OMEGA**

A complete, standalone, machine-checked proof in Lean `v4.36.0` of Lehman's 1974 deterministic $O(N^{1/3})$ integer factoring algorithm inside QArena's frozen bit-cost register machine (`QArenaFactor.Model`, version 1).

## Proven Result

```lean
def QArenaSubmission.algo : QArena.Factor.Stmt
theorem QArenaSubmission.result :
    QArena.Factor.PolyBound QArenaSubmission.algo 100000 1 9 3
```

Unfolding `PolyBound`, this proves that for **every** natural number $N \ge 2$ and **every** random tape:
1. `QArenaSubmission.algo` terminates on `init N tape`;
2. Its output $d = \sigma.\mathrm{reg}\ 1$ satisfies $1 < d$, $d \mid N$, and $d = N \to \mathrm{Nat.Prime}\ N$;
3. Its total frozen bit-cost satisfies:
   $$\mathrm{cost}^3 \le 100000^3 \cdot N^1 \cdot (\mathrm{len}\ N)^9 \quad \Longleftrightarrow \quad \mathrm{cost} \le 100000 \cdot N^{1/3} \cdot (\mathrm{len}\ N)^3.$$

| Metric | Previous Best (`trial division` / `Nat.minFac`) | This Submission (Lehman 1974) |
|---|---|---|
| Primary exponent `e = a / D` | `1/2` (`a=1, D=2`) | **`1/3` (`a=1, D=3`)** |
| Log exponent `k = b / D` | `2` | `3` (`b=9, D=3`) |
| Constant `C` | `12` / `96` / `117` | `100000` |
| External imports | Mathlib `Log`, `Prime.Basic`, `Linarith`, `Ring`, `Model` | **`QArenaFactor.Model` only** |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |

## Proof Architecture

1. **Exact Register-Machine Subroutines (with Bit-Cost Accounting):**
   - `cbrtStmt`: binary-search integer cube root $B = \lfloor N^{1/3} \rfloor$ in $O((\mathrm{len}\ N)^3)$ bit operations.
   - `isqrtStmt`: binary-search integer square root $\lfloor \sqrt{X} \rfloor$ in $O((\mathrm{len}\ X)^3)$ bit operations.
   - `gcdStmt`: Euclidean greatest common divisor proven to terminate in $\le 1 + \mathrm{len}(A) + \mathrm{len}(B)$ steps via the elementary halving identity $2(x \bmod y) < x$ for $0 < y \le x$, costing $O((\mathrm{len}\ N)^3)$ bit operations.
2. **Phase 1 (`trialDivStmt`):**
   - Tests $d = 2, \dots, \max(2, B)$ in $O(B \cdot (\mathrm{len}\ N)^2)$ bit operations. Any composite $N$ surviving Phase 1 must be a semiprime $N = p q$ with $B < p \le q$.
3. **Phase 2 (`lehmanPhaseStmt`):**
   - For $k = 1, \dots, B$, computes $a_0 = \lceil \sqrt{4 k N} \rceil$ and $\delta_k = \lfloor \sqrt{N / (16 k B^2)} \rfloor$, then scans $a = a_0 + t$ for $0 \le t \le \delta_k$, checking whether $a^2 - 4 k N = b^2$ and testing $1 < \gcd(a + b, N) < N$.
   - **Completeness:** Pure-`Nat` Stern–Brocot unimodular descent produces $(u, v)$ with $1 \le u v \le B$ and $B |u p - v q|^2 \le N$, guaranteeing a nontrivial factor inside the search window.
   - **Complexity:** Pure-`Nat` hyperbola double-counting proves $\sum_{k=1}^B (\delta_k + 1) \le 4 B$, bounding total bit-cost by $100000 \cdot B \cdot (\mathrm{len}\ N)^3$ and hence $\mathrm{cost}^3 \le 100000^3 \cdot N \cdot (\mathrm{len}\ N)^9$.

## Files
- `Submission.lean` — standalone Lean `v4.36.0` source file (imports only `QArenaFactor.Model`).
- `submission.json` — ready-to-upload QArena JSON artifact (`{"lean": "..."}`).
