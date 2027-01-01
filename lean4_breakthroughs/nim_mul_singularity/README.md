# Disproof of MathOverflow 513363: Singularity of the Conway Nim-Multiplication Table (`M_4007`)

**Target:** `google-deepmind/formal-conjectures`, `FormalConjectures/Mathoverflow/513363.lean` (`Mathoverflow513363.mathoverflow_513363`), formalizing [MathOverflow 513363](https://mathoverflow.net/questions/513363) (asked by Philip Weiss).

## Prior work and attribution

This is an **independent** solution, not the first. An earlier disproof of the same conjecture — using the same counterexample `n = 4007` and the same Walsh–Hadamard nullvector approach (420-term spectrum, modular rank plus rational reconstruction, reduction to weighted lookups, Lean formalization via a quadratic-field tower matching recursive `mex`) — was submitted as [`lefttosolve2/open-math-agents` PR #178596 (`mo-513363`, by julianibarz)](https://github.com/lefttosolve2/open-math-agents/pull/178596) before this work. We make no priority claim. We arrived at the counterexample and certificate independently and reproduce them here with a standalone Lean 4 development for the record.

## Result

Let $a \otimes b$ be Conway's nim-multiplication, and let $M_n \in \mathbb{Z}^{n \times n}$ have entries $(M_n)_{i,j} = i \otimes j$ for $1 \le i, j \le n$. MathOverflow 513363 conjectured that $M_n$ is nonsingular for all $1162 \le n \le 65538$ (with the next singular interval $[65539, 131068]$).

The conjecture is **false**. The minimal counterexample in the range is

$$\det(M_{4007}) = 0, \qquad \operatorname{rank}(M_{4007}) = 4006 \quad (1162 \le 4007 \le 65538).$$

$M_n$ is nonsingular for all $1162 \le n \le 4006$ and drops rank for the first time at $n = 4007$ (corank 1). Further singular examples occur at $n = 4016$ (corank 2), $4032$ (corank 1), and $4064$ (corank 5).

## Proof architecture (zero `sorry`, zero `native_decide`)

Checking $M_{4007} v = 0$ entry by entry needs $4007^2 \approx 1.6 \times 10^7$ evaluations, infeasible in the Lean kernel without `native_decide`. Instead we use the $\mathbb{F}_2$-bilinear bit structure of Conway nim-multiplication via a Walsh–Hadamard certificate on $\mathbb{F}_2^{12}$ (`Fin 4096`):

1. **`NimMul/NimField.lean`** (pure `Init`, zero Mathlib): constructs the Fermat 2-power tower $\mathrm{GF}(2) \to \mathrm{GF}(4) \to \mathrm{GF}(16) \to \mathrm{GF}(256) \to \mathrm{GF}(65536)$ (`nm65536`) and proves Conway's `mex` characterization for all $a, b < 4096$.
2. **`NimMul/WalshCert.lean`** (pure `Init`, zero Mathlib): defines an exact 420-term Walsh–Hadamard spectrum $W$ on `Fin 4096` with $W(0) = 0$, giving an integer nullvector $v_{\mathrm{ext}}$; proves $\mathbb{F}_2$-bilinearity of every output bit $(x \otimes y)_k = \langle L_k(y), x \rangle \pmod 2$; and certifies by pure kernel `decide` that $v_{\mathrm{ext}}(4007) \ne 0$, $v_{\mathrm{ext}}(x) = 0$ for $4008 \le x < 4096$, and $\sum_{k} 2^k W(L_k(y)) = 0$ for all $1 \le y \le 4007$. This yields $\sum_{x=1}^{4007} v_{\mathrm{ext}}(x)\,(x \otimes y) = 0$ for every $1 \le y \le 4007$.
3. **`NimMul.lean`** / **`Solution.lean`** (Mathlib `v4.36.0`): proves `Mathoverflow513363.nimMul a b = NimField.nm65536 a b` for all $a, b < 4096$ by strong induction on $a + b$, then applies `Matrix.adjugate_mul` over $\mathbb{Z}$ to conclude `(M 4007).det = 0` and hence the negation of `mathoverflow_513363`.

The counterexample was found by an incremental symmetric $LDL^T$ Schur-complement scan over $\mathbb{F}_p$ ($p = 998244353$ and two further primes) for $n \ge 1162$, then CRT reconstruction of the primitive integer nullvector (1407 nonzero entries, gcd 1, max absolute entry 8,021,991,619) and its 420-term Walsh transform.

## Verification

Standalone Lean 4 (`v4.36.0`). The core `NimMul/` modules are pure `Init` (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). `Challenge.lean` / `Solution.lean` provide the Mathlib `v4.36.0` bridge to the verbatim DeepMind definitions.

```bash
lake build Challenge Solution
```

*License:* Apache-2.0.
