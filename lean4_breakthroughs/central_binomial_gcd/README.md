# Sharp Universal Reduction of Chung's Conjecture 3 (arXiv:2612.11603)

**Target:** `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean` (`gcdCoprimeBand_two_pow_add_two`).

## Main Unconditional Formal Theorems (`CentralBinomialGcdReduction.lean`)

For **every** positive multiple $r$ of $6$, writing $n = 2^r + 2$:

1. **Exact Soulé Threshold (`largestPrimePower_two_pow_add_two`):** Neither $2^r + 1 = (2^{r/3} + 1)(2^{2r/3} - 2^{r/3} + 1)$ (whose factors are coprime and $> 1$) nor $2^r + 2$ is a prime power; hence $2^r$ is the exact largest prime power $\le n$, so Soulé's threshold is $b(n) = 2$ and the distinguished prime is $p = 2$.
2. **Exact Universal Lower Bound (`four_mul_dvd_choose`):** For every $2 < k < 2^r$ with $\gcd(2^r + 2, k) = 1$, $2^{r+2} + 8 = 4(2^r + 2) \mid \binom{2^r + 2}{k}$, proved via a self-contained Lean 4 proof of Legendre's and Kummer's valuation identities showing that $v_2(\binom{n}{k}) \le 2$ forces $k = 2^{r-1} + 1 = n / 2$.
3. **Exact 2-adic Upper Bound (`witness_v2_exact`):** The explicit coprime band witness $k = 2^{r-2} + 1$ attains $v_2(\binom{2^r + 2}{k}) = 3$, proving $16 \nmid \gcd B_1(2^r + 2)$.
4. **Complete Elimination of Every Prime $q \ge 5$ (`witness_prime_not_dvd`, `witness_prime_dvd`):**
   - For every prime $q \ge 5$ with $q \nmid n$: $q \nmid \gcd B_1(n)$ (witness $k = q^L$ when $q \le n$, or $k = 5$ when $q > n$, proved via base-$q$ Kummer carrylessness).
   - For every prime $q \ge 5$ with $q \mid n$: $5 \nmid (2^{6m} + 2)$ forces $q \ge 7$, and $120 \binom{n}{5} = n(n-1)(n-2)(n-3)(n-4)$ yields $q \cdot n \nmid \binom{n}{5}$.
5. **Grand Reduction Theorem (`chung_conj3_reduction_to_prime_three`):**
   $$\exists c \in \mathbb{N},\quad \gcd B_1(2^r + 2) = (2^{r+2} + 8) \cdot 3^c,$$
   and $\gcd B_1(2^r + 2) = 2^{r+2} + 8 \iff \exists k \in (2, 2^r),\; \gcd(2^r + 2, k) = 1 \wedge 9 \nmid \binom{2^r + 2}{k}$.
6. **Verified Exact Instantiations (`chung_conj3_r6`, `chung_conj3_r12`, `chung_conj3_r18`):**
   - $r = 6$: $\gcd B_1(66) = 264 = 2^8 + 8$ (witness $k = 29$)
   - $r = 12$: $\gcd B_1(4098) = 16392 = 2^{14} + 8$ (witness $k = 11$)
   - $r = 18$: $\gcd B_1(262146) = 1048584 = 2^{20} + 8$ (witness $k = 29$)

## Verification

Standalone `Init`-only Lean 4 (`v4.36.0`): zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

```bash
lean CentralBinomialGcdReduction.lean
```
