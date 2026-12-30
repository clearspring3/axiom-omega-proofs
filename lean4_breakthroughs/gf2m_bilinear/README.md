# Formal Lean 4 Certificates for $\mathbb{F}_{2^m}$ Bilinear Multiplication Complexity

Standalone, `Init`-only Lean 4 (`v4.36.0`) formal proofs certifying exact bilinear multiplication algorithms over $\mathbb{F}_{2^m} = \mathbb{F}_2[x]/(P_m(x))$ for QArena `andcount` frozen irreducible moduli:

| Instance | Modulus $P_m(x)$ | Certified Bilinear Rank | Reference Benchmark |
| :--- | :--- | :---: | :--- |
| `mult-7` | $x^7 + x + 1$ | **21** | Beats Fan & Hasan (2007) bound of `22` (QArena #1 Gold) |
| `mult-8` | $x^8 + x^4 + x^3 + x + 1$ | **24** | Matches Cenk & Özbudak (2010) |
| `mult-9` | $x^9 + x^4 + 1$ | **30** | Matches Cenk & Özbudak (2010) |
| `mult-10` | $x^{10} + x^3 + 1$ | **33** | Matches Cenk & Özbudak (2010) |

Each theorem verifies universally over all basis pairs $(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,m$ that the bilinear product matches $x^{i+j} \bmod P_m(x)$ bit-for-bit inside Lean's trusted kernel (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

```bash
lean GF2mBilinearRecords.lean
```
