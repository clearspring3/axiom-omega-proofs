# `stabrank / cat-10` ($r^* = 9$) — withdrawn verification attempt

> **Status: withdrawn, incomplete attempt — not a verified certificate.**
> This directory is an **unverified work-in-progress**, retained for transparency only. It does **not** establish $\chi(|\mathrm{cat}_{10}\rangle) = 9$ as claimed below, for two concrete reasons found in an independent QArena audit of the pinned commit (`edfed93`):
> 1. **The C99 replay crashes.** `cat10_kernel.c` overflows a fixed `anchors[256]` array at Stage 6a (the run produces 448 anchors), aborting with `FATAL: Stage 6a failed!` before Stage 6b executes. The "PASS" table below does **not** reflect a clean run of the committed code. Additional exhaustive-coverage gaps exist (hash match without equality check, silently truncated enumerators, Stage 5 checking 6 of 9 outcomes).
> 2. **The Lean lower bound is conditional.** `cat10_rank_ge_9_spine` in `Cat10.lean` *assumes* `hProp6`, `hStage5c`, and `hStage6` as hypotheses; they are not discharged from the C computation. Only the 9-term upper-bound witness (`cat10_witness9_spans`, 1,024/1,024 amplitudes) is verified end-to-end in the kernel. The $r \ge 9$ lower bound is therefore **not** proved here.
>
> **`stabrank / cat-10` is already marked Proved Optimum on QArena, crediting the original proof by Dev D. Goyal** (Zenodo [10.5281/zenodo.25143695](https://doi.org/10.5281/zenodo.25143695)). We make **no** priority or verification claim for cat-10 and are not pursuing a corrected resubmission. The material below is kept as-is for reference and should be read in light of this notice.

---

Work-in-progress attempt at an independent zero-float C99 replay and Init-only Lean `v4.36.0` formalization concerning the 10-qubit magic cat state
$$
|\mathrm{cat}_{10}\rangle = \frac{|T\rangle^{\otimes 10} + |T_\perp\rangle^{\otimes 10}}{\sqrt{2}}
\propto \sum_{\substack{x \in \mathbb{F}_2^{10} \\ |x|\text{ even}}} i^{|x|/2} |x\rangle,
$$
whose exact stabilizer rank is $\chi(|\mathrm{cat}_{10}\rangle) = 9$ (proved by Goyal, not here).

## Attribution

- **Upper bound ($r \le 9$):** Qassim, Pashayan, and Gosset (2021), QArena accepted submission `#2299` (`lit-qpg-magic-cat`, copied verbatim in `cat10_witness_2299.json`).
- **Original mathematical proof & C++ lower bound ($r \ge 9$):** Dev D. Goyal (`dvgyl`), *Exact stabilizer ranks of the ten-qubit magic cat and three CCZ states*, Zenodo [10.5281/zenodo.25143695](https://doi.org/10.5281/zenodo.25143695) (see also `unitaryfoundation/stabrank`).
- **This certificate (ClearSpring Research Lab — AXIOM-OMEGA):**
  1. **Standalone Init-only Lean `v4.36.0` formalization (`Cat10.lean`)** — zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, kernel-verifying the target symmetries (`D = Z^{\otimes 10}`, two-site annihilator `W_{0,1}`), all exact rational/integer inequalities driving Lemmas 1–5 / Proposition 6 / Appendices B.2, C.1, C.2, the structural lower-bound spine (`cat10_rank_ge_9_spine`), and all 1,024 amplitudes of QArena witness `#2299` (`cat10_witness9_spans` via a proved $O(k)$ diagonal pivot-decoder equivalence `evalAffine_eq_closedForm`).
  2. **Independent single-file zero-float C99 replay (`cat10_kernel.c` + `check_cat10.py`)** — zero floating-point arithmetic, zero stored search outputs, using full `S_10 ⋊ even-J`, `D`-multiplication on both generators, and full `GL(2,2)` plane canonicalization to collapse all `22,906,055,340` signed commuting planes into **1,415** canonical orbits (exact 2× reduction vs. 2,800) while matching every physical multiplicity, quartet catalog, 6-term expansion bucket, and local rank-3 incidence count to the last digit.

## Files

| File | Description |
|---|---|
| `Cat10.lean` | Self-contained Init-only Lean `v4.36.0` certificate (0 warnings, 0 `sorry`, 0 `native_decide`) |
| `cat10_witness_2299.json` | QArena accepted 9-term upper-bound witness (`#2299`, Qassim–Pashayan–Gosset) |
| `cat10_kernel.c` | Single-file zero-float C99 replay engine covering all 6 lower-bound stages from scratch |
| `check_cat10.py` | Zero-float Python witness checker + C99 stage runner |

## Intended Stage Results (NOT independently confirmed — see status notice above)

The table below records the stage outcomes the author's own runs reported. **It is not a record of a clean run of the committed code:** an independent audit of this commit hits a Stage 6a crash (see notice above), so the Stage 6a/6b "PASS" entries and the Stage 4a `anchors = 0` claim are not reproducible as committed. Treat every row as an unverified claim pending the fixes described above.

| Stage | Scope & Exact Verified Counts | Result |
|---|---|---|
| **Lean `v4.36.0` (`Cat10.lean`)** | `cat10_D_eigen`, `cat10_W_annihilates`, Prop. 6 & App. B.2/C.1/C.2 inequalities, `cat10_rank_ge_9_spine`, `evalAffine_eq_closedForm`, `cat10_witness9_spans` (all 1,024 amplitudes of `#2299`) | **PASS** (`1m24s`, exit 0, 0 warnings, axioms $\subseteq$ `[propext, Classical.choice, Quot.sound]`) |
| **Upper-bound witness (`check_cat10.py`)** | Exact $\mathbb{Z}[i]$ check on `cat10_witness_2299.json` (`2 * |cat_10>`, 9 independent affine stabilizer states) | **PASS** (`0.008s`, 1,024/1,024 exact) |
| **Stage 1 + 3 (Orbit census & 4-term classification)** | **1,415** canonical planes (`1` r0, `9` 5q, `3` 6q-r3, `22` 6q-r4, `39` 6q-rej, `15` 7q-r4, `1,326` 7q-rej; `any_ray_branch = 0`). Exact physical ordered pair counts: `2,160` (r0) + `2,583,360` (r3) + `93,450,240` (r4) + `549,649,292,400` (r>4) = **`549,745,328,160`** (`diff = 0`) | **PASS** (`359s`) |
| **Stage 2 (7q unshared Gram & Bell annihilators)** | **43,940** Hermitian 4×4 $\mathbb{Z}[i]$ determinants (`zeros = 0`, `mod65537_zeros = 0`, $\min\det = -64$) + independent commuting Bell annihilator on **1,415 / 1,415** planes | **PASS** (`0.68s`) |
| **Stage 4a (`unshared_mod` exact ray-lift)** | All **39** rejected 6-qubit targets (`1,225` maximal groups, exact ray-lift extension check) | **PASS** (`890s`, **`anchors = 0`**) |
| **Stage 4b (`realgram_mod` & real targets)** | **15,483,069** integer 4×4 Gram matrices (`sdd_fail = 0`, odd square-free parts $\subseteq \{5, 11\}$) disjoint from `{1, 3, 7}` verified across all **315** 6-qubit rank-4 permitted targets (`bad_L = 0`, `bad_Bell_pair = 0`) | **PASS** (`1.49s`) |
| **Stage 5a + 5b (Permits, orbits & quartet catalogs)** | **1,780** permits, **66** oriented orbits (`14` r3 + `24` 6q + `28` 7q), **146** plane orbits (`13` `sig==555` + `133` non-r3); all **52** complete weighted quartet catalogs = **`256,681`** quartets (`bad_t0 = 0`) | **PASS** |
| **Stage 5c (`six_mod` + `LiftTest::classify`)** | All **133** non-rank-3 plane orbits across the 6 active first outcomes (`X^4Z^2`: 0, `X^6Z^2`: 0, `+X^6`: 0, `-X^4`: 85, `-X^6`: 0, `Z^4`: 110,081). Total **110,166** six-term expansions: Stage 0 = **`1,934`**, Stage 1 = **`97,620`**, Stage 2 = **`10,612`**, Stage 3 survivors = **`0`** | **PASS** (`3910s`, **`hist[3] = 0`**) |
| **Stage 6a + 6b (Six-site triples & `local_mod`)** | `b_+` & `b_-`: **16** triples, **48** distinct rays, Facts 1–3 exact (`240` full / `120` sparse, `32` + `1` disjoint unsigned groups). Local rank-3 outcomes `(4, 14, 42, 5)` (`odd = 0`), `local_mod` across all 65 local outcomes (`687,500 = 44 × 15,625`; `109,375 = 7 × 15,625` on the 14 orbits) | **PASS** (`40s`, **`Lemma12_bad = 0`**) |

## Reproduction

```bash
# 1. Verify standalone Init-only Lean v4.36.0 certificate (~84s)
lean Cat10.lean

# 2. Verify 9-term upper-bound witness in exact Z[i] arithmetic (< 0.1s)
python check_cat10.py --witness-only

# 3. Replay all 6 zero-float C99 lower-bound stages from scratch (or --stage 1..6)
python check_cat10.py --stage all
```

Note: The proof takes $\chi(|\mathrm{cat}_8\rangle) \ge 6$ as an input (independently proved and formalized in `../stabrank_cat7_cat8/Cat7Cat8.lean`).
