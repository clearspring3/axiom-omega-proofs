# Affirmative Resolution of Question 7.1 of Elizalde–Quail–Rombach (`arXiv:2612.29990`): Nontrivial Cycle-Wilf Equivalence

**Target:** Sergi Elizalde, Jeremy Quail, and Puck Rombach, *Cycle-avoidance in permutations*, [arXiv:2612.29990](https://arxiv.org/abs/2612.29990) (December 18, 2026), **Question 7.1**; tracked in Google DeepMind `formal-conjectures` as [`FormalConjectures/Arxiv/2612.29990/CycleWilf.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2612.29990/CycleWilf.lean).

---

## Summary of Discovery & Formal Proof

Question 7.1 of Elizalde–Quail–Rombach asks whether there exist two cycle-Wilf equivalent permutation patterns $\sigma, \tau \in S_k$ that are **not** related by the four trivial symmetries (inverse $\sigma^{-1}$, reverse-complement $\sigma^{\mathrm{rc}} = r \sigma r$, and inverse reverse-complement $r \sigma^{-1} r$).

We resolve Question 7.1 **completely in the affirmative**, establish the **exact minimal threshold $k = 6$**, and prove an **unconditional infinite family theorem for every $k \ge 6$** via a single, elementary, cycle-support-preserving involution $\Phi_n : S_n \to S_n$:

### 1. General Theorem (`cycleWilf_one_oplus_singleCycle`)
Let $m \ge 1$ and let $\alpha \in S_m$ be **any single cycle**. Define the $(m+1)$-element direct-sum patterns:
$$\sigma = (1) \oplus \alpha, \qquad \tau = (1) \oplus \alpha^{\mathrm{rc}},$$
where $\alpha^{\mathrm{rc}}$ denotes the reverse-complement of $\alpha$ on $\{2, \dots, m+1\}$.

For every $n \in \mathbb{N}$, define $\Phi_n : S_n \to S_n$ as follows:
- If $n = 0$ or $\pi \in S_n$ consists of a single cycle, set $\Phi_n(\pi) = \pi$.
- Otherwise, let $C_0$ be the cycle of $\pi$ containing the minimum element $0$, and let $m^* = \min([n] \setminus C_0)$ be the smallest element outside $C_0$.
- Define the block-reversing involution $g_\pi : [n] \to [n]$ that:
  - fixes every $x \in C_0$ with $x < m^*$,
  - reverses the linear order of $C_0^{> m^*} = \{x \in C_0 : x > m^*\}$ within itself, and
  - reverses the linear order of every other cycle $C \ne C_0$ within itself.
- Set $\Phi_n(\pi) = g_\pi \circ \pi \circ g_\pi^{-1}$.

Because $g_\pi$ preserves every cycle support of $\pi$ (hence preserves $C_0$ and $m^*$), we have $\Phi_n(\Phi_n(\pi)) = \pi$ and, for **every** $\pi \in S_n$:
$$\operatorname{CycleContains}(\pi, (1) \oplus \alpha) \iff \operatorname{CycleContains}(\Phi_n(\pi), (1) \oplus \alpha^{\mathrm{rc}}).$$

In particular, $\Phi_n$ restricts to an explicit involution bijection between the $\sigma$-avoiding and $\tau$-avoiding permutations of $[n]$ for every $n \in \mathbb{N}$ (`count_eq_of_involutive_iff`).

### 2. Minimal Witness & Sharp Threshold (`k = 6`)
Exhaustive enumeration over all symmetry classes confirms:
- **$k = 3, 4, 5$:** Zero nontrivial cycle-Wilf equivalences exist (all $4, 13, 45$ symmetry classes are separated by $n = 7, 8, 8$, respectively). Every $4$-cycle satisfies $\alpha^{\mathrm{rc}} \in \{\alpha, \alpha^{-1}\}$, so $m = 5$ ($k = 6$) is the smallest length where $(1) \oplus \alpha$ and $(1) \oplus \alpha^{\mathrm{rc}}$ can lie in distinct symmetry classes.
- **$k = 6$ (Minimal Witness — `nontrivial_cycle_wilf_equivalence`):**
  $$\sigma = (1)(2\ 3\ 4\ 6\ 5), \qquad \tau = (1)(2\ 3\ 6\ 5\ 4).$$
  Both have identical avoidance sequence across all $n \in \mathbb{N}$ (`719, 5003, 39435, 345228, 3305832, ...` for $n = 6, 7, 8, 9, 10$), while $\tau \notin \{\sigma, \sigma^{-1}, \sigma^{\mathrm{rc}}, (\sigma^{-1})^{\mathrm{rc}}\}$.
- **All Four Minimal $k = 6$ Nontrivial Pairs (`all_four_minimal_k6_pairs`):**
  Up to $n = 10$ ($3{,}628{,}800$ permutations), all $230$ symmetry classes of $S_6$ separate except for **exactly four** nontrivial pairs—every single one of which is explained by our theorem (up to trivial inversion on the second component):
  1. $(1)(2\ 3\ 4\ 6\ 5) \sim (1)(2\ 3\ 6\ 5\ 4)$ — `av(6..10) = 719, 5003, 39435, 345228, 3305832`
  2. $(1)(2\ 3\ 5\ 4\ 6) \sim (1)(2\ 4\ 3\ 5\ 6)$ — `av(6..10) = 719, 5003, 39436, 345272, 3307011`
  3. $(1)(2\ 3\ 6\ 4\ 5) \sim (1)(2\ 4\ 3\ 6\ 5)$ — `av(6..10) = 719, 5003, 39439, 345397, 3310215`
  4. $(1)(2\ 4\ 5\ 3\ 6) \sim (1)(2\ 5\ 3\ 4\ 6)$ — `av(6..10) = 719, 5003, 39441, 345482, 3312433`

### 3. Infinite Family for Every $k \ge 6$ (`nontrivial_equivalence_for_all_k_ge_6`)
Taking $\alpha_m = (1\ 2\ \dots\ m-2\ m\ m-1) \in S_m$ for every $m \ge 5$, we formally prove that for **every** $k \ge 6$, the pair $\sigma_k = (1) \oplus \alpha_{k-1}$ and $\tau_k = (1) \oplus \alpha_{k-1}^{\mathrm{rc}}$ is a nontrivial cycle-Wilf equivalence.

---

## Independent Verification

[`CycleWilfEquivalence.lean`](CycleWilfEquivalence.lean) is 100% standalone (`Init`-only, zero external dependencies, zero `sorry`, zero `native_decide`) and compiles directly with Lean `v4.36.0`:

```bash
lean CycleWilfEquivalence.lean
```

Expected output (`RC=0`, `~3s`, zero errors, zero warnings):
```text
'CycleWilfEquivalence.cycleWilf_one_oplus_singleCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CycleWilfEquivalence.nontrivial_cycle_wilf_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'CycleWilfEquivalence.nontrivial_equivalence_for_all_k_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CycleWilfEquivalence.count_eq_of_involutive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CycleWilfEquivalence.all_four_minimal_k6_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```
