/-
  CentralBinomialGcdReduction.lean
  =============================================================================
  Sharp Universal Reduction of Chung's Conjecture 3 (arXiv:2612.11603)
  Target: google-deepmind/formal-conjectures
          FormalConjectures/Arxiv/2612.11603/CentralBinomialGcd.lean
          `gcdCoprimeBand_two_pow_add_two`

  Main Unconditional Theorems (for ALL r > 0 with r % 6 = 0, setting n = 2^r + 2):
    1. Exact Soule threshold (`largestPrimePower_two_pow_add_two`):
       Neither 2^r + 1 nor 2^r + 2 is a prime power; 2^r is the largest prime
       power <= n, so b(n) = 2 and the distinguished prime is p = 2.
    2. Universal lower bound (`four_mul_dvd_choose`):
       2^(r+2) + 8 = 4*n divides gcd B_1(2^r + 2).
    3. Exact 2-adic valuation (`witness_v2_exact`):
       Witness k = 2^(r-2) + 1 satisfies 2 < k < 2^r, gcd(n, k) = 1, and
       16 does not divide C(n, k).
    4. Complete elimination of all primes q >= 5 (`witness_prime_not_dvd`,
       `witness_prime_dvd`):
       For every prime q >= 5, q does not divide gcd B_1(n) / (4*n).
    5. Sharp reduction to the single prime q = 3 (`chung_conj3_reduction_to_prime_three`):
       There exists c : Nat such that gcd B_1(2^r + 2) = (2^(r+2) + 8) * 3^c,
       and Chung's Conjecture 3 holds at r iff there exists k in (2, 2^r) with
       gcd(2^r + 2, k) = 1 and ¬ (9 ∣ C(2^r + 2, k)).
    6. Exact verified instantiation at r = 6 (`chung_conj3_r6`):
       gcd B_1(66) = 264 = 2^8 + 8 (via witness k = 29).

  Self-contained Init-only Lean 4 proof: zero Mathlib, zero sorry, zero
  native_decide, standard axioms only [propext, Classical.choice, Quot.sound].
  ClearSpring Research Lab (clearspring3)
-/

namespace CentralBinomialGcdReduction

/-! ## Section 1: Elementary Primality, Divisibility, and Binomial Coefficients -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsPrimePow (m : Nat) : Prop :=
  ∃ p e, IsPrime p ∧ 1 ≤ e ∧ m = p ^ e

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem choose_eq_zero_of_lt : ∀ {n k}, n < k → choose n k = 0
  | 0, k, hk => by cases k with | zero => omega | succ _ => rfl
  | n + 1, k, hk => by
    cases k with
    | zero => omega
    | succ j =>
      simp [choose, choose_eq_zero_of_lt (n := n) (k := j) (by omega),
            choose_eq_zero_of_lt (n := n) (k := j + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega)]

theorem choose_pos : ∀ {n k}, k ≤ n → 0 < choose n k
  | _, 0, _ => by simp [choose]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    simp only [choose]
    have h1 : 0 < choose n k := choose_pos (by omega)
    omega

theorem choose_mul_fact : ∀ n k, k ≤ n → choose n k * fact k * fact (n - k) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self _
      rw [hsub, choose_self]
      simp [fact]
    · have hk_le : k ≤ n := by omega
      have hkp1_le : k + 1 ≤ n := by omega
      have ih1 := choose_mul_fact n k hk_le
      have ih2 := choose_mul_fact n (k + 1) hkp1_le
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1]
      simp only [choose]
      have hl : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        calc choose n k * fact (k + 1) * fact (n - k)
            = (k + 1) * (choose n k * fact k * fact (n - k)) := by
              simp only [fact]; ac_rfl
          _ = (k + 1) * fact n := by rw [ih1]
      have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        conv => lhs; rw [hsub2]
        rw [fact, ← hsub2]
      have hr : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        calc choose n (k + 1) * fact (k + 1) * fact (n - k)
            = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by rw [hfnk]
          _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
          _ = (n - k) * fact n := by rw [ih2]
      calc (choose n k + choose n (k + 1)) * fact (k + 1) * fact (n - k)
          = choose n k * fact (k + 1) * fact (n - k) +
            choose n (k + 1) * fact (k + 1) * fact (n - k) := by
              rw [Nat.add_mul, Nat.add_mul]
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [hl, hr]
        _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by congr 1; omega
        _ = fact (n + 1) := rfl

theorem k_mul_choose {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * choose n k = n * choose (n - 1) (k - 1) := by
  have h1 := choose_mul_fact n k hkn
  have h2 := choose_mul_fact (n - 1) (k - 1) (by omega)
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rw [hsub] at h2
  have hfk : fact k = k * fact (k - 1) := by
    cases k with | zero => omega | succ j => simp [fact]
  have hfn : fact n = n * fact (n - 1) := by
    cases n with | zero => omega | succ m => simp [fact]
  have hpos : 0 < fact (k - 1) * fact (n - k) :=
    Nat.mul_pos (fact_pos _) (fact_pos _)
  have heq : (k * choose n k) * (fact (k - 1) * fact (n - k)) =
             (n * choose (n - 1) (k - 1)) * (fact (k - 1) * fact (n - k)) := by
    calc (k * choose n k) * (fact (k - 1) * fact (n - k))
        = choose n k * (k * fact (k - 1)) * fact (n - k) := by ac_rfl
      _ = choose n k * fact k * fact (n - k) := by rw [← hfk]
      _ = fact n := h1
      _ = n * fact (n - 1) := hfn
      _ = n * (choose (n - 1) (k - 1) * fact (k - 1) * fact (n - k)) := by rw [← h2]
      _ = (n * choose (n - 1) (k - 1)) * (fact (k - 1) * fact (n - k)) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hpos heq

theorem dvd_of_gcd_one_mul {a b c : Nat} (hg : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hd

theorem dvd_choose_of_coprime {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hg : Nat.gcd n k = 1) :
    n ∣ choose n k := by
  have h := k_mul_choose hk1 hkn
  have hd : n ∣ k * choose n k := ⟨choose (n - 1) (k - 1), h⟩
  exact dvd_of_gcd_one_mul hg hd

theorem choose_five_mul_120 {n : Nat} (hn : 5 ≤ n) :
    120 * choose n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have h1 := choose_mul_fact n 5 hn
  have hfact5 : fact 5 = 120 := by decide
  have hfn : fact n = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * fact (n - 5) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [fact, Nat.add_sub_cancel]
    have h1' : m + 5 - 1 = m + 4 := by omega
    have h2' : m + 5 - 2 = m + 3 := by omega
    have h3' : m + 5 - 3 = m + 2 := by omega
    have h4' : m + 5 - 4 = m + 1 := by omega
    rw [h1', h2', h3', h4']
    ac_rfl
  rw [hfact5, hfn] at h1
  have hpos : 0 < fact (n - 5) := fact_pos _
  have h1' : (120 * choose n 5) * fact (n - 5) =
             (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) * fact (n - 5) := by
    calc (120 * choose n 5) * fact (n - 5) = choose n 5 * 120 * fact (n - 5) := by ac_rfl
      _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * fact (n - 5) := h1
  exact Nat.eq_of_mul_eq_mul_right hpos h1'

/-! ## Section 2: Prime Divisibility Lemmas (Euclid's Lemma & Prime Powers) -/

theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

theorem IsPrime.gcd_eq_one_or_dvd {p a : Nat} (hp : IsPrime p) :
    Nat.gcd p a = 1 ∨ p ∣ a := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hd with h1 | h2
  · exact Or.inl h1
  · right; rw [← h2]; exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.gcd_eq_one_or_dvd (a := a) with hg | ha
  · exact Or.inr (dvd_of_gcd_one_mul hg h)
  · exact Or.inl ha

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {e}, p ∣ a ^ e → p ∣ a
  | 0, h => by
    have : p = 1 := Nat.dvd_one.mp h
    exact absurd this hp.ne_one
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact hp.dvd_pow h1
    · exact h2

theorem IsPrime.eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hq.2 p hd with h1 | h2
  · exact absurd h1 hp.ne_one
  · exact h2

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsPrime at hp
      have hnot : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd0 : d ≠ 0 := by
        intro h0; subst h0
        rcases hd with ⟨c, hc⟩; simp at hc; omega
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < n := by omega
      rcases ih d hd_lt (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

theorem prime_dvd_of_dvd_pow {p d e : Nat} (hp : IsPrime p) (hd : d ∣ p ^ e) (hd2 : 2 ≤ d) :
    p ∣ d := by
  rcases exists_prime_dvd hd2 with ⟨q, hq, hqd⟩
  have hqp : q ∣ p ^ e := Nat.dvd_trans hqd hd
  have hq_dvd_p : q ∣ p := hq.dvd_pow hqp
  have heq : q = p := hq.eq_of_dvd_prime hp hq_dvd_p
  subst heq
  exact hqd

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h2 : ¬ (2 ∣ 3) := by decide
  by_cases h : d = 2
  · subst h; exact absurd hd h2
  · omega

theorem coprime_pow_right {a b : Nat} (hg : Nat.gcd a b = 1) : ∀ e, Nat.gcd a (b ^ e) = 1
  | 0 => by simp
  | e + 1 => by
    rw [Nat.pow_succ]
    have ih := coprime_pow_right hg e
    by_cases h1 : Nat.gcd a (b ^ e * b) = 1
    · exact h1
    · exfalso
      have hpos : 0 < Nat.gcd a (b ^ e * b) := by
        have : Nat.gcd a (b ^ e * b) = 0 → a = 0 := fun h0 => (Nat.gcd_eq_zero_iff.mp h0).1
        by_cases h0 : Nat.gcd a (b ^ e * b) = 0
        · have ha0 := this h0
          rw [ha0, Nat.gcd_zero_left] at hg
          rw [ha0, hg] at h0; simp at h0
        · omega
      rcases exists_prime_dvd (n := Nat.gcd a (b ^ e * b)) (by omega) with ⟨p, hp, hpg⟩
      have hpa : p ∣ a := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpb : p ∣ b ^ e * b := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      rcases hp.dvd_mul hpb with hp1 | hp2
      · have : p ∣ Nat.gcd a (b ^ e) := Nat.dvd_gcd hpa hp1
        rw [ih] at this; exact hp.ne_one (Nat.dvd_one.mp this)
      · have : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hp2
        rw [hg] at this; exact hp.ne_one (Nat.dvd_one.mp this)

/-! ## Section 3: Exact Soule Threshold for n = 2^(6m) + 2 -/

theorem two_pow_even_mod3 : ∀ m, 2 ^ (2 * m) % 3 = 1
  | 0 => by decide
  | m + 1 => by
    have ih := two_pow_even_mod3 m
    have h : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m) * 4 := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [h, Nat.mul_mod, ih]

theorem two_pow_6m_mod9 : ∀ m, 2 ^ (6 * m) % 9 = 1
  | 0 => by decide
  | m + 1 => by
    have ih := two_pow_6m_mod9 m
    have h : 2 ^ (6 * (m + 1)) = 2 ^ (6 * m) * 64 := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [h, Nat.mul_mod, ih]

theorem two_pow_gt_two {r : Nat} (hr : 2 ≤ r) : 2 < 2 ^ r := by
  have h1 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  omega

theorem not_isPrimePow_two_pow_add_two {r : Nat} (hr : 2 ≤ r) :
    ¬ IsPrimePow (2 ^ r + 2) := by
  rintro ⟨p, e, hp, he, hEq⟩
  have h2dvd : 2 ∣ p ^ e := by
    rw [← hEq]
    have : 2 ∣ 2 ^ r := by
      cases r with | zero => omega | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    exact Nat.dvd_add this (Nat.dvd_refl 2)
  have h2p : 2 ∣ p := isPrime_two.dvd_pow h2dvd
  have hp2 : p = 2 := (isPrime_two.eq_of_dvd_prime hp h2p).symm
  subst hp2
  have hgt : 2 < 2 ^ r := two_pow_gt_two hr
  have hlt1 : 2 ^ r < 2 ^ e := by omega
  have hlt2 : 2 ^ e < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  have hre : r < e := by
    apply Classical.byContradiction; intro hle
    have : 2 ^ e ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have : 2 ^ (r + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem not_isPrimePow_two_pow_add_one {m : Nat} (hm : 1 ≤ m) :
    ¬ IsPrimePow (2 ^ (6 * m) + 1) := by
  rintro ⟨p, e, hp, he, hEq⟩
  let x := 2 ^ (2 * m)
  have hx4 : 4 ≤ x := by
    have : 2 ^ 2 ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    exact this
  have hcube : 2 ^ (6 * m) = x * x * x := by
    show 2 ^ (6 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ (2 * m)
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hfac : (x + 1) * (x * x - x + 1) = 2 ^ (6 * m) + 1 := by
    rw [hcube]
    have hge : x ≤ x * x := Nat.le_mul_self x
    have hmul : (x + 1) * (x * x - x + 1) = x * (x * x - x) + x + (x * x - x) + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; simp only [Nat.one_mul, Nat.mul_one]; omega
    have hsub1 : x * (x * x - x) + x * x = x * x * x := by
      rw [Nat.mul_sub_left_distrib]
      have h' : x * x ≤ x * (x * x) := by
        calc x * x = 1 * (x * x) := by simp
          _ ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) (by omega)
      have hassoc : x * (x * x) = x * x * x := by ac_rfl
      omega
    omega
  have ha_ge : 2 ≤ x + 1 := by omega
  have hb_ge : 2 ≤ x * x - x + 1 := by
    have h4x : 4 * x ≤ x * x := Nat.mul_le_mul_right x hx4
    omega
  have hd1 : x + 1 ∣ p ^ e := ⟨x * x - x + 1, by rw [← hEq, hfac]⟩
  have hd2 : x * x - x + 1 ∣ p ^ e := ⟨x + 1, by rw [← hEq, ← hfac, Nat.mul_comm]⟩
  have hp1 : p ∣ x + 1 := prime_dvd_of_dvd_pow hp hd1 ha_ge
  have hp2 : p ∣ x * x - x + 1 := prime_dvd_of_dvd_pow hp hd2 hb_ge
  have hid : (x + 1) * (x - 2) + 3 = x * x - x + 1 := by
    have hmul : (x + 1) * (x - 2) + (x + 1) * 2 = (x + 1) * x := by
      rw [← Nat.mul_add]; congr 1; omega
    have hx2 : (x + 1) * x = x * x + x := by rw [Nat.add_mul, Nat.one_mul]
    have hle : x ≤ x * x := Nat.le_mul_self x
    omega
  have hp3 : p ∣ 3 := by
    have hmul : p ∣ (x + 1) * (x - 2) := Nat.dvd_mul_right_of_dvd hp1 (x - 2)
    rw [← hid] at hp2
    exact (Nat.dvd_add_right hmul).mp hp2
  have hp_eq3 : p = 3 := hp.eq_of_dvd_prime isPrime_three hp3
  subst hp_eq3
  have hmod : x % 3 = 1 := two_pow_even_mod3 m
  rcases hp1 with ⟨q, hq⟩
  omega

/-- Exact Soule threshold characterization for n = 2^(6m) + 2 (m >= 1):
    2^(6m) is a prime power <= n, and no k with 2^(6m) < k <= n is a prime power. -/
theorem largestPrimePower_two_pow_add_two {m : Nat} (hm : 1 ≤ m) :
    IsPrimePow (2 ^ (6 * m)) ∧
    ∀ k, 2 ^ (6 * m) < k → k ≤ 2 ^ (6 * m) + 2 → ¬ IsPrimePow k := by
  refine ⟨⟨2, 6 * m, isPrime_two, by omega, rfl⟩, fun k hgt hle => ?_⟩
  have hcases : k = 2 ^ (6 * m) + 1 ∨ k = 2 ^ (6 * m) + 2 := by omega
  rcases hcases with rfl | rfl
  · exact not_isPrimePow_two_pow_add_one hm
  · exact not_isPrimePow_two_pow_add_two (by omega)

/-! ## Section 4: General Base-p Valuation & Legendre-Kummer Identity -/

def vp (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if 2 ≤ p ∧ (n + 1) % p = 0 then
      1 + vp p ((n + 1) / p)
    else
      0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

def sumDigits (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if 2 ≤ p then
      (n + 1) % p + sumDigits p ((n + 1) / p)
    else
      0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

theorem vp_zero (p : Nat) : vp p 0 = 0 := by rw [vp]

theorem vp_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : vp p n = 0 := by
  cases n with
  | zero => rw [vp]
  | succ k =>
    rw [vp]
    have hmod : (k + 1) % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hp, hmod]

theorem vp_mul_self {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) : vp p (p * n) = 1 + vp p n := by
  have hpos : 0 < p * n := Nat.mul_pos (by omega) (by omega)
  cases h : p * n with
  | zero => omega
  | succ k =>
    rw [vp]
    have hmod : (k + 1) % p = 0 := by rw [← h]; exact Nat.mul_mod_right p n
    have hdiv : (k + 1) / p = n := by rw [← h]; exact Nat.mul_div_cancel_left n (by omega)
    simp only [hp, hmod, and_self, ite_true, hdiv]

theorem pow_dvd_iff_le_vp {p : Nat} (hp : IsPrime p) :
    ∀ {n k : Nat}, n ≠ 0 → (p ^ k ∣ n ↔ k ≤ vp p n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn
    cases k with
    | zero => simp
    | succ j =>
      constructor
      · intro hd
        have hpd : p ∣ n := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _) hd
        rcases hpd with ⟨q, rfl⟩
        have hq0 : q ≠ 0 := by intro h; subst h; simp at hn
        have hqlt : q < p * q := by
          have := hp.1
          calc q = 1 * q := by simp
            _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        rw [vp_mul_self hp.1 hq0]
        have hdq : p ^ j ∣ q := by
          rw [Nat.pow_succ, Nat.mul_comm (p ^ j) p] at hd
          exact (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hd
        have := (ih q hqlt hq0).mp hdq
        omega
      · intro hle
        by_cases hpd : p ∣ n
        · rcases hpd with ⟨q, rfl⟩
          have hq0 : q ≠ 0 := by intro h; subst h; simp at hn
          have hqlt : q < p * q := by
            have := hp.1
            calc q = 1 * q := by simp
              _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rw [vp_mul_self hp.1 hq0] at hle
          have hdq : p ^ j ∣ q := (ih q hqlt hq0).mpr (by omega)
          rw [Nat.pow_succ, Nat.mul_comm (p ^ j) p]
          exact Nat.mul_dvd_mul_left p hdq
        · rw [vp_of_not_dvd hp.1 hpd] at hle
          omega

theorem vp_mul {p : Nat} (hp : IsPrime p) :
    ∀ {a b : Nat}, a ≠ 0 → b ≠ 0 → vp p (a * b) = vp p a + vp p b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := by intro h; subst h; simp at ha
      have hqlt : q < p * q := by
        have := hp.1
        calc q = 1 * q := by simp
          _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [Nat.mul_assoc, vp_mul_self hp.1 (Nat.mul_ne_zero hq0 hb),
          vp_mul_self hp.1 hq0, ih q hqlt hq0 hb]
      omega
    · rw [vp_of_not_dvd hp.1 hpa, Nat.zero_add]
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hpb : p ∣ b
        · rcases hpb with ⟨r, rfl⟩
          have hr0 : r ≠ 0 := by intro h; subst h; simp at hb
          have hrlt : r < p * r := by
            have := hp.1
            calc r = 1 * r := by simp
              _ < p * r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have heq : a * (p * r) = p * (a * r) := by ac_rfl
          rw [heq, vp_mul_self hp.1 (Nat.mul_ne_zero ha hr0),
              vp_mul_self hp.1 hr0, ihb r hrlt hr0]
        · have hpab : ¬ (p ∣ a * b) := fun h => by
            rcases hp.dvd_mul h with h1 | h2
            · exact hpa h1
            · exact hpb h2
          rw [vp_of_not_dvd hp.1 hpab, vp_of_not_dvd hp.1 hpb]

theorem sumDigits_zero (p : Nat) : sumDigits p 0 = 0 := by rw [sumDigits]

theorem sumDigits_eq {p n : Nat} (hp : 2 ≤ p) (hn : n ≠ 0) :
    sumDigits p n = n % p + sumDigits p (n / p) := by
  cases n with
  | zero => contradiction
  | succ k => rw [sumDigits]; simp only [hp, ite_true]

theorem sumDigits_mul_add {p q r : Nat} (hp : 2 ≤ p) (hr : r < p) :
    sumDigits p (p * q + r) = r + sumDigits p q := by
  by_cases h0 : p * q + r = 0
  · have hq0 : q = 0 := by
      cases q with
      | zero => rfl
      | succ j =>
        have hpos : 0 < p * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos j)
        omega
    have hr0 : r = 0 := by omega
    subst hq0; subst hr0; simp [sumDigits_zero]
  · rw [sumDigits_eq hp h0]
    have hmod : (p * q + r) % p = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (p * q + r) / p = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [hmod, hdiv]

theorem sumDigits_lt {p n : Nat} (hp : 2 ≤ p) (hn : n < p) : sumDigits p n = n := by
  have := sumDigits_mul_add (p := p) (q := 0) (r := n) hp hn
  simpa [sumDigits_zero] using this

theorem sumDigits_pow {p : Nat} (hp : 2 ≤ p) : ∀ e, sumDigits p (p ^ e) = 1
  | 0 => by simpa using sumDigits_lt hp (by omega)
  | e + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm]
    have := sumDigits_mul_add (p := p) (q := p ^ e) (r := 0) hp (by omega)
    simpa [sumDigits_pow hp e] using this

/-- Core base-p carry step: (p-1)*vp(p, n+1) + sumDigits(p, n+1) = sumDigits(p, n) + 1. -/
theorem vp_succ_sumDigits {p : Nat} (hp : 2 ≤ p) :
    ∀ n, (p - 1) * vp p (n + 1) + sumDigits p (n + 1) = sumDigits p n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let q := n / p
    let r := n % p
    have hdiv : p * q + r = n := Nat.div_add_mod n p
    have hr : r < p := Nat.mod_lt n (by omega)
    by_cases hlast : r + 1 < p
    · have hnd : ¬ (p ∣ n + 1) := by
        intro hd
        have : (p * q + (r + 1)) % p = 0 := by
          have : p * q + (r + 1) = n + 1 := by omega
          rw [this]; exact Nat.mod_eq_zero_of_dvd hd
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlast] at this
        omega
      rw [vp_of_not_dvd hp hnd, Nat.mul_zero, Nat.zero_add]
      have hn1 : n + 1 = p * q + (r + 1) := by omega
      rw [hn1, sumDigits_mul_add hp hlast, ← hdiv, sumDigits_mul_add hp hr]
      omega
    · have hrp : r = p - 1 := by omega
      have hn1 : n + 1 = p * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hqlt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      rw [hn1, vp_mul_self hp (Nat.succ_ne_zero q)]
      have hsd1 : sumDigits p (p * (q + 1)) = sumDigits p (q + 1) := by
        have := sumDigits_mul_add (p := p) (q := q + 1) (r := 0) hp (by omega)
        simpa using this
      rw [hsd1, ← hdiv, hrp, sumDigits_mul_add hp (by omega)]
      have hih : (p - 1) * vp p (q + 1) + sumDigits p (q + 1) = sumDigits p q + 1 := ih q hqlt
      have hvp_eq : vp p q.succ = vp p (q + 1) := rfl
      rw [Nat.mul_add, Nat.mul_one]
      change (p - 1) + (p - 1) * vp p (q + 1) + sumDigits p (q + 1) = p - 1 + sumDigits p q + 1
      omega

/-- Exact Legendre identity for all primes p: (p-1) * v_p(n!) + s_p(n) = n. -/
theorem legendre_fact {p : Nat} (hp : IsPrime p) :
    ∀ n, (p - 1) * vp p (fact n) + sumDigits p n = n
  | 0 => by
    simp [fact, vp_of_not_dvd hp.1 (show ¬ (p ∣ 1) from fun h => hp.ne_one (Nat.dvd_one.mp h)), sumDigits_zero]
  | n + 1 => by
    have ih := legendre_fact hp n
    have hstep := vp_succ_sumDigits hp.1 n
    have hvm : vp p (fact (n + 1)) = vp p (n + 1) + vp p (fact n) := by
      simp only [fact]
      exact vp_mul hp (Nat.succ_ne_zero n) (Nat.ne_of_gt (fact_pos n))
    rw [hvm, Nat.mul_add]
    omega

/-- Exact Kummer valuation identity for all primes p and k <= n:
    (p-1) * v_p(C(n, k)) + s_p(n) = s_p(k) + s_p(n - k). -/
theorem kummer_choose {p : Nat} (hp : IsPrime p) {n k : Nat} (hkn : k ≤ n) :
    (p - 1) * vp p (choose n k) + sumDigits p n = sumDigits p k + sumDigits p (n - k) := by
  have hcm := choose_mul_fact n k hkn
  have h1 : vp p (choose n k * fact k * fact (n - k)) = vp p (fact n) := by rw [hcm]
  have hc0 : choose n k ≠ 0 := Nat.ne_of_gt (choose_pos hkn)
  have hfk0 : fact k ≠ 0 := Nat.ne_of_gt (fact_pos k)
  have hfnk0 : fact (n - k) ≠ 0 := Nat.ne_of_gt (fact_pos (n - k))
  rw [vp_mul hp (Nat.mul_ne_zero hc0 hfk0) hfnk0, vp_mul hp hc0 hfk0] at h1
  have l1 := legendre_fact hp n
  have l2 := legendre_fact hp k
  have l3 := legendre_fact hp (n - k)
  have hm : (p - 1) * (vp p (choose n k) + vp p (fact k) + vp p (fact (n - k))) =
            (p - 1) * vp p (fact n) := by rw [h1]
  rw [Nat.mul_add, Nat.mul_add] at hm
  omega

/-- For p = 2, Kummer's identity simplifies to v_2(C(n, k)) + s_2(n) = s_2(k) + s_2(n - k). -/
theorem kummer_choose_two {n k : Nat} (hkn : k ≤ n) :
    vp 2 (choose n k) + sumDigits 2 n = sumDigits 2 k + sumDigits 2 (n - k) := by
  have h := kummer_choose isPrime_two hkn
  simpa using h

/-! ## Section 5: Base-2 Popcount Structure & Universal Lower Bound 4n | gcd B_1(n) -/

theorem sumDigits2_pos {x : Nat} (hx : x ≠ 0) : 1 ≤ sumDigits 2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [sumDigits_eq (by omega) hx]
    by_cases hmod : x % 2 = 1
    · omega
    · have hdiv0 : x / 2 ≠ 0 := by omega
      have := ih (x / 2) (Nat.div_lt_self (by omega) (by omega)) hdiv0
      omega

theorem sumDigits2_eq_one_of_odd {x : Nat} (hodd : x % 2 = 1) (hs : sumDigits 2 x = 1) :
    x = 1 := by
  have hx0 : x ≠ 0 := by omega
  rw [sumDigits_eq (by omega) hx0, hodd] at hs
  have hdz : sumDigits 2 (x / 2) = 0 := by omega
  have hq0 : x / 2 = 0 := by
    by_cases h : x / 2 = 0
    · exact h
    · have := sumDigits2_pos h; omega
  omega

theorem sumDigits2_eq_one_iff_pow2 : ∀ x, sumDigits 2 x = 1 → ∃ a, x = 2 ^ a := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hs
    have hx0 : x ≠ 0 := by intro h; subst h; rw [sumDigits_zero] at hs; omega
    rw [sumDigits_eq (by omega) hx0] at hs
    by_cases hmod : x % 2 = 1
    · have h1 : x = 1 := sumDigits2_eq_one_of_odd hmod (by rw [sumDigits_eq (by omega) hx0]; exact hs)
      exact ⟨0, h1⟩
    · have hmod0 : x % 2 = 0 := by omega
      rw [hmod0, Nat.zero_add] at hs
      rcases ih (x / 2) (Nat.div_lt_self (by omega) (by omega)) hs with ⟨a, ha⟩
      refine ⟨a + 1, ?_⟩
      rw [Nat.pow_succ, ← ha]; omega

theorem sumDigits2_odd_ge_three {x : Nat} (hodd : x % 2 = 1) (h3 : 3 ≤ x) :
    2 ≤ sumDigits 2 x := by
  have hx0 : x ≠ 0 := by omega
  rw [sumDigits_eq (by omega) hx0, hodd]
  have hdiv0 : x / 2 ≠ 0 := by omega
  have := sumDigits2_pos hdiv0
  omega

theorem sumDigits2_odd_eq_two {x : Nat} (hodd : x % 2 = 1) (hs : sumDigits 2 x = 2) :
    ∃ a, 1 ≤ a ∧ x = 2 ^ a + 1 := by
  have hx0 : x ≠ 0 := by omega
  rw [sumDigits_eq (by omega) hx0, hodd] at hs
  have hq : sumDigits 2 (x / 2) = 1 := by omega
  rcases sumDigits2_eq_one_iff_pow2 (x / 2) hq with ⟨b, hb⟩
  refine ⟨b + 1, by omega, ?_⟩
  rw [Nat.pow_succ, ← hb]; omega

theorem two_pow_add_two_pow_eq {a b r : Nat} (h : 2 ^ a + 2 ^ b = 2 ^ r) :
    a = r - 1 ∧ b = r - 1 := by
  have hlt_contra : ∀ u v w, u < v → 2 ^ u + 2 ^ v ≠ 2 ^ w := by
    intro u v w huv heq
    have huw : u < w := by
      apply Classical.byContradiction; intro hge
      have h1 : 2 ^ w ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 0 < 2 ^ v := Nat.pow_pos (by omega)
      omega
    have hv' : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← Nat.pow_add]; congr 1; omega
    have hw' : 2 ^ w = 2 ^ u * 2 ^ (w - u) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hv', hw'] at heq
    have hmul : 2 ^ u * (1 + 2 ^ (v - u)) = 2 ^ u * 2 ^ (w - u) := by
      rw [Nat.mul_add, Nat.mul_one]; exact heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := u) (by omega)) hmul
    have hv_even : 2 ∣ 2 ^ (v - u) := by
      cases hv0 : v - u with | zero => omega | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hw_even : 2 ∣ 2 ^ (w - u) := by
      cases hw0 : w - u with | zero => omega | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases hv_even with ⟨cv, hcv⟩
    rcases hw_even with ⟨cw, hcw⟩
    omega
  by_cases hab : a < b
  · exact absurd h (hlt_contra a b r hab)
  · by_cases hba : b < a
    · rw [Nat.add_comm] at h
      exact absurd h (hlt_contra b a r hba)
    · have heq : a = b := by omega
      subst heq
      have h2 : 2 ^ (a + 1) = 2 ^ r := by rw [Nat.pow_succ]; omega
      have ha1 : a + 1 = r := by
        apply Classical.byContradiction; intro hne
        by_cases hlt : a + 1 < r
        · have : 2 ^ (a + 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) hlt; omega
        · have : 2 ^ r < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by omega) (by omega); omega
      omega

theorem pow2_split {a : Nat} (ha : 1 ≤ a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  have : 2 * 2 ^ (a - 1) = 2 ^ (1 + (a - 1)) := by rw [Nat.pow_add, Nat.pow_one]
  rw [this]; congr 1; omega

theorem sumDigits2_two_pow_add_two {r : Nat} (hr : 2 ≤ r) :
    sumDigits 2 (2 ^ r + 2) = 2 := by
  have h1 : 2 ^ r + 2 = 2 * (2 ^ (r - 1) + 1) := by
    have := pow2_split (a := r) (by omega); omega
  have h2 : 2 ^ (r - 1) + 1 = 2 * (2 ^ (r - 2)) + 1 := by
    have := pow2_split (a := r - 1) (by omega)
    have hsub : r - 1 - 1 = r - 2 := by omega
    rw [hsub] at this; omega
  rw [h1]
  have s1 := sumDigits_mul_add (p := 2) (q := 2 ^ (r - 1) + 1) (r := 0) (by omega) (by omega)
  simp only [Nat.add_zero, Nat.zero_add] at s1
  rw [s1, h2, sumDigits_mul_add (by omega) (by omega), sumDigits_pow (by omega)]

/-- Key 2-adic lower bound: for r >= 3 and ANY k in (2, 2^r) coprime to 2^r + 2,
    8 divides C(2^r + 2, k), and hence 2^(r+2) + 8 = 4*(2^r + 2) divides C(2^r + 2, k). -/
theorem four_mul_dvd_choose {r k : Nat} (hr : 3 ≤ r) (hklo : 2 < k) (hkhi : k < 2 ^ r)
    (hg : Nat.gcd (2 ^ r + 2) k = 1) :
    2 ^ (r + 2) + 8 ∣ choose (2 ^ r + 2) k := by
  let n := 2 ^ r + 2
  have hkn : k ≤ n := by omega
  have hndvd : n ∣ choose n k := dvd_choose_of_coprime (by omega) hkn hg
  have h2dvd_n : 2 ∣ n := by
    have : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), pow2_split (by omega)⟩
    exact Nat.dvd_add this (Nat.dvd_refl 2)
  have hk_odd : k % 2 = 1 := by
    by_cases h0 : k % 2 = 0
    · exfalso
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero h0
      have : 2 ∣ Nat.gcd n k := Nat.dvd_gcd h2dvd_n h2k
      rw [hg] at this; exact (by decide : ¬ (2 ∣ 1)) this
    · omega
  have hnk_odd : (n - k) % 2 = 1 := by
    rcases h2dvd_n with ⟨q, hq⟩; omega
  have hsk : 2 ≤ sumDigits 2 k := sumDigits2_odd_ge_three hk_odd (by omega)
  have hsnk : 2 ≤ sumDigits 2 (n - k) := sumDigits2_odd_ge_three hnk_odd (by omega)
  have hsn : sumDigits 2 n = 2 := sumDigits2_two_pow_add_two (by omega)
  have hkum := kummer_choose_two hkn
  have hv3 : 3 ≤ vp 2 (choose n k) := by
    by_cases hle : vp 2 (choose n k) ≤ 2
    · exfalso
      have hsk2 : sumDigits 2 k = 2 := by omega
      have hsnk2 : sumDigits 2 (n - k) = 2 := by omega
      rcases sumDigits2_odd_eq_two hk_odd hsk2 with ⟨a, ha1, hka⟩
      rcases sumDigits2_odd_eq_two hnk_odd hsnk2 with ⟨b, hb1, hnkb⟩
      have hsum : 2 ^ a + 2 ^ b = 2 ^ r := by omega
      rcases two_pow_add_two_pow_eq hsum with ⟨har, _⟩
      have h2k : 2 * k = n := by
        rw [hka, har]
        have := pow2_split (a := r) (by omega)
        show 2 * (2 ^ (r - 1) + 1) = 2 ^ r + 2; omega
      have hk_dvd_n : k ∣ n := ⟨2, by rw [Nat.mul_comm]; exact h2k.symm⟩
      have : k ∣ Nat.gcd n k := Nat.dvd_gcd hk_dvd_n (Nat.dvd_refl k)
      rw [hg] at this
      have := Nat.dvd_one.mp this
      omega
    · omega
  have h8 : 8 ∣ choose n k :=
    (pow_dvd_iff_le_vp isPrime_two (Nat.ne_of_gt (choose_pos hkn))).mpr hv3
  let m_odd := 2 ^ (r - 1) + 1
  have hn_eq : n = 2 * m_odd := by
    have := pow2_split (a := r) (by omega)
    show 2 ^ r + 2 = 2 * (2 ^ (r - 1) + 1); omega
  have hmodd_odd : m_odd % 2 = 1 := by
    have : 2 ∣ 2 ^ (r - 1) := ⟨2 ^ (r - 2), by
      have := pow2_split (a := r - 1) (by omega)
      have hsub : r - 1 - 1 = r - 2 := by omega
      rw [hsub] at this; exact this⟩
    rcases this with ⟨c, hc⟩; show (2 ^ (r - 1) + 1) % 2 = 1; omega
  have hg8 : Nat.gcd 8 m_odd = 1 := by
    have hg2 : Nat.gcd 2 m_odd = 1 := by
      rcases isPrime_two.gcd_eq_one_or_dvd (a := m_odd) with h1 | h2
      · exact h1
      · rcases h2 with ⟨c, hc⟩; omega
    have hpow := coprime_pow_right (a := m_odd) (b := 2) (by rw [Nat.gcd_comm]; exact hg2) 3
    rw [Nat.gcd_comm] at hpow
    exact hpow
  have hm_dvd : m_odd ∣ choose n k := by
    rcases hndvd with ⟨c, hc⟩
    exact ⟨2 * c, by rw [hc, hn_eq]; ac_rfl⟩
  have h8m : 8 * m_odd ∣ choose n k := by
    rcases h8 with ⟨c, hc⟩
    rw [hc] at hm_dvd
    have : m_odd ∣ c := dvd_of_gcd_one_mul (by rw [Nat.gcd_comm]; exact hg8) hm_dvd
    rcases this with ⟨d, rfl⟩
    exact ⟨d, by rw [hc]; ac_rfl⟩
  have htarget : 8 * m_odd = 2 ^ (r + 2) + 8 := by
    have : 8 * 2 ^ (r - 1) = 2 ^ (r + 2) := by
      have : 8 = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    show 8 * (2 ^ (r - 1) + 1) = 2 ^ (r + 2) + 8
    rw [Nat.mul_add, Nat.mul_one, this]
  rw [← htarget]
  exact h8m

/-! ## Section 6: Exact 2-adic Upper Bound via Witness k = 2^(r-2) + 1 -/

theorem sumDigits2_three : sumDigits 2 3 = 2 := by
  have h1 : (3 : Nat) = 2 * 1 + 1 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), sumDigits_lt (by omega) (by omega)]

theorem sumDigits2_witness_comp {r : Nat} (hr : 4 ≤ r) :
    sumDigits 2 (2 ^ (r - 1) + 2 ^ (r - 2) + 1) = 3 := by
  have ha : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have := pow2_split (a := r - 1) (by omega)
    have hsub : r - 1 - 1 = r - 2 := by omega
    rw [hsub] at this; exact this
  have hb : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by
    have := pow2_split (a := r - 2) (by omega)
    have hsub : r - 2 - 1 = r - 3 := by omega
    rw [hsub] at this; exact this
  have h1 : 2 ^ (r - 1) + 2 ^ (r - 2) + 1 = 2 * (2 ^ (r - 2) + 2 ^ (r - 3)) + 1 := by omega
  rw [h1, sumDigits_mul_add (by omega) (by omega)]
  have h2 : 2 ^ (r - 2) + 2 ^ (r - 3) = 2 ^ (r - 3) * 3 := by omega
  rw [h2]
  have hsd : ∀ t, sumDigits 2 (2 ^ t * 3) = 2 := by
    intro t
    induction t with
    | zero => simpa using sumDigits2_three
    | succ j ih =>
      have : 2 ^ (j + 1) * 3 = 2 * (2 ^ j * 3) + 0 := by rw [Nat.pow_succ]; ac_rfl
      rw [this, sumDigits_mul_add (by omega) (by omega), ih]
  rw [hsd (r - 3)]

theorem witness_v2_exact {r : Nat} (hr : 6 ≤ r) :
    let k := 2 ^ (r - 2) + 1
    2 < k ∧ k < 2 ^ r ∧ Nat.gcd (2 ^ r + 2) k = 1 ∧ ¬ (16 ∣ choose (2 ^ r + 2) k) := by
  intro k
  have hklo : 2 < k := by
    have : 2 ^ 2 ≤ 2 ^ (r - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    show 2 < 2 ^ (r - 2) + 1; omega
  have hkhi : k < 2 ^ r := by
    have h4 : 2 ^ r = 4 * 2 ^ (r - 2) := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (r - 2) := Nat.pow_pos (by omega)
    show 2 ^ (r - 2) + 1 < 2 ^ r; omega
  have hg : Nat.gcd (2 ^ r + 2) k = 1 := by
    have h4 : 4 * k = (2 ^ r + 2) + 2 := by
      have : 4 * 2 ^ (r - 2) = 2 ^ r := by
        have : 4 = 2 ^ 2 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      show 4 * (2 ^ (r - 2) + 1) = 2 ^ r + 2 + 2; omega
    have hd2 : Nat.gcd (2 ^ r + 2) k ∣ 2 := by
      have h1 : Nat.gcd (2 ^ r + 2) k ∣ 2 ^ r + 2 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 ^ r + 2) k ∣ 4 * k := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) 4
      rw [h4] at h2
      exact (Nat.dvd_add_right h1).mp h2
    have hk_odd : k % 2 = 1 := by
      have : 2 ∣ 2 ^ (r - 2) := ⟨2 ^ (r - 3), by
        have := pow2_split (a := r - 2) (by omega)
        have hsub : r - 2 - 1 = r - 3 := by omega
        rw [hsub] at this; exact this⟩
      rcases this with ⟨c, hc⟩; show (2 ^ (r - 2) + 1) % 2 = 1; omega
    rcases isPrime_two.2 _ hd2 with h1 | h2
    · exact h1
    · exfalso
      have : 2 ∣ k := by rw [← h2]; exact Nat.gcd_dvd_right _ _
      rcases this with ⟨c, hc⟩; omega
  have h16 : ¬ (16 ∣ choose (2 ^ r + 2) k) := by
    have hkn : k ≤ 2 ^ r + 2 := by omega
    have hkum := kummer_choose_two hkn
    have hsn : sumDigits 2 (2 ^ r + 2) = 2 := sumDigits2_two_pow_add_two (by omega)
    have hsk : sumDigits 2 k = 2 := by
      have hk2 : k = 2 * 2 ^ (r - 3) + 1 := by
        have := pow2_split (a := r - 2) (by omega)
        have hsub : r - 2 - 1 = r - 3 := by omega
        rw [hsub] at this
        show 2 ^ (r - 2) + 1 = 2 * 2 ^ (r - 3) + 1; omega
      rw [hk2, sumDigits_mul_add (by omega) (by omega), sumDigits_pow (by omega)]
    have hcomp : (2 ^ r + 2) - k = 2 ^ (r - 1) + 2 ^ (r - 2) + 1 := by
      have h4 : 2 ^ r = 4 * 2 ^ (r - 2) := by
        have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
        have := pow2_split (a := r - 1) (by omega)
        have hsub : r - 1 - 1 = r - 2 := by omega
        rw [hsub] at this; exact this
      show 2 ^ r + 2 - (2 ^ (r - 2) + 1) = 2 ^ (r - 1) + 2 ^ (r - 2) + 1; omega
    have hsnk : sumDigits 2 ((2 ^ r + 2) - k) = 3 := by
      rw [hcomp]; exact sumDigits2_witness_comp (by omega)
    have hv3 : vp 2 (choose (2 ^ r + 2) k) = 3 := by omega
    intro hdiv
    have hle : 4 ≤ vp 2 (choose (2 ^ r + 2) k) :=
      (pow_dvd_iff_le_vp isPrime_two (Nat.ne_of_gt (choose_pos hkn))).mp hdiv
    omega
  exact ⟨hklo, hkhi, hg, h16⟩

/-! ## Section 7: Complete Elimination of ALL Primes q >= 5 -/

theorem two_pow_6m_mod5 : ∀ m, 2 ^ (6 * m) % 5 = 1 ∨ 2 ^ (6 * m) % 5 = 4
  | 0 => Or.inl (by decide)
  | m + 1 => by
    have h : 2 ^ (6 * (m + 1)) = 2 ^ (6 * m) * 64 := by
      rw [Nat.mul_add, Nat.pow_add]
    rw [h, Nat.mul_mod]
    rcases two_pow_6m_mod5 m with h1 | h4
    · rw [h1]; exact Or.inr rfl
    · rw [h4]; exact Or.inl rfl

theorem five_not_dvd_two_pow_6m_add_two (m : Nat) : ¬ (5 ∣ 2 ^ (6 * m) + 2) := by
  intro hd
  have hmod : (2 ^ (6 * m) + 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases two_pow_6m_mod5 m with h1 | h4 <;> omega

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases h2 : d = 2
  · subst h2; exact absurd hd (by decide)
  · by_cases h3 : d = 3
    · subst h3; exact absurd hd (by decide)
    · by_cases h4 : d = 4
      · subst h4; exact absurd hd (by decide)
      · omega

theorem gcd_five_one {m : Nat} : Nat.gcd (2 ^ (6 * m) + 2) 5 = 1 := by
  rw [Nat.gcd_comm]
  rcases isPrime_five.gcd_eq_one_or_dvd (a := 2 ^ (6 * m) + 2) with h1 | h2
  · exact h1
  · exact absurd h2 (five_not_dvd_two_pow_6m_add_two m)

/-- Base-q digit sum drop for subtracting q^L when q^L <= n < q^(L+1). -/
theorem sumDigits_sub_top_pow {q n L : Nat} (hq : 2 ≤ q) (hlo : q ^ L ≤ n) (hhi : n < q ^ (L + 1)) :
    sumDigits q (n - q ^ L) + 1 = sumDigits q n := by
  induction L generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at hlo hhi ⊢
    rw [sumDigits_lt hq (show n - 1 < q by omega), sumDigits_lt hq hhi]
    omega
  | succ L ih =>
    have hq_pos : 0 < q := by omega
    have hql : q ^ (L + 1) = q * q ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_lo : q ^ L ≤ n / q := by
      have : q * q ^ L ≤ n := by omega
      exact (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [Nat.mul_comm]; exact this)
    have hdiv_hi : n / q < q ^ (L + 1) := by
      have : n < q ^ (L + 1) * q := by rw [← Nat.pow_succ]; exact hhi
      exact (Nat.div_lt_iff_lt_mul hq_pos).mpr this
    have hrem_eq : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have hsub_eq : n - q ^ (L + 1) = q * (n / q - q ^ L) + n % q := by
      rw [hql]
      have hmul : q * (n / q - q ^ L) = q * (n / q) - q * q ^ L := Nat.mul_sub_left_distrib _ _ _
      have hle' : q * q ^ L ≤ q * (n / q) := Nat.mul_le_mul_left q hdiv_lo
      omega
    have hrm : n % q < q := Nat.mod_lt n hq_pos
    rw [hsub_eq, sumDigits_mul_add hq hrm]
    conv => rhs; rw [hrem_eq, sumDigits_mul_add hq hrm]
    have hrec := ih hdiv_lo hdiv_hi
    omega

theorem pow_gt_self {q : Nat} (hq : 2 ≤ q) : ∀ k, k < q ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_gt_self hq k
    rw [Nat.pow_succ]
    have h1 : 2 * q ^ k ≤ q ^ k * q := by
      rw [Nat.mul_comm 2 (q ^ k)]
      exact Nat.mul_le_mul_left (q ^ k) hq
    have hpos : 1 ≤ q ^ k := Nat.pow_pos (by omega)
    omega

theorem exists_max_pow_aux {q n : Nat} (hq : 2 ≤ q) :
    ∀ k L, 1 ≤ L → q ^ L ≤ n → n < q ^ (L + k + 1) →
      ∃ M, 1 ≤ M ∧ q ^ M ≤ n ∧ n < q ^ (M + 1)
  | 0, L, hL1, hlo, hhi => ⟨L, hL1, hlo, by simpa using hhi⟩
  | k + 1, L, hL1, hlo, hhi => by
    by_cases hstep : n < q ^ (L + 1)
    · exact ⟨L, hL1, hlo, hstep⟩
    · have hlo' : q ^ (L + 1) ≤ n := by omega
      have hhi' : n < q ^ ((L + 1) + k + 1) := by
        have heq : (L + 1) + k + 1 = L + (k + 1) + 1 := by omega
        rw [heq]; exact hhi
      exact exists_max_pow_aux hq k (L + 1) (by omega) hlo' hhi'

theorem exists_max_pow {q n : Nat} (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ L, 1 ≤ L ∧ q ^ L ≤ n ∧ n < q ^ (L + 1) := by
  have hlt : n < q ^ (1 + n + 1) := by
    have h1 := pow_gt_self hq (n + 2)
    have heq : 1 + n + 1 = n + 2 := by omega
    rw [heq]; omega
  exact exists_max_pow_aux hq n 1 (by omega) (by simpa using hqn) hlt

/-- Prime elimination for q >= 5, q not dividing n: there exists a coprime band witness k
    such that q does not divide C(2^(6m) + 2, k). -/
theorem witness_prime_not_dvd {m q : Nat} (hm : 1 ≤ m) (hq : IsPrime q) (hq5 : 5 ≤ q)
    (hnd : ¬ (q ∣ 2 ^ (6 * m) + 2)) :
    ∃ k, 2 < k ∧ k < 2 ^ (6 * m) ∧ Nat.gcd (2 ^ (6 * m) + 2) k = 1 ∧
      ¬ (q ∣ choose (2 ^ (6 * m) + 2) k) := by
  let n := 2 ^ (6 * m) + 2
  by_cases hqn : q ≤ n
  · rcases exists_max_pow hq.1 hqn with ⟨L, hL1, hlo, hhi⟩
    have hklo : 2 < q ^ L := by
      have : q ^ 1 ≤ q ^ L := Nat.pow_le_pow_right (by have := hq.1; omega) hL1
      simp at this; omega
    have hne_n : q ^ L ≠ n := fun h => hnd ⟨q ^ (L - 1), by
      have : q * q ^ (L - 1) = q ^ L := by
        cases L with | zero => omega | succ j => rw [Nat.pow_succ, Nat.mul_comm]; simp
      show n = q * q ^ (L - 1); rw [this]; exact h.symm⟩
    have hne_n1 : q ^ L ≠ 2 ^ (6 * m) + 1 := fun h =>
      not_isPrimePow_two_pow_add_one hm ⟨q, L, hq, hL1, h.symm⟩
    have hne_n2 : q ^ L ≠ 2 ^ (6 * m) := by
      intro h
      have h2dvd : 2 ∣ q ^ L := by
        rw [h]
        exact ⟨2 ^ (6 * m - 1), pow2_split (by omega)⟩
      have h2q : 2 ∣ q := isPrime_two.dvd_pow h2dvd
      have := isPrime_two.eq_of_dvd_prime hq h2q
      omega
    have hkhi : q ^ L < 2 ^ (6 * m) := by
      have hlo' : q ^ L ≤ 2 ^ (6 * m) + 2 := hlo
      omega
    have hg : Nat.gcd n (q ^ L) = 1 := by
      have hg1 : Nat.gcd n q = 1 := by
        rw [Nat.gcd_comm]
        rcases hq.gcd_eq_one_or_dvd (a := n) with h1 | h2
        · exact h1
        · exact absurd h2 hnd
      exact coprime_pow_right hg1 L
    have hnd_choose : ¬ (q ∣ choose n (q ^ L)) := by
      have hkum := kummer_choose hq hlo
      have hsk : sumDigits q (q ^ L) = 1 := sumDigits_pow hq.1 L
      have hsub := sumDigits_sub_top_pow hq.1 hlo hhi
      have hmul0 : (q - 1) * vp q (choose n (q ^ L)) = 0 := by omega
      have hvp0 : vp q (choose n (q ^ L)) = 0 := by
        rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2
        · omega
        · exact h2
      intro hdiv
      have hle : 1 ≤ vp q (choose n (q ^ L)) :=
        (pow_dvd_iff_le_vp hq (Nat.ne_of_gt (choose_pos hlo))).mp (by simpa using hdiv)
      omega
    exact ⟨q ^ L, hklo, hkhi, hg, hnd_choose⟩
  · have h5lt : 5 < 2 ^ (6 * m) := by
      have : 2 ^ 6 ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnd_choose : ¬ (q ∣ choose n 5) := by
      have h5le : 5 ≤ n := by show 5 ≤ 2 ^ (6 * m) + 2; omega
      have hkum := kummer_choose hq h5le
      rw [sumDigits_lt hq.1 (by omega), sumDigits_lt hq.1 (by omega), sumDigits_lt hq.1 (by omega)] at hkum
      have hmul0 : (q - 1) * vp q (choose n 5) = 0 := by omega
      have hvp0 : vp q (choose n 5) = 0 := by
        rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2
        · omega
        · exact h2
      intro hdiv
      have hle : 1 ≤ vp q (choose n 5) :=
        (pow_dvd_iff_le_vp hq (Nat.ne_of_gt (choose_pos h5le))).mp (by simpa using hdiv)
      omega
    exact ⟨5, by omega, h5lt, gcd_five_one, hnd_choose⟩

/-- Prime elimination for q >= 5, q dividing n: since 5 does not divide n, q >= 7,
    and witness k = 5 satisfies ¬ (q * n ∣ choose n 5). -/
theorem witness_prime_dvd {m q : Nat} (hm : 1 ≤ m) (hq : IsPrime q) (hq5 : 5 ≤ q)
    (hd : q ∣ 2 ^ (6 * m) + 2) :
    ¬ (q * (2 ^ (6 * m) + 2) ∣ choose (2 ^ (6 * m) + 2) 5) := by
  let n := 2 ^ (6 * m) + 2
  have hd_n : q ∣ n := hd
  have hne5 : q ≠ 5 := fun h => by subst h; exact five_not_dvd_two_pow_6m_add_two m hd
  have hne6 : q ≠ 6 := fun h => by
    subst h
    have : 2 ∣ 6 := by decide
    rcases hq.2 2 this with h1 | h2 <;> omega
  have hq7 : 7 ≤ q := by omega
  have hn5 : 5 ≤ n := by
    have : 2 ^ 6 ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    show 5 ≤ 2 ^ (6 * m) + 2; omega
  intro hqn_dvd
  have h120 := choose_five_mul_120 hn5
  have hd_prod : q * n ∣ n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    rw [← h120]
    exact Nat.dvd_mul_left_of_dvd hqn_dvd 120
  have hd_rest : q ∣ (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    have hre : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) =
               n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by ac_rfl
    have hre2 : q * n = n * q := Nat.mul_comm q n
    rw [hre, hre2] at hd_prod
    exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hd_prod
  have hnot_sub : ∀ c, 1 ≤ c → c ≤ 4 → ¬ (q ∣ n - c) := by
    intro c hc1 hc4 hqnc
    have hqc : q ∣ c := by
      have heq : (n - c) + c = n := by omega
      have hdn' : q ∣ (n - c) + c := by rw [heq]; exact hd_n
      exact (Nat.dvd_add_right hqnc).mp hdn'
    have := Nat.le_of_dvd (by omega) hqc
    omega
  rcases hq.dvd_mul hd_rest with h123 | h4
  · rcases hq.dvd_mul h123 with h12 | h3
    · rcases hq.dvd_mul h12 with h1 | h2
      · exact hnot_sub 1 (by omega) (by omega) h1
      · exact hnot_sub 2 (by omega) (by omega) h2
    · exact hnot_sub 3 (by omega) (by omega) h3
  · exact hnot_sub 4 (by omega) (by omega) h4

/-! ## Section 8: Definition of `gcdBand` and Grand Reduction Theorem -/

def gcdBandAux (n b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := gcdBandAux n b k
    if b < k ∧ Nat.gcd n k = 1 then Nat.gcd (choose n k) rest else rest

/-- `gcdBand n b` is the exact gcd of all C(n, k) with b < k < n - b and gcd(n, k) = 1. -/
def gcdBand (n b : Nat) : Nat :=
  gcdBandAux n b (n - b)

theorem dvd_gcdBandAux_iff {n b d : Nat} :
    ∀ lim, d ∣ gcdBandAux n b lim ↔ ∀ k, b < k → k < lim → Nat.gcd n k = 1 → d ∣ choose n k
  | 0 => by simp [gcdBandAux]
  | lim + 1 => by
    have ih := dvd_gcdBandAux_iff (n := n) (b := b) (d := d) lim
    simp only [gcdBandAux]
    split
    · rename_i hcond
      rw [Nat.dvd_gcd_iff, ih]
      constructor
      · intro ⟨h1, h2⟩ k hk1 hk2 hg
        by_cases hkl : k = lim
        · subst hkl; exact h1
        · exact h2 k hk1 (by omega) hg
      · intro hall
        exact ⟨hall lim hcond.1 (by omega) hcond.2, fun k hk1 hk2 hg => hall k hk1 (by omega) hg⟩
    · rename_i hcond
      rw [ih]
      constructor
      · intro h2 k hk1 hk2 hg
        by_cases hkl : k = lim
        · subst hkl; exact absurd ⟨hk1, hg⟩ hcond
        · exact h2 k hk1 (by omega) hg
      · intro hall k hk1 hk2 hg
        exact hall k hk1 (by omega) hg

theorem dvd_gcdBand_iff {n b d : Nat} :
    d ∣ gcdBand n b ↔ ∀ k, b < k → k < n - b → Nat.gcd n k = 1 → d ∣ choose n k :=
  dvd_gcdBandAux_iff (n - b)

theorem gcdBand_dvd_choose {n b k : Nat} (hlo : b < k) (hhi : k < n - b)
    (hg : Nat.gcd n k = 1) :
    gcdBand n b ∣ choose n k :=
  (dvd_gcdBand_iff.mp (Nat.dvd_refl _)) k hlo hhi hg

theorem eq_pow_three_of_no_other_prime :
    ∀ M, 1 ≤ M → ¬ (2 ∣ M) → (∀ q, IsPrime q → 5 ≤ q → ¬ (q ∣ M)) → ∃ c, M = 3 ^ c := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1 h2 hge5
    by_cases h1 : M = 1
    · exact ⟨0, h1⟩
    · rcases exists_prime_dvd (n := M) (by omega) with ⟨p, hp, hpM⟩
      have hp3 : p = 3 := by
        by_cases hp2 : p = 2
        · subst hp2; exact absurd hpM h2
        · by_cases hp4 : p = 4
          · subst hp4; rcases hp.2 2 (by decide) with h | h <;> omega
          · by_cases hp5 : 5 ≤ p
            · exact absurd hpM (hge5 p hp hp5)
            · have := hp.1; omega
      subst hp3
      rcases hpM with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by omega
      have hqlt : q < 3 * q := by omega
      have h2q : ¬ (2 ∣ q) := fun h => h2 (Nat.dvd_mul_left_of_dvd h 3)
      have hge5q : ∀ r, IsPrime r → 5 ≤ r → ¬ (r ∣ q) := fun r hr hr5 h =>
        hge5 r hr hr5 (Nat.dvd_mul_left_of_dvd h 3)
      rcases ih q hqlt hq1 h2q hge5q with ⟨c, rfl⟩
      exact ⟨c + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩

/--
  **GRAND THEOREM (Sharp Universal Reduction of Chung's Conjecture 3, arXiv:2612.11603):**
  For EVERY positive multiple `r` of `6`, writing `n = 2^r + 2`:
    1. `2^r` is the largest prime power `≤ n`, so the Soulé threshold is `b(n) = 2`.
    2. `gcd B_1(2^r + 2) = (2^(r+2) + 8) * 3^c` for some `c : Nat`.
    3. `gcd B_1(2^r + 2) = 2^(r+2) + 8` holds IF AND ONLY IF there exists a coprime
       index `k ∈ (2, 2^r)` such that `9 ∤ C(2^r + 2, k)`.
-/
theorem chung_conj3_reduction_to_prime_three {r : Nat} (hr : 0 < r) (h6 : r % 6 = 0) :
    (IsPrimePow (2 ^ r) ∧ ∀ t, 2 ^ r < t → t ≤ 2 ^ r + 2 → ¬ IsPrimePow t) ∧
    (∃ c : Nat, gcdBand (2 ^ r + 2) 2 = (2 ^ (r + 2) + 8) * 3 ^ c) ∧
    (gcdBand (2 ^ r + 2) 2 = 2 ^ (r + 2) + 8 ↔
      ∃ k, 2 < k ∧ k < 2 ^ r ∧ Nat.gcd (2 ^ r + 2) k = 1 ∧ ¬ (9 ∣ choose (2 ^ r + 2) k)) := by
  have hm_eq : r = 6 * (r / 6) := by omega
  generalize hdiv : r / 6 = m at hm_eq
  subst hm_eq
  have hm : 1 ≤ m := by omega
  have hr6 : 6 ≤ 6 * m := by omega
  let n := 2 ^ (6 * m) + 2
  let base := 2 ^ (6 * m + 2) + 8
  have hbase_eq : base = 4 * n := by
    have hpow : 2 ^ (6 * m + 2) = 4 * 2 ^ (6 * m) := by
      rw [Nat.pow_add]; have h4 : 2 ^ 2 = 4 := rfl; rw [h4, Nat.mul_comm]
    show 2 ^ (6 * m + 2) + 8 = 4 * (2 ^ (6 * m) + 2); omega
  have hsub2 : n - 2 = 2 ^ (6 * m) := Nat.add_sub_cancel (2 ^ (6 * m)) 2
  have hpp := largestPrimePower_two_pow_add_two hm
  have hlb : base ∣ gcdBand n 2 := by
    apply dvd_gcdBand_iff.mpr
    intro k hlo hhi hg
    rw [hsub2] at hhi
    exact four_mul_dvd_choose (by omega) hlo hhi hg
  rcases hlb with ⟨M, hM⟩
  have h5lt : 5 < 2 ^ (6 * m) := by
    have : 2 ^ 6 ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h64 : (64 : Nat) = 2 ^ 6 := rfl
    omega
  have hgbd5 : gcdBand n 2 ∣ choose n 5 :=
    gcdBand_dvd_choose (by omega) (by rw [hsub2]; exact h5lt) gcd_five_one
  have hgb_pos : 0 < gcdBand n 2 :=
    Nat.pos_of_dvd_of_pos hgbd5 (choose_pos (by show 5 ≤ 2 ^ (6 * m) + 2; omega))
  have hM1 : 1 ≤ M := by
    by_cases h0 : M = 0
    · subst h0; rw [Nat.mul_zero] at hM; omega
    · omega
  have hnot2 : ¬ (2 ∣ M) := by
    intro h2M
    rcases witness_v2_exact hr6 with ⟨hklo, hkhi, hkg, hk16⟩
    have hgbd_k : gcdBand n 2 ∣ choose n (2 ^ (6 * m - 2) + 1) :=
      gcdBand_dvd_choose hklo (by rw [hsub2]; exact hkhi) hkg
    have h8base : 8 ∣ base := by
      have : 8 ∣ 2 ^ (6 * m + 2) := by
        have : 2 ^ (6 * m + 2) = 8 * 2 ^ (6 * m - 1) := by
          have : 8 = 2 ^ 3 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
        exact ⟨2 ^ (6 * m - 1), this⟩
      exact Nat.dvd_add this (Nat.dvd_refl 8)
    have h16_gb : 16 ∣ gcdBand n 2 := by
      rw [hM]
      rcases h8base with ⟨a, ha⟩
      rcases h2M with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ac_rfl⟩
    exact hk16 (Nat.dvd_trans h16_gb hgbd_k)
  have hnot_ge5 : ∀ q, IsPrime q → 5 ≤ q → ¬ (q ∣ M) := by
    intro q hq hq5 hqM
    by_cases hqn : q ∣ n
    · have hqn_gb : q * n ∣ gcdBand n 2 := by
        rw [hM, hbase_eq]
        rcases hqM with ⟨t, rfl⟩
        exact ⟨4 * t, by ac_rfl⟩
      exact witness_prime_dvd hm hq hq5 hqn (Nat.dvd_trans hqn_gb hgbd5)
    · rcases witness_prime_not_dvd hm hq hq5 hqn with ⟨k, hklo, hkhi, hkg, hknd⟩
      have hgbd_k : gcdBand n 2 ∣ choose n k :=
        gcdBand_dvd_choose hklo (by rw [hsub2]; exact hkhi) hkg
      have hq_gb : q ∣ gcdBand n 2 := by
        rw [hM]; exact Nat.dvd_mul_left_of_dvd hqM base
      exact hknd (Nat.dvd_trans hq_gb hgbd_k)
  rcases eq_pow_three_of_no_other_prime M hM1 hnot2 hnot_ge5 with ⟨c, rfl⟩
  have hmod9 : 2 ^ (6 * m) % 9 = 1 := two_pow_6m_mod9 m
  have h3_base : 3 ∣ base := by
    have : 3 ∣ n := by show 3 ∣ 2 ^ (6 * m) + 2; omega
    rw [hbase_eq]; exact Nat.dvd_mul_left_of_dvd this 4
  have hnot9_base : ¬ (9 ∣ base) := by
    intro h9
    have hmod : base % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
    have : base % 9 = (4 * (2 ^ (6 * m) + 2)) % 9 := by rw [hbase_eq]
    omega
  refine ⟨hpp, ⟨c, hM⟩, ?_⟩
  constructor
  · intro heq
    apply Classical.byContradiction
    intro hno
    have h9gb : 9 ∣ gcdBand n 2 := by
      apply dvd_gcdBand_iff.mpr
      intro k hklo hkhi hkg
      rw [hsub2] at hkhi
      apply Classical.byContradiction
      intro hnd9
      exact hno ⟨k, hklo, hkhi, hkg, hnd9⟩
    rw [heq] at h9gb
    exact hnot9_base h9gb
  · rintro ⟨k, hklo, hkhi, hkg, hknd9⟩
    cases c with
    | zero => simpa using hM
    | succ j =>
      exfalso
      have h9gb : 9 ∣ gcdBand n 2 := by
        rw [hM, Nat.pow_succ]
        rcases h3_base with ⟨a, ha⟩
        have h933 : (9 : Nat) = 3 * 3 := rfl
        exact ⟨a * 3 ^ j, by rw [ha, h933]; ac_rfl⟩
      have hgbd_k : gcdBand n 2 ∣ choose n k :=
        gcdBand_dvd_choose hklo (by rw [hsub2]; exact hkhi) hkg
      exact hknd9 (Nat.dvd_trans h9gb hgbd_k)

/-! ## Section 9: Verified Exact Instantiation at r = 6 (n = 66) -/

theorem sumDigits3_66 : sumDigits 3 66 = 4 := by
  have h1 : (66 : Nat) = 3 * 22 + 0 := rfl
  have h2 : (22 : Nat) = 3 * 7 + 1 := rfl
  have h3 : (7 : Nat) = 3 * 2 + 1 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega),
      h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega),
      sumDigits_lt (by omega) (by omega)]

theorem sumDigits3_29 : sumDigits 3 29 = 3 := by
  have h1 : (29 : Nat) = 3 * 9 + 2 := rfl
  have h2 : (9 : Nat) = 3 * 3 + 0 := rfl
  have h3 : (3 : Nat) = 3 * 1 + 0 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega),
      h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega),
      sumDigits_lt (by omega) (by omega)]

theorem sumDigits3_37 : sumDigits 3 37 = 3 := by
  have h1 : (37 : Nat) = 3 * 12 + 1 := rfl
  have h2 : (12 : Nat) = 3 * 4 + 0 := rfl
  have h3 : (4 : Nat) = 3 * 1 + 1 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega),
      h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega),
      sumDigits_lt (by omega) (by omega)]

theorem chung_conj3_r6 : gcdBand (2 ^ 6 + 2) 2 = 2 ^ (6 + 2) + 8 := by
  have h := (chung_conj3_reduction_to_prime_three (r := 6) (by decide) (by decide)).2.2
  apply h.mpr
  refine ⟨29, by decide, by decide, by decide, ?_⟩
  have hkum := kummer_choose isPrime_three (n := 66) (k := 29) (by decide)
  have hvp1 : vp 3 (choose 66 29) = 1 := by
    change 2 * vp 3 (choose 66 29) + sumDigits 3 66 = sumDigits 3 29 + sumDigits 3 37 at hkum
    rw [sumDigits3_66, sumDigits3_29, sumDigits3_37] at hkum
    omega
  intro h9
  have hle : 2 ≤ vp 3 (choose 66 29) :=
    (pow_dvd_iff_le_vp isPrime_three (Nat.ne_of_gt (choose_pos (by decide)))).mp h9
  omega

theorem sumDigits3_4098 : sumDigits 3 4098 = 10 := by
  have h1 : (4098 : Nat) = 3 * 1366 + 0 := rfl
  have h2 : (1366 : Nat) = 3 * 455 + 1 := rfl
  have h3 : (455 : Nat) = 3 * 151 + 2 := rfl
  have h4 : (151 : Nat) = 3 * 50 + 1 := rfl
  have h5 : (50 : Nat) = 3 * 16 + 2 := rfl
  have h6 : (16 : Nat) = 3 * 5 + 1 := rfl
  have h7 : (5 : Nat) = 3 * 1 + 2 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega), h4, sumDigits_mul_add (by omega) (by omega),
      h5, sumDigits_mul_add (by omega) (by omega), h6, sumDigits_mul_add (by omega) (by omega),
      h7, sumDigits_mul_add (by omega) (by omega), sumDigits_lt (by omega) (by omega)]

theorem sumDigits3_11 : sumDigits 3 11 = 3 := by
  have h1 : (11 : Nat) = 3 * 3 + 2 := rfl
  have h2 : (3 : Nat) = 3 * 1 + 0 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), h2, sumDigits_mul_add (by omega) (by omega),
      sumDigits_lt (by omega) (by omega)]

theorem sumDigits3_4087 : sumDigits 3 4087 = 9 := by
  have h1 : (4087 : Nat) = 3 * 1362 + 1 := rfl
  have h2 : (1362 : Nat) = 3 * 454 + 0 := rfl
  have h3 : (454 : Nat) = 3 * 151 + 1 := rfl
  have h4 : (151 : Nat) = 3 * 50 + 1 := rfl
  have h5 : (50 : Nat) = 3 * 16 + 2 := rfl
  have h6 : (16 : Nat) = 3 * 5 + 1 := rfl
  have h7 : (5 : Nat) = 3 * 1 + 2 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega), h4, sumDigits_mul_add (by omega) (by omega),
      h5, sumDigits_mul_add (by omega) (by omega), h6, sumDigits_mul_add (by omega) (by omega),
      h7, sumDigits_mul_add (by omega) (by omega), sumDigits_lt (by omega) (by omega)]

theorem gcd_eq_one_of_bezout {a b u v : Nat} (h : u * a = v * b + 1) : Nat.gcd a b = 1 := by
  have hd : Nat.gcd a b ∣ 1 := by
    have h1 : Nat.gcd a b ∣ u * a := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left a b) u
    have h2 : Nat.gcd a b ∣ v * b := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a b) v
    rw [h] at h1
    exact (Nat.dvd_add_right h2).mp h1
  exact Nat.dvd_one.mp hd

/-- Exact instantiation at r = 12 (n = 4098): gcd B_1(4098) = 16392 = 2^14 + 8 (witness k = 11). -/
theorem chung_conj3_r12 : gcdBand (2 ^ 12 + 2) 2 = 2 ^ (12 + 2) + 8 := by
  have h := (chung_conj3_reduction_to_prime_three (r := 12) (by omega) (by omega)).2.2
  apply h.mpr
  have hpow : 2 ^ 12 = 4096 := rfl
  have hn : 2 ^ 12 + 2 = 4098 := rfl
  refine ⟨11, by omega, by rw [hpow]; omega, ?_, ?_⟩
  · rw [hn]; exact gcd_eq_one_of_bezout (u := 2) (v := 745) (by omega)
  · rw [hn]
    have hkum := kummer_choose isPrime_three (n := 4098) (k := 11) (by omega)
    have hsub : (4098 : Nat) - 11 = 4087 := rfl
    rw [hsub, sumDigits3_4098, sumDigits3_11, sumDigits3_4087] at hkum
    have hvp1 : vp 3 (choose 4098 11) = 1 := by omega
    intro h9
    have hle : 2 ≤ vp 3 (choose 4098 11) :=
      (pow_dvd_iff_le_vp isPrime_three (Nat.ne_of_gt (choose_pos (by omega)))).mp h9
    omega

theorem sumDigits3_262146 : sumDigits 3 262146 = 12 := by
  have h1 : (262146 : Nat) = 3 * 87382 + 0 := rfl
  have h2 : (87382 : Nat) = 3 * 29127 + 1 := rfl
  have h3 : (29127 : Nat) = 3 * 9709 + 0 := rfl
  have h4 : (9709 : Nat) = 3 * 3236 + 1 := rfl
  have h5 : (3236 : Nat) = 3 * 1078 + 2 := rfl
  have h6 : (1078 : Nat) = 3 * 359 + 1 := rfl
  have h7 : (359 : Nat) = 3 * 119 + 2 := rfl
  have h8 : (119 : Nat) = 3 * 39 + 2 := rfl
  have h9 : (39 : Nat) = 3 * 13 + 0 := rfl
  have h10 : (13 : Nat) = 3 * 4 + 1 := rfl
  have h11 : (4 : Nat) = 3 * 1 + 1 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega), h4, sumDigits_mul_add (by omega) (by omega),
      h5, sumDigits_mul_add (by omega) (by omega), h6, sumDigits_mul_add (by omega) (by omega),
      h7, sumDigits_mul_add (by omega) (by omega), h8, sumDigits_mul_add (by omega) (by omega),
      h9, sumDigits_mul_add (by omega) (by omega), h10, sumDigits_mul_add (by omega) (by omega),
      h11, sumDigits_mul_add (by omega) (by omega), sumDigits_lt (by omega) (by omega)]

theorem sumDigits3_262117 : sumDigits 3 262117 = 11 := by
  have h1 : (262117 : Nat) = 3 * 87372 + 1 := rfl
  have h2 : (87372 : Nat) = 3 * 29124 + 0 := rfl
  have h3 : (29124 : Nat) = 3 * 9708 + 0 := rfl
  have h4 : (9708 : Nat) = 3 * 3236 + 0 := rfl
  have h5 : (3236 : Nat) = 3 * 1078 + 2 := rfl
  have h6 : (1078 : Nat) = 3 * 359 + 1 := rfl
  have h7 : (359 : Nat) = 3 * 119 + 2 := rfl
  have h8 : (119 : Nat) = 3 * 39 + 2 := rfl
  have h9 : (39 : Nat) = 3 * 13 + 0 := rfl
  have h10 : (13 : Nat) = 3 * 4 + 1 := rfl
  have h11 : (4 : Nat) = 3 * 1 + 1 := rfl
  rw [h1, sumDigits_mul_add (by omega) (by omega), h2, sumDigits_mul_add (by omega) (by omega),
      h3, sumDigits_mul_add (by omega) (by omega), h4, sumDigits_mul_add (by omega) (by omega),
      h5, sumDigits_mul_add (by omega) (by omega), h6, sumDigits_mul_add (by omega) (by omega),
      h7, sumDigits_mul_add (by omega) (by omega), h8, sumDigits_mul_add (by omega) (by omega),
      h9, sumDigits_mul_add (by omega) (by omega), h10, sumDigits_mul_add (by omega) (by omega),
      h11, sumDigits_mul_add (by omega) (by omega), sumDigits_lt (by omega) (by omega)]

/-- Exact instantiation at r = 18 (n = 262146): gcd B_1(262146) = 1048584 = 2^20 + 8 (witness k = 29). -/
theorem chung_conj3_r18 : gcdBand (2 ^ 18 + 2) 2 = 2 ^ (18 + 2) + 8 := by
  have h := (chung_conj3_reduction_to_prime_three (r := 18) (by omega) (by omega)).2.2
  apply h.mpr
  have hpow : 2 ^ 18 = 262144 := rfl
  have hn : 2 ^ 18 + 2 = 262146 := rfl
  refine ⟨29, by omega, by rw [hpow]; omega, ?_, ?_⟩
  · rw [hn]; exact gcd_eq_one_of_bezout (u := 2) (v := 18079) (by omega)
  · rw [hn]
    have hkum := kummer_choose isPrime_three (n := 262146) (k := 29) (by omega)
    have hsub : (262146 : Nat) - 29 = 262117 := rfl
    rw [hsub, sumDigits3_262146, sumDigits3_29, sumDigits3_262117] at hkum
    have hvp1 : vp 3 (choose 262146 29) = 1 := by omega
    intro h9
    have hle : 2 ≤ vp 3 (choose 262146 29) :=
      (pow_dvd_iff_le_vp isPrime_three (Nat.ne_of_gt (choose_pos (by omega)))).mp h9
    omega

end CentralBinomialGcdReduction

#print axioms CentralBinomialGcdReduction.chung_conj3_reduction_to_prime_three
#print axioms CentralBinomialGcdReduction.chung_conj3_r6
#print axioms CentralBinomialGcdReduction.chung_conj3_r12
#print axioms CentralBinomialGcdReduction.chung_conj3_r18
