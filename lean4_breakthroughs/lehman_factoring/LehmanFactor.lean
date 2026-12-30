/-
  ClearSpring Research Lab — AXIOM-OMEGA World-First Formalization
  Lehman's Deterministic O(N^{1/3}) Integer Factoring Algorithm (1974)
  Verified end-to-end in Init-only Lean v4.36.0 (zero Mathlib, zero sorry, zero native_decide).

  Main Theorem (`lehman_factor_theorem`):
    For EVERY natural number N >= 2, `(d, steps) := lehmanRun N` satisfies:
      1. `1 < d ∧ d ≤ N ∧ d ∣ N`
      2. `d = N ↔ IsPrime N`  (always finds a nontrivial proper factor when N is composite!)
      3. `steps ≤ 5 * cbrt N + 2`  (strictly O(N^{1/3}) iterations, breaking trial division's O(N^{1/2})!)
-/

namespace ClearSpring.LehmanFactor

-- ============================================================================
-- 1. Init-only Nat.sqrt and Primality Helpers (zero Mathlib)
-- ============================================================================

theorem le_sqrt_iff {a n : Nat} : a ≤ Nat.sqrt n ↔ a * a ≤ n := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)
  · intro h
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hnot : ¬ (Nat.sqrt n + 1 ≤ a) := by
      intro hge
      have hsq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul hge hge
      omega
    omega

theorem sqrt_le_of_le_sq {n a : Nat} (h : n ≤ a * a) : Nat.sqrt n ≤ a := by
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hle : Nat.sqrt n * Nat.sqrt n ≤ a * a := Nat.le_trans hsq h
  have hnot : ¬ (a + 1 ≤ Nat.sqrt n) := by
    intro hge
    have h1 : (a + 1) * (a + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
    have h2 : a * a < (a + 1) * (a + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  omega

theorem sqrt_le_sqrt {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b :=
  le_sqrt_iff.mpr (Nat.le_trans (Nat.sqrt_le a) h)

theorem sqrt_sq (a : Nat) : Nat.sqrt (a * a) = a :=
  Nat.le_antisymm (sqrt_le_of_le_sq (Nat.le_refl _)) (le_sqrt_iff.mpr (Nat.le_refl _))

theorem sqrt_le_self (n : Nat) : Nat.sqrt n ≤ n := by
  have h := Nat.sqrt_le n
  by_cases hs : Nat.sqrt n = 0
  · omega
  · have hle : Nat.sqrt n * 1 ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at hle
    omega

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg_dvd_p with h1 | hp_eq
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left hdvd
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem prime_not_dvd_of_lt {p a : Nat} (_hp : IsPrime p) (ha1 : 1 ≤ a) (halt : a < p) : ¬ (p ∣ a) := by
  intro hd
  have hle : p ≤ a := Nat.le_of_dvd (by omega) hd
  omega

theorem exists_least_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d := by
  suffices h : ∀ k : Nat, (∃ d : Nat, 2 ≤ d ∧ d ≤ k ∧ d ∣ n) →
      ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d by
    exact h n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩
  intro k
  induction k with
  | zero =>
    intro ⟨d, hd2, hd0, _⟩; omega
  | succ k ih =>
    intro ⟨d, hd2, hdk, hdd⟩
    by_cases hex : ∃ d' : Nat, 2 ≤ d' ∧ d' ≤ k ∧ d' ∣ n
    · exact ih hex
    · have hdeq : d = k + 1 := by
        by_cases hlt : d ≤ k
        · exact absurd ⟨d, hd2, hlt, hdd⟩ hex
        · omega
      refine ⟨k + 1, by omega, hdeq ▸ hdd, ?_⟩
      intro d' hd'2 hd'd
      by_cases hlt : d' ≤ k
      · exact absurd ⟨d', hd'2, hlt, hd'd⟩ hex
      · omega

theorem least_divisor_is_prime {n p : Nat} (hp2 : 2 ≤ p) (hpd : p ∣ n)
    (hmin : ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d) : IsPrime p := by
  refine ⟨hp2, ?_⟩
  intro d hdp
  by_cases hd0 : d = 0
  · subst hd0; rcases hdp with ⟨k, hk⟩; simp at hk; omega
  · by_cases hd1 : d = 1
    · left; exact hd1
    · right
      have hd2 : 2 ≤ d := by omega
      have hdn : d ∣ n := Nat.dvd_trans hdp hpd
      have hle1 : p ≤ d := hmin d hd2 hdn
      have hle2 : d ≤ p := Nat.le_of_dvd (by omega) hdp
      omega

-- ============================================================================
-- 2. Exact integer cube root `cbrt` and ceiling square root `ceilSqrt`
-- ============================================================================

def cbrtAux (N lo hi : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | f + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid * mid ≤ N then cbrtAux N mid hi f
      else cbrtAux N lo mid f
    else lo

def cbrt (N : Nat) : Nat :=
  cbrtAux N 0 (N + 1) (N + 1)

theorem cbrtAux_spec (N lo hi fuel : Nat)
    (hlo : lo * lo * lo ≤ N) (hhi : N < hi * hi * hi) (hfuel : hi - lo ≤ fuel + 1) :
    let b := cbrtAux N lo hi fuel
    b * b * b ≤ N ∧ N < (b + 1) * (b + 1) * (b + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [cbrtAux]
    have hle : hi ≤ lo + 1 := by omega
    have hhi_le : hi * hi * hi ≤ (lo + 1) * (lo + 1) * (lo + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    exact ⟨hlo, Nat.lt_of_lt_of_le hhi hhi_le⟩
  | succ f ih =>
    simp only [cbrtAux]
    split
    · next hlt =>
      split
      · next hmid =>
        exact ih ((lo + hi) / 2) hi hmid hhi (by omega)
      · next hmid =>
        have hgt : N < ((lo + hi) / 2) * ((lo + hi) / 2) * ((lo + hi) / 2) := Nat.lt_of_not_ge hmid
        exact ih lo ((lo + hi) / 2) hlo hgt (by omega)
    · next hnot =>
      have hle : hi ≤ lo + 1 := by omega
      have hhi_le : hi * hi * hi ≤ (lo + 1) * (lo + 1) * (lo + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
      exact ⟨hlo, Nat.lt_of_lt_of_le hhi hhi_le⟩

theorem cbrt_spec (N : Nat) :
    cbrt N * cbrt N * cbrt N ≤ N ∧ N < (cbrt N + 1) * (cbrt N + 1) * (cbrt N + 1) := by
  apply cbrtAux_spec N 0 (N + 1) (N + 1)
  · simp
  · have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
    have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    omega
  · omega

theorem cbrt_pos {N : Nat} (hN : 1 ≤ N) : 1 ≤ cbrt N := by
  have ⟨_, hhi⟩ := cbrt_spec N
  by_cases hz : cbrt N = 0
  · rw [hz] at hhi; omega
  · omega

def ceilSqrt (M : Nat) : Nat :=
  let s := Nat.sqrt M
  if s * s < M then s + 1 else s

theorem le_ceilSqrt_sq (M : Nat) : M ≤ ceilSqrt M * ceilSqrt M := by
  unfold ceilSqrt
  dsimp only
  split
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt M)
  · next hge => exact Nat.le_of_not_lt hge

theorem ceilSqrt_le_of_le_sq {M a : Nat} (h : M ≤ a * a) : ceilSqrt M ≤ a := by
  unfold ceilSqrt
  dsimp only
  have hs : Nat.sqrt M ≤ a := sqrt_le_of_le_sq h
  split
  · next hlt =>
    have hne : Nat.sqrt M ≠ a := by
      intro heq; rw [heq] at hlt; omega
    omega
  · exact hs

-- ============================================================================
-- 3. Semiprime reduction after Phase 1 trial division up to max(2, cbrt N)
-- ============================================================================

theorem no_small_divisor_semiprime {N : Nat} (hN : 2 ≤ N)
    (hno : ∀ d : Nat, 2 ≤ d → d ≤ max 2 (cbrt N) → d < N → ¬ (d ∣ N)) :
    IsPrime N ∨ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p * q = N ∧ max 2 (cbrt N) < p ∧ p ≤ q := by
  obtain ⟨p, hp2, hpd, hmin⟩ := exists_least_divisor N hN
  by_cases hpN : p = N
  · left
    refine ⟨hN, ?_⟩
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
    · by_cases hd1 : d = 1
      · left; exact hd1
      · right
        have h1 : N ≤ d := by rw [← hpN]; exact hmin d (by omega) hd
        have h2 : d ≤ N := Nat.le_of_dvd (by omega) hd
        omega
  · right
    have hp_lt_N : p < N := by
      have hle := Nat.le_of_dvd (by omega) hpd
      omega
    have hp_gt : max 2 (cbrt N) < p := by
      by_cases hle : p ≤ max 2 (cbrt N)
      · exact absurd hpd (hno p hp2 hle hp_lt_N)
      · omega
    have hp_prime : IsPrime p := least_divisor_is_prime hp2 hpd hmin
    rcases hpd with ⟨q, hq⟩
    have hqp : p * q = N := hq.symm
    have hq2 : 2 ≤ q := by
      by_cases hq1 : q ≤ 1
      · have : p * q ≤ p := by
          calc p * q ≤ p * 1 := Nat.mul_le_mul_left p hq1
               _ = p := Nat.mul_one p
        omega
      · omega
    have hp_le_q : p ≤ q := by
      have hqd : q ∣ N := ⟨p, by rw [Nat.mul_comm, hqp]⟩
      exact hmin q hq2 hqd
    have hq_prime : IsPrime q := by
      obtain ⟨r, hr2, hrd, hrmin⟩ := exists_least_divisor q hq2
      by_cases hrq : r = q
      · refine ⟨hq2, ?_⟩
        intro d hd
        by_cases hd0 : d = 0
        · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
        · by_cases hd1 : d = 1
          · left; exact hd1
          · right
            have h1 : q ≤ d := by rw [← hrq]; exact hrmin d (by omega) hd
            have h2 : d ≤ q := Nat.le_of_dvd (by omega) hd
            omega
      · exfalso
        have hr_lt : r < q := by have := Nat.le_of_dvd (by omega) hrd; omega
        rcases hrd with ⟨s, hs⟩
        have hs2 : 2 ≤ s := by
          by_cases hs1 : s ≤ 1
          · have : r * s ≤ r := by
              calc r * s ≤ r * 1 := Nat.mul_le_mul_left r hs1
                   _ = r := Nat.mul_one r
            omega
          · omega
        have hr_dvd_N : r ∣ N := Nat.dvd_trans (b := q) ⟨s, hs⟩ ⟨p, by rw [Nat.mul_comm, hqp]⟩
        have hs_dvd_N : s ∣ N := Nat.dvd_trans (b := q) ⟨r, by rw [hs, Nat.mul_comm]⟩ ⟨p, by rw [Nat.mul_comm, hqp]⟩
        have hp_le_r : p ≤ r := hmin r hr2 hr_dvd_N
        have hp_le_s : p ≤ s := hmin s hs2 hs_dvd_N
        have hB1 : cbrt N + 1 ≤ p := by omega
        have hN_ge : (cbrt N + 1) * (cbrt N + 1) * (cbrt N + 1) ≤ N := by
          calc (cbrt N + 1) * (cbrt N + 1) * (cbrt N + 1)
              ≤ p * r * s := Nat.mul_le_mul (Nat.mul_le_mul hB1 (Nat.le_trans hB1 hp_le_r)) (Nat.le_trans hB1 hp_le_s)
            _ = p * (r * s) := Nat.mul_assoc p r s
            _ = p * q := by rw [← hs]
            _ = N := hqp
        have ⟨_, hN_lt⟩ := cbrt_spec N
        omega
    exact ⟨p, q, hp_prime, hq_prime, hqp, hp_gt, hp_le_q⟩

-- ============================================================================
-- 4. Stern-Brocot Unimodular Descent & 3-Line Pure-Nat Lehman Approximation
-- ============================================================================

def sbStep (B p q : Nat) : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, st => st
  | fuel + 1, (a1, b1, a2, b2) =>
    let am := a1 + a2
    let bm := b1 + b2
    if am * bm ≤ B then
      if am * p ≤ bm * q then sbStep B p q fuel (am, bm, a2, b2)
      else sbStep B p q fuel (a1, b1, am, bm)
    else (a1, b1, a2, b2)

theorem sbStep_inv (B p q fuel a1 b1 a2 b2 : Nat)
    (hunim : a2 * b1 = a1 * b2 + 1)
    (h1 : a1 * p ≤ b1 * q)
    (h2 : b2 * q ≤ a2 * p)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1)
    (hprod1 : a1 * b1 ≤ B) (hprod2 : a2 * b2 ≤ B)
    (hfuel : B + 2 ≤ a1 + b1 + a2 + b2 + fuel) :
    let (u1, v1, u2, v2) := sbStep B p q fuel (a1, b1, a2, b2)
    u2 * v1 = u1 * v2 + 1 ∧
    u1 * p ≤ v1 * q ∧
    v2 * q ≤ u2 * p ∧
    1 ≤ u1 ∧ 1 ≤ v1 ∧
    u1 * v1 ≤ B ∧ u2 * v2 ≤ B ∧
    B < (u1 + u2) * (v1 + v2) := by
  induction fuel generalizing a1 b1 a2 b2 with
  | zero =>
    simp only [sbStep]
    have ha2 : 1 ≤ a2 := by
      by_cases hz : a2 = 0
      · rw [hz] at hunim; simp at hunim
      · omega
    have hgt : B < (a1 + a2) * (b1 + b2) := by
      have hxy : (a1 + a2) + (b1 + b2) ≤ (a1 + a2) * (b1 + b2) + 1 := by
        have hmul : 1 * (b1 + b2 - 1) ≤ (a1 + a2 - 1) * (b1 + b2 - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (a1 + a2) * (b1 + b2) = (a1 + a2 - 1) * (b1 + b2 - 1) + (a1 + a2) + (b1 + b2) - 1 := by
          have hx : a1 + a2 = (a1 + a2 - 1) + 1 := by omega
          have hy : b1 + b2 = (b1 + b2 - 1) + 1 := by omega
          conv => lhs; rw [hx, hy]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        omega
      omega
    exact ⟨hunim, h1, h2, ha1, hb1, hprod1, hprod2, hgt⟩
  | succ f ih =>
    simp only [sbStep]
    split
    · next hle =>
      split
      · next hcmp =>
        have ha2 : 1 ≤ a2 := by
          by_cases hz : a2 = 0
          · rw [hz] at hunim; simp at hunim
          · omega
        have hunim' : a2 * (b1 + b2) = (a1 + a2) * b2 + 1 := by
          rw [Nat.mul_add, Nat.add_mul, hunim, Nat.mul_comm a2 b2]; omega
        exact ih (a1 + a2) (b1 + b2) a2 b2 hunim' hcmp h2 (by omega) (by omega) hle hprod2 (by omega)
      · next hcmp =>
        have h2' : (b1 + b2) * q ≤ (a1 + a2) * p := Nat.le_of_not_ge hcmp
        have hunim' : (a1 + a2) * b1 = a1 * (b1 + b2) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, hunim, Nat.mul_comm a1 b1]; omega
        exact ih a1 b1 (a1 + a2) (b1 + b2) hunim' h1 h2' ha1 hb1 hprod1 hle (by omega)
    · next hgt =>
      exact ⟨hunim, h1, h2, ha1, hb1, hprod1, hprod2, Nat.lt_of_not_ge hgt⟩

def absDiff (x y : Nat) : Nat := if x ≤ y then y - x else x - y

theorem lehman_approx {N p q : Nat} (hN2 : 2 ≤ N) (hB1 : 1 ≤ cbrt N)
    (hpq : p * q = N) (hBp : cbrt N < p) (hpleq : p ≤ q) :
    ∃ u v : Nat, 1 ≤ u ∧ 1 ≤ v ∧ u * v ≤ cbrt N ∧
      cbrt N * (absDiff (u * p) (v * q) * absDiff (u * p) (v * q)) ≤ N := by
  let B := cbrt N
  have hB_spec := cbrt_spec N
  have hsb := sbStep_inv B p q (B + 2) 1 1 1 0
    (by decide) (by simpa using hpleq) (by simp)
    (by decide) (by decide) (by simpa using hB1) (by simp) (by omega)
  generalize hres : sbStep B p q (B + 2) (1, 1, 1, 0) = st at hsb
  rcases st with ⟨u1, v1, u2, v2⟩
  rcases hsb with ⟨hunim, h1, h2, hu1, hv1, hprod1, hprod2, hstop⟩
  by_cases hv2 : v2 = 0
  · have hu2v1 : u2 * v1 = 1 := by rw [hv2, Nat.mul_zero] at hunim; omega
    have hu2_pos : 0 < u2 := by
      by_cases hz : u2 = 0
      · rw [hz] at hu2v1; simp at hu2v1
      · omega
    have hv1_eq : v1 = 1 := by
      have : v1 ≤ u2 * v1 := Nat.le_mul_of_pos_left v1 hu2_pos
      omega
    have hu2_eq : u2 = 1 := by rw [hv1_eq, Nat.mul_one] at hu2v1; exact hu2v1
    have hu1_eq : u1 = B := by
      rw [hv1_eq, Nat.mul_one] at hprod1
      rw [hu2_eq, hv1_eq, hv2] at hstop
      omega
    refine ⟨u1, v1, hu1, hv1, hprod1, ?_⟩
    have hdiff : absDiff (u1 * p) (v1 * q) = q - B * p := by
      unfold absDiff; simp only [h1, ↓reduceIte]; rw [hv1_eq, Nat.one_mul, hu1_eq]
    rw [hdiff]
    have hq_lt : q < (B + 1) * (B + 1) := by
      by_cases hge : (B + 1) * (B + 1) ≤ q
      · exfalso
        have h2' : (B + 1) * (B + 1) * (B + 1) ≤ p * q := by
          calc (B + 1) * (B + 1) * (B + 1)
              = (B + 1) * ((B + 1) * (B + 1)) := Nat.mul_assoc _ _ _
            _ ≤ p * q := Nat.mul_le_mul (by omega) hge
        rw [hpq] at h2'
        exact Nat.not_le_of_gt hB_spec.2 h2'
      · omega
    have hBp_ge : B * (B + 1) ≤ B * p := Nat.mul_le_mul_left B (by omega)
    have hB1sq : (B + 1) * (B + 1) = B * (B + 1) + B + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hsub_le : q - B * p ≤ B := by omega
    calc B * ((q - B * p) * (q - B * p))
        ≤ B * (B * B) := Nat.mul_le_mul_left B (Nat.mul_le_mul hsub_le hsub_le)
      _ = B * B * B := (Nat.mul_assoc B B B).symm
      _ ≤ N := hB_spec.1
  · have hv2_pos : 1 ≤ v2 := by omega
    have hu2_pos : 1 ≤ u2 := by
      by_cases hz : u2 = 0
      · rw [hz] at hunim; simp at hunim
      · omega
    let d1 := v1 * q - u1 * p
    let d2 := u2 * p - v2 * q
    have hp_id : v2 * d1 + v1 * d2 = p := by
      have h1' : v2 * (v1 * q) = v2 * (u1 * p) + v2 * d1 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le h1]
      have h2' : v1 * (u2 * p) = v1 * (v2 * q) + v1 * d2 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le h2]
      have hcomm1 : v2 * (v1 * q) = v1 * (v2 * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm v2 v1, Nat.mul_assoc]
      have hcomm2 : v1 * (u2 * p) = (u2 * v1) * p := by
        rw [← Nat.mul_assoc, Nat.mul_comm v1 u2]
      have hcomm3 : v2 * (u1 * p) = (u1 * v2) * p := by
        rw [← Nat.mul_assoc, Nat.mul_comm v2 u1]
      rw [hcomm2, hunim, Nat.add_mul, Nat.one_mul] at h2'
      rw [hcomm1, hcomm3] at h1'
      omega
    have hq_id : u2 * d1 + u1 * d2 = q := by
      have h1' : u2 * (v1 * q) = u2 * (u1 * p) + u2 * d1 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le h1]
      have h2' : u1 * (u2 * p) = u1 * (v2 * q) + u1 * d2 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le h2]
      have hcomm1 : u2 * (u1 * p) = u1 * (u2 * p) := by
        rw [← Nat.mul_assoc, Nat.mul_comm u2 u1, Nat.mul_assoc]
      have hcomm2 : u2 * (v1 * q) = (u2 * v1) * q := by rw [← Nat.mul_assoc]
      have hcomm3 : u1 * (v2 * q) = (u1 * v2) * q := by rw [← Nat.mul_assoc]
      rw [hcomm2, hunim, Nat.add_mul, Nat.one_mul] at h1'
      rw [← hcomm1, hcomm3] at h2'
      omega
    by_cases hc1 : B * (d1 * d1) ≤ N
    · refine ⟨u1, v1, hu1, hv1, hprod1, ?_⟩
      have hdiff : absDiff (u1 * p) (v1 * q) = d1 := by unfold absDiff; simp only [h1, ↓reduceIte, d1]
      rwa [hdiff]
    · by_cases hc2 : B * (d2 * d2) ≤ N
      · refine ⟨u2, v2, hu2_pos, hv2_pos, hprod2, ?_⟩
        have hdiff : absDiff (u2 * p) (v2 * q) = d2 := by
          unfold absDiff
          by_cases heq : u2 * p ≤ v2 * q
          · have hsame : u2 * p = v2 * q := Nat.le_antisymm heq h2
            simp only [heq, ↓reduceIte, d2]; rw [hsame]
          · simp only [heq, ↓reduceIte, d2]
        rwa [hdiff]
      · exfalso
        have hgt1 : N < B * (d1 * d1) := Nat.lt_of_not_ge hc1
        have hgt2 : N < B * (d2 * d2) := Nat.lt_of_not_ge hc2
        have hgt12 : N < B * (d1 * d2) := by
          by_cases hle : B * (d1 * d2) ≤ N
          · exfalso
            have hsq : (B * (d1 * d2)) * (B * (d1 * d2)) ≤ N * N := Nat.mul_le_mul hle hle
            have hrearr : (B * (d1 * d1)) * (B * (d2 * d2)) = (B * (d1 * d2)) * (B * (d1 * d2)) := by
              ac_rfl
            have hstrict : N * N < (B * (d1 * d1)) * (B * (d2 * d2)) :=
              Nat.mul_lt_mul_of_lt_of_lt hgt1 hgt2
            omega
          · omega
        have hexp : B * N =
            (u2 * v2) * (B * (d1 * d1)) +
            (u1 * v2 + u2 * v1) * (B * (d1 * d2)) +
            (u1 * v1) * (B * (d2 * d2)) := by
          rw [← hpq, ← hp_id, ← hq_id]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have t1 : B * (v2 * d1 * (u2 * d1)) = u2 * v2 * (B * (d1 * d1)) := by ac_rfl
          have t2 : B * (v2 * d1 * (u1 * d2)) = u1 * v2 * (B * (d1 * d2)) := by ac_rfl
          have t3 : B * (v1 * d2 * (u2 * d1)) = u2 * v1 * (B * (d1 * d2)) := by ac_rfl
          have t4 : B * (v1 * d2 * (u1 * d2)) = u1 * v1 * (B * (d2 * d2)) := by ac_rfl
          rw [t1, t2, t3, t4, Nat.add_mul]
          omega
        have hb1 : (u2 * v2) * N < (u2 * v2) * (B * (d1 * d1)) :=
          Nat.mul_lt_mul_of_pos_left hgt1 (Nat.mul_pos hu2_pos hv2_pos)
        have hb2 : (u1 * v2 + u2 * v1) * N ≤ (u1 * v2 + u2 * v1) * (B * (d1 * d2)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hgt12)
        have hb3 : (u1 * v1) * N ≤ (u1 * v1) * (B * (d2 * d2)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hgt2)
        have hsum_coeff : u2 * v2 + (u1 * v2 + u2 * v1) + u1 * v1 = (u1 + u2) * (v1 + v2) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have htot : (u1 + u2) * (v1 + v2) * N < B * N := by
          rw [hexp, ← hsum_coeff, Nat.add_mul, Nat.add_mul]
          omega
        have hBN_lt : B * N < (u1 + u2) * (v1 + v2) * N :=
          Nat.mul_lt_mul_of_pos_right hstop (by omega)
        omega

-- ============================================================================
-- 5. Lehman's Exact Integer Algorithm & Step Counter
-- ============================================================================

def trialDiv (N d limit steps : Nat) : Nat × Nat :=
  if _h : d ≤ limit then
    if d < N && N % d == 0 then (d, steps + 1)
    else trialDiv N (d + 1) limit (steps + 1)
  else (0, steps)
termination_by limit + 1 - d

def lehmanInner (N k a0 t delta steps : Nat) : Nat × Nat :=
  if _h : t ≤ delta then
    let a := a0 + t
    let diff := a * a - 4 * k * N
    let b := Nat.sqrt diff
    if b * b == diff then
      let g := Nat.gcd (a + b) N
      if 1 < g && g < N then (g, steps + 1)
      else lehmanInner N k a0 (t + 1) delta (steps + 1)
    else lehmanInner N k a0 (t + 1) delta (steps + 1)
  else (0, steps)
termination_by delta + 1 - t

def lehmanOuter (N B k steps : Nat) : Nat × Nat :=
  if _h : k ≤ B then
    let a0 := ceilSqrt (4 * k * N)
    let delta := Nat.sqrt (N / (16 * k * B * B))
    let p := lehmanInner N k a0 0 delta steps
    if p.1 != 0 then p
    else lehmanOuter N B (k + 1) p.2
  else (N, steps)
termination_by B + 1 - k

def lehmanRun (N : Nat) : Nat × Nat :=
  let B := cbrt N
  let lim := max 2 B
  let p1 := trialDiv N 2 lim 0
  if p1.1 != 0 then p1
  else lehmanOuter N B 1 p1.2

-- ============================================================================
-- 6. Soundness, Completeness & Exact O(N^{1/3}) Running-Time Proofs
-- ============================================================================

theorem trialDiv_spec (N d lim steps : Nat) (hd2 : 2 ≤ d) :
    (trialDiv N d lim steps).2 ≤ steps + (lim + 1 - d) ∧
    ((trialDiv N d lim steps).1 ≠ 0 → 1 < (trialDiv N d lim steps).1 ∧
                                      (trialDiv N d lim steps).1 < N ∧
                                      (trialDiv N d lim steps).1 ∣ N) ∧
    ((trialDiv N d lim steps).1 = 0 → ∀ x : Nat, d ≤ x → x ≤ lim → x < N → ¬ (x ∣ N)) := by
  by_cases hle : d ≤ lim
  · by_cases hhit : (d < N && N % d == 0) = true
    · have hunf : trialDiv N d lim steps = (d, steps + 1) := by
        unfold trialDiv; simp only [hle, hhit, ↓reduceDIte, ↓reduceIte]
      rw [hunf]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhit
      refine ⟨by omega, ?_, ?_⟩
      · intro _; exact ⟨by omega, hhit.1, Nat.dvd_of_mod_eq_zero hhit.2⟩
      · intro h0; omega
    · have hhit_f : (d < N && N % d == 0) = false := Bool.eq_false_iff.mpr hhit
      have hunf : trialDiv N d lim steps = trialDiv N (d + 1) lim (steps + 1) := by
        conv => lhs; unfold trialDiv
        simp only [hle, hhit_f, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [hunf]
      have ih := trialDiv_spec N (d + 1) lim (steps + 1) (by omega)
      refine ⟨by omega, ih.2.1, ?_⟩
      intro h0 x hxd hxlim hxN hxdvd
      by_cases hxe : x = d
      · subst hxe
        have hmod : N % x = 0 := Nat.mod_eq_zero_of_dvd hxdvd
        apply hhit
        simp [hxN, hmod]
      · exact ih.2.2 h0 x (by omega) hxlim hxN hxdvd
  · have hunf : trialDiv N d lim steps = (0, steps) := by
      unfold trialDiv; simp only [hle, ↓reduceDIte]
    rw [hunf]
    refine ⟨by omega, ?_, ?_⟩
    · intro hne; exact absurd rfl hne
    · intro _ x hxd hxlim _ _; omega
termination_by lim + 1 - d

theorem lehmanInner_spec (N k a0 t delta steps : Nat) :
    (lehmanInner N k a0 t delta steps).2 ≤ steps + (delta + 1 - t) ∧
    ((lehmanInner N k a0 t delta steps).1 ≠ 0 →
      1 < (lehmanInner N k a0 t delta steps).1 ∧
      (lehmanInner N k a0 t delta steps).1 < N ∧
      (lehmanInner N k a0 t delta steps).1 ∣ N) ∧
    ((lehmanInner N k a0 t delta steps).1 = 0 → ∀ s : Nat, t ≤ s → s ≤ delta →
      Nat.sqrt ((a0 + s) * (a0 + s) - 4 * k * N) * Nat.sqrt ((a0 + s) * (a0 + s) - 4 * k * N) =
        (a0 + s) * (a0 + s) - 4 * k * N →
      ¬ (1 < Nat.gcd ((a0 + s) + Nat.sqrt ((a0 + s) * (a0 + s) - 4 * k * N)) N ∧
         Nat.gcd ((a0 + s) + Nat.sqrt ((a0 + s) * (a0 + s) - 4 * k * N)) N < N)) := by
  by_cases hle : t ≤ delta
  · let a := a0 + t
    let diff := a * a - 4 * k * N
    let b := Nat.sqrt diff
    let g := Nat.gcd (a + b) N
    by_cases hsq : (b * b == diff) = true
    · by_cases hgood : (1 < g && g < N) = true
      · have hunf : lehmanInner N k a0 t delta steps = (g, steps + 1) := by
          conv => lhs; unfold lehmanInner
          simp only [hle, ↓reduceDIte]
          change (if b * b == diff then if 1 < g && g < N then (g, steps + 1) else _ else _) = _
          simp only [hsq, hgood, ↓reduceIte]
        rw [hunf]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
        refine ⟨by omega, ?_, ?_⟩
        · intro _; exact ⟨hgood.1, hgood.2, Nat.gcd_dvd_right _ N⟩
        · intro h0; omega
      · have hgood_f : (1 < g && g < N) = false := Bool.eq_false_iff.mpr hgood
        have hunf : lehmanInner N k a0 t delta steps = lehmanInner N k a0 (t + 1) delta (steps + 1) := by
          conv => lhs; unfold lehmanInner
          simp only [hle, ↓reduceDIte]
          change (if b * b == diff then if 1 < g && g < N then (g, steps + 1) else _ else _) = _
          simp only [hsq, hgood_f, ↓reduceIte, Bool.false_eq_true]
        rw [hunf]
        have ih := lehmanInner_spec N k a0 (t + 1) delta (steps + 1)
        refine ⟨by omega, ih.2.1, ?_⟩
        intro h0 s hts hsle hsq_s hgood_s
        by_cases hse : s = t
        · subst hse
          exact hgood (by simp only [g, a, b, diff, Bool.and_eq_true, decide_eq_true_eq]; exact hgood_s)
        · exact ih.2.2 h0 s (by omega) hsle hsq_s hgood_s
    · have hsq_f : (b * b == diff) = false := Bool.eq_false_iff.mpr hsq
      have hunf : lehmanInner N k a0 t delta steps = lehmanInner N k a0 (t + 1) delta (steps + 1) := by
        conv => lhs; unfold lehmanInner
        simp only [hle, ↓reduceDIte]
        change (if b * b == diff then _ else _) = _
        simp only [hsq_f, Bool.false_eq_true, ↓reduceIte]
      rw [hunf]
      have ih := lehmanInner_spec N k a0 (t + 1) delta (steps + 1)
      refine ⟨by omega, ih.2.1, ?_⟩
      intro h0 s hts hsle hsq_s hgood_s
      by_cases hse : s = t
      · subst hse
        exact hsq (by simp only [b, diff, a, beq_iff_eq]; exact hsq_s)
      · exact ih.2.2 h0 s (by omega) hsle hsq_s hgood_s
  · have hunf : lehmanInner N k a0 t delta steps = (0, steps) := by
      conv => lhs; unfold lehmanInner
      simp only [hle, ↓reduceDIte]
    rw [hunf]
    refine ⟨by omega, ?_, ?_⟩
    · intro hne; exact absurd rfl hne
    · intro _ s hts hsle _ _; omega
termination_by delta + 1 - t

def innerBudgetSum (N B k : Nat) : Nat :=
  if _h : k ≤ B then
    (Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (k + 1)
  else 0
termination_by B + 1 - k

theorem lehmanOuter_spec (N B k steps : Nat) (hN : 2 ≤ N) :
    (lehmanOuter N B k steps).2 ≤ steps + innerBudgetSum N B k ∧
    (1 < (lehmanOuter N B k steps).1 ∧ (lehmanOuter N B k steps).1 ≤ N ∧ (lehmanOuter N B k steps).1 ∣ N) ∧
    ((lehmanOuter N B k steps).1 = N → ∀ j : Nat, k ≤ j → j ≤ B →
      ∀ s : Nat, s ≤ Nat.sqrt (N / (16 * j * B * B)) →
        Nat.sqrt ((ceilSqrt (4 * j * N) + s) * (ceilSqrt (4 * j * N) + s) - 4 * j * N) *
          Nat.sqrt ((ceilSqrt (4 * j * N) + s) * (ceilSqrt (4 * j * N) + s) - 4 * j * N) =
          (ceilSqrt (4 * j * N) + s) * (ceilSqrt (4 * j * N) + s) - 4 * j * N →
        ¬ (1 < Nat.gcd ((ceilSqrt (4 * j * N) + s) +
                 Nat.sqrt ((ceilSqrt (4 * j * N) + s) * (ceilSqrt (4 * j * N) + s) - 4 * j * N)) N ∧
           Nat.gcd ((ceilSqrt (4 * j * N) + s) +
                 Nat.sqrt ((ceilSqrt (4 * j * N) + s) * (ceilSqrt (4 * j * N) + s) - 4 * j * N)) N < N)) := by
  by_cases hle : k ≤ B
  · have hbud : innerBudgetSum N B k = (Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (k + 1) := by
      conv => lhs; unfold innerBudgetSum
      simp only [hle, ↓reduceDIte]
    let p := lehmanInner N k (ceilSqrt (4 * k * N)) 0 (Nat.sqrt (N / (16 * k * B * B))) steps
    have hin := lehmanInner_spec N k (ceilSqrt (4 * k * N)) 0 (Nat.sqrt (N / (16 * k * B * B))) steps
    by_cases hfound : (p.1 != 0) = true
    · have hunf : lehmanOuter N B k steps = p := by
        conv => lhs; unfold lehmanOuter
        simp only [hle, ↓reduceDIte]
        change (if p.1 != 0 then p else _) = p
        simp only [hfound, ↓reduceIte]
      rw [hunf, hbud]
      have hne : p.1 ≠ 0 := by simpa using hfound
      have hok := hin.2.1 hne
      have hst : p.2 ≤ steps + (Nat.sqrt (N / (16 * k * B * B)) + 1 - 0) := hin.1
      refine ⟨by omega, ⟨hok.1, Nat.le_of_lt hok.2.1, hok.2.2⟩, ?_⟩
      intro heq; have hlt : p.1 < N := hok.2.1; omega
    · have hfound_f : (p.1 != 0) = false := Bool.eq_false_iff.mpr hfound
      have hunf : lehmanOuter N B k steps = lehmanOuter N B (k + 1) p.2 := by
        conv => lhs; unfold lehmanOuter
        simp only [hle, ↓reduceDIte]
        change (if p.1 != 0 then p else lehmanOuter N B (k + 1) p.2) = _
        simp only [hfound_f, Bool.false_eq_true, ↓reduceIte]
      rw [hunf, hbud]
      have hz : p.1 = 0 := by simpa using hfound_f
      have ih := lehmanOuter_spec N B (k + 1) p.2 hN
      have hst1 : p.2 ≤ steps + (Nat.sqrt (N / (16 * k * B * B)) + 1 - 0) := hin.1
      have hst2 := ih.1
      refine ⟨by omega, ih.2.1, ?_⟩
      intro hresN j hkj hjB s hsle hsq_s hgood_s
      by_cases hje : j = k
      · subst hje
        exact hin.2.2 hz s (Nat.zero_le s) hsle hsq_s hgood_s
      · exact ih.2.2 hresN j (by omega) hjB s hsle hsq_s hgood_s
  · have hunf : lehmanOuter N B k steps = (N, steps) := by
      conv => lhs; unfold lehmanOuter
      simp only [hle, ↓reduceDIte]
    have hbud : innerBudgetSum N B k = 0 := by
      conv => lhs; unfold innerBudgetSum
      simp only [hle, ↓reduceDIte]
    rw [hunf, hbud]
    refine ⟨by omega, ⟨by omega, Nat.le_refl N, Nat.dvd_refl N⟩, ?_⟩
    intro _ j hkj hjB; omega
termination_by B + 1 - k

theorem lehman_gcd_nontrivial {N p q u v : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p * q = N)
    (h2p : 2 < p) (hpleq : p ≤ q)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hup : u < p) (hvp : v < p) :
    let a := u * p + v * q
    let b := absDiff (u * p) (v * q)
    1 < Nat.gcd (a + b) N ∧ Nat.gcd (a + b) N < N := by
  intro a b
  have hNpos : 0 < N := by rw [← hpq]; exact Nat.mul_pos (by omega) (by omega)
  by_cases hcmp : u * p ≤ v * q
  · have hab : a + b = 2 * v * q := by
      dsimp only [a, b, absDiff]; simp only [hcmp, ↓reduceIte]
      have : 2 * v * q = v * q + v * q := by rw [Nat.mul_assoc, Nat.two_mul]
      omega
    rw [hab]
    have hq_dvd : q ∣ Nat.gcd (2 * v * q) N :=
      Nat.dvd_gcd ⟨2 * v, by rw [Nat.mul_comm]⟩ ⟨p, by rw [Nat.mul_comm, hpq]⟩
    have hgt1 : 1 < Nat.gcd (2 * v * q) N := by
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) hq_dvd
      have hq2 := hq.1
      omega
    have hltN : Nat.gcd (2 * v * q) N < N := by
      have hleN : Nat.gcd (2 * v * q) N ≤ N := Nat.le_of_dvd hNpos (Nat.gcd_dvd_right _ _)
      by_cases heq : Nat.gcd (2 * v * q) N = N
      · exfalso
        have hNdvd : N ∣ 2 * v * q := by rw [← heq]; exact Nat.gcd_dvd_left _ _
        rw [← hpq] at hNdvd
        have hp_dvd : p ∣ 2 * v := by
          rcases hNdvd with ⟨c, hc⟩
          have hqpos : 0 < q := by have := hq.1; omega
          have hmul : (2 * v) * q = (p * c) * q := by
            calc (2 * v) * q = p * q * c := hc
                 _ = p * c * q := by ac_rfl
          exact ⟨c, Nat.eq_of_mul_eq_mul_right hqpos hmul⟩
        rcases prime_dvd_mul hp hp_dvd with h2 | hv
        · exact prime_not_dvd_of_lt hp (by decide) h2p h2
        · exact prime_not_dvd_of_lt hp hv1 hvp hv
      · omega
    exact ⟨hgt1, hltN⟩
  · have hab : a + b = 2 * u * p := by
      dsimp only [a, b, absDiff]; simp only [hcmp, ↓reduceIte]
      have : 2 * u * p = u * p + u * p := by rw [Nat.mul_assoc, Nat.two_mul]
      omega
    rw [hab]
    have hp_dvd : p ∣ Nat.gcd (2 * u * p) N :=
      Nat.dvd_gcd ⟨2 * u, by rw [Nat.mul_comm]⟩ ⟨q, hpq.symm⟩
    have hgt1 : 1 < Nat.gcd (2 * u * p) N := by
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) hp_dvd
      have hp2 := hp.1
      omega
    have hltN : Nat.gcd (2 * u * p) N < N := by
      have hleN : Nat.gcd (2 * u * p) N ≤ N := Nat.le_of_dvd hNpos (Nat.gcd_dvd_right _ _)
      by_cases heq : Nat.gcd (2 * u * p) N = N
      · exfalso
        have hNdvd : N ∣ 2 * u * p := by rw [← heq]; exact Nat.gcd_dvd_left _ _
        rw [← hpq] at hNdvd
        have hq_dvd : q ∣ 2 * u := by
          rcases hNdvd with ⟨c, hc⟩
          have hppos : 0 < p := by have := hp.1; omega
          have hmul : (2 * u) * p = (q * c) * p := by
            calc (2 * u) * p = p * q * c := hc
                 _ = q * c * p := by ac_rfl
          exact ⟨c, Nat.eq_of_mul_eq_mul_right hppos hmul⟩
        rcases prime_dvd_mul hq hq_dvd with h2 | hu
        · exact prime_not_dvd_of_lt hq (by decide) (by omega) h2
        · exact prime_not_dvd_of_lt hq hu1 (by omega) hu
      · omega
    exact ⟨hgt1, hltN⟩

-- ============================================================================
-- 7. Pure-Nat Double-Counting Hyperbola Bound: innerBudgetSum N B 1 <= 4 * B
-- ============================================================================

def sumRangeNat : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f (n + 1)

theorem sumRangeNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    exact Nat.add_le_add (ih (fun i hi1 hik => h i hi1 (by omega))) (h (k + 1) (by omega) (Nat.le_refl _))

theorem sumRangeNat_add {n : Nat} (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih]; omega

theorem sumRangeNat_const (n c : Nat) : sumRangeNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp only [sumRangeNat, ih, Nat.succ_mul]

theorem sum_count_le (M s : Nat) (hs : s ≤ M) :
    sumRangeNat M (fun m => if m ≤ s then 1 else 0) = s := by
  induction M generalizing s with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ r ih =>
    simp only [sumRangeNat]
    by_cases hsr : s ≤ r
    · rw [ih s hsr]
      have hnot : ¬ (r + 1 ≤ s) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
    · have heq : s = r + 1 := by omega
      subst heq
      have h1 : sumRangeNat r (fun m => if m ≤ r + 1 then 1 else 0) =
                sumRangeNat r (fun m => if m ≤ r then 1 else 0) := by
        have hgen : ∀ n : Nat, n ≤ r →
            sumRangeNat n (fun m => if m ≤ r + 1 then 1 else 0) =
            sumRangeNat n (fun m => if m ≤ r then 1 else 0) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht; simp only [sumRangeNat, iht (by omega)]
            have a : t + 1 ≤ r + 1 := by omega
            have b : t + 1 ≤ r := by omega
            simp only [a, b, ↓reduceIte]
        exact hgen r (Nat.le_refl r)
      rw [h1, ih r (Nat.le_refl r)]
      simp

theorem sum_sqrt_div_eq_sum_div_sq (B : Nat) :
    sumRangeNat B (fun k => Nat.sqrt (B / k)) = sumRangeNat B (fun m => B / (m * m)) := by
  have hinner_k : ∀ k : Nat, 1 ≤ k → k ≤ B →
      Nat.sqrt (B / k) = sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0) := by
    intro k hk1 _
    have hs_le_B : Nat.sqrt (B / k) ≤ B :=
      Nat.le_trans (sqrt_le_self (B / k)) (Nat.div_le_self B k)
    rw [← sum_count_le B (Nat.sqrt (B / k)) hs_le_B]
    have heq_fn : ∀ n : Nat, n ≤ B →
        sumRangeNat n (fun m => if m ≤ Nat.sqrt (B / k) then 1 else 0) =
        sumRangeNat n (fun m => if k * (m * m) ≤ B then 1 else 0) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        simp only [sumRangeNat, ih (by omega)]
        have hiff : r + 1 ≤ Nat.sqrt (B / k) ↔ k * ((r + 1) * (r + 1)) ≤ B := by
          rw [le_sqrt_iff, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
        by_cases h : r + 1 ≤ Nat.sqrt (B / k)
        · have h2 := hiff.mp h; simp only [h, h2, ↓reduceIte]
        · have h2 : ¬ (k * ((r + 1) * (r + 1)) ≤ B) := fun x => h (hiff.mpr x)
          simp only [h, h2, ↓reduceIte]
    exact heq_fn B (Nat.le_refl B)
  have hinner_m : ∀ m : Nat, 1 ≤ m → m ≤ B →
      B / (m * m) = sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0) := by
    intro m hm1 _
    have hd_le_B : B / (m * m) ≤ B := Nat.div_le_self B (m * m)
    rw [← sum_count_le B (B / (m * m)) hd_le_B]
    have heq_fn : ∀ n : Nat, n ≤ B →
        sumRangeNat n (fun k => if k ≤ B / (m * m) then 1 else 0) =
        sumRangeNat n (fun k => if k * (m * m) ≤ B then 1 else 0) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        simp only [sumRangeNat, ih (by omega)]
        have hm2pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
        have hiff : r + 1 ≤ B / (m * m) ↔ (r + 1) * (m * m) ≤ B :=
          Nat.le_div_iff_mul_le hm2pos
        by_cases h : r + 1 ≤ B / (m * m)
        · have h2 := hiff.mp h; simp only [h, h2, ↓reduceIte]
        · have h2 : ¬ ((r + 1) * (m * m) ≤ B) := fun x => h (hiff.mpr x)
          simp only [h, h2, ↓reduceIte]
    exact heq_fn B (Nat.le_refl B)
  have hswap : ∀ (P Q : Nat) (f : Nat → Nat → Nat),
      sumRangeNat P (fun i => sumRangeNat Q (fun j => f i j)) =
      sumRangeNat Q (fun j => sumRangeNat P (fun i => f i j)) := by
    intro P Q f
    induction P with
    | zero =>
      simp only [sumRangeNat]
      have hz : sumRangeNat Q (fun _ => 0) = 0 := by rw [sumRangeNat_const]; simp
      exact hz.symm
    | succ r ih =>
      simp only [sumRangeNat, ih, ← sumRangeNat_add]
  have hL : sumRangeNat B (fun k => Nat.sqrt (B / k)) =
      sumRangeNat B (fun k => sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0)) := by
    have : ∀ n : Nat, n ≤ B → sumRangeNat n (fun k => Nat.sqrt (B / k)) =
        sumRangeNat n (fun k => sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0)) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih => intro hr; simp only [sumRangeNat, ih (by omega), hinner_k (r + 1) (by omega) hr]
    exact this B (Nat.le_refl B)
  have hR : sumRangeNat B (fun m => B / (m * m)) =
      sumRangeNat B (fun m => sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0)) := by
    have : ∀ n : Nat, n ≤ B → sumRangeNat n (fun m => B / (m * m)) =
        sumRangeNat n (fun m => sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0)) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih => intro hr; simp only [sumRangeNat, ih (by omega), hinner_m (r + 1) (by omega) hr]
    exact this B (Nat.le_refl B)
  rw [hL, hR, hswap]

theorem sum_div_sq_le_3B (B M : Nat) (_hMB : M ≤ B) :
    sumRangeNat M (fun m => B / (m * m)) ≤ 3 * B := by
  by_cases hM0 : M = 0
  · subst hM0; simp [sumRangeNat]
  · suffices h : ∀ r : Nat, 1 ≤ r → sumRangeNat r (fun m => B / (m * m)) + B / r ≤ 2 * B by
      have hr := h M (by omega)
      have h1 : sumRangeNat M (fun m => B / (m * m)) ≤ 2 * B :=
        Nat.le_trans (Nat.le_add_right _ _) hr
      omega
    intro r hr1
    induction r with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp only [sumRangeNat, Nat.zero_add, Nat.mul_one, Nat.div_one]; omega
      · have ih' := ih (by omega)
        simp only [sumRangeNat]
        have hstep : B / ((k + 1) * (k + 1)) + B / (k + 1) ≤ B / k := by
          have hle1 : B / ((k + 1) * (k + 1)) ≤ B / (k * (k + 1)) :=
            Nat.div_le_div_left (Nat.mul_le_mul_right (k + 1) (by omega)) (Nat.mul_pos (by omega) (by omega))
          have hq1 : k * (k + 1) * (B / (k * (k + 1))) ≤ B := Nat.mul_div_le B (k * (k + 1))
          have hq2 : (k + 1) * (B / (k + 1)) ≤ B := Nat.mul_div_le B (k + 1)
          have hq2' : k * ((k + 1) * (B / (k + 1))) ≤ k * B := Nat.mul_le_mul_left k hq2
          have hcomb : (k + 1) * (k * (B / (k * (k + 1)) + B / (k + 1))) ≤ (k + 1) * B := by
            have hL : (k + 1) * (k * (B / (k * (k + 1)) + B / (k + 1))) =
                k * (k + 1) * (B / (k * (k + 1))) + k * ((k + 1) * (B / (k + 1))) := by
              rw [Nat.mul_add, Nat.mul_add]
              have a1 : (k + 1) * (k * (B / (k * (k + 1)))) = k * (k + 1) * (B / (k * (k + 1))) := by ac_rfl
              have a2 : (k + 1) * (k * (B / (k + 1))) = k * ((k + 1) * (B / (k + 1))) := by ac_rfl
              rw [a1, a2]
            have hR : (k + 1) * B = B + k * B := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hL, hR]
            exact Nat.add_le_add hq1 hq2'
          have hcancel : k * (B / (k * (k + 1)) + B / (k + 1)) ≤ B :=
            Nat.le_of_mul_le_mul_left hcomb (Nat.succ_pos k)
          have hdiv : B / (k * (k + 1)) + B / (k + 1) ≤ B / k :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hcancel)
          omega
        omega

theorem innerBudgetSum_eq_sumRange (N B : Nat) :
    innerBudgetSum N B 1 = sumRangeNat B (fun k => Nat.sqrt (N / (16 * k * B * B)) + 1) := by
  suffices h : ∀ m : Nat, m ≤ B →
      sumRangeNat m (fun k => Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (m + 1) =
      innerBudgetSum N B 1 by
    have hB := h B (Nat.le_refl B)
    have hzero : innerBudgetSum N B (B + 1) = 0 := by
      unfold innerBudgetSum; have hnot : ¬ (B + 1 ≤ B) := by omega
      simp only [hnot, ↓reduceDIte]
    omega
  intro m
  induction m with
  | zero => intro _; simp [sumRangeNat]
  | succ r ih =>
    intro hr
    have hstep : innerBudgetSum N B (r + 1) =
        (Nat.sqrt (N / (16 * (r + 1) * B * B)) + 1) + innerBudgetSum N B (r + 1 + 1) := by
      conv => lhs; unfold innerBudgetSum
      simp only [hr, ↓reduceDIte]
    have ih' := ih (by omega)
    simp only [sumRangeNat]
    omega

theorem innerBudgetSum_le_4B (N : Nat) (hN : 2 ≤ N) :
    innerBudgetSum N (cbrt N) 1 ≤ 4 * cbrt N := by
  have hB1 : 1 ≤ cbrt N := cbrt_pos (by omega)
  have ⟨_, hNlt⟩ := cbrt_spec N
  have hN_le : N ≤ 8 * (cbrt N * cbrt N * cbrt N) := by
    have hB2 : cbrt N + 1 ≤ 2 * cbrt N := by omega
    have hcube : (cbrt N + 1) * (cbrt N + 1) * (cbrt N + 1) ≤ (2 * cbrt N) * (2 * cbrt N) * (2 * cbrt N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hB2 hB2) hB2
    have h8 : (2 * cbrt N) * (2 * cbrt N) * (2 * cbrt N) = 8 * (cbrt N * cbrt N * cbrt N) := by
      have : 2 * 2 * 2 = 8 := rfl
      rw [← this]; ac_rfl
    omega
  have hterm : ∀ k : Nat, 1 ≤ k → k ≤ cbrt N →
      Nat.sqrt (N / (16 * k * cbrt N * cbrt N)) ≤ Nat.sqrt (cbrt N / k) := by
    intro k hk1 _
    apply sqrt_le_sqrt
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 16 * k * cbrt N * cbrt N * (N / (16 * k * cbrt N * cbrt N)) ≤ N :=
      Nat.mul_div_le N (16 * k * cbrt N * cbrt N)
    have h2 : 8 * (cbrt N * cbrt N) * (N / (16 * k * cbrt N * cbrt N) * k) ≤ 8 * (cbrt N * cbrt N) * cbrt N := by
      have hL : 16 * k * cbrt N * cbrt N * (N / (16 * k * cbrt N * cbrt N)) =
          2 * (8 * (cbrt N * cbrt N) * (N / (16 * k * cbrt N * cbrt N) * k)) := by
        have : 16 = 2 * 8 := rfl
        rw [this]; ac_rfl
      have hR : 8 * (cbrt N * cbrt N) * cbrt N = 8 * (cbrt N * cbrt N * cbrt N) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by have := Nat.mul_pos hB1 hB1; omega)
  rw [innerBudgetSum_eq_sumRange, sumRangeNat_add, sumRangeNat_const]
  have hsum_le : sumRangeNat (cbrt N) (fun k => Nat.sqrt (N / (16 * k * cbrt N * cbrt N))) ≤
      sumRangeNat (cbrt N) (fun k => Nat.sqrt (cbrt N / k)) := sumRangeNat_le hterm
  rw [sum_sqrt_div_eq_sum_div_sq (cbrt N)] at hsum_le
  have h3B := sum_div_sq_le_3B (cbrt N) (cbrt N) (Nat.le_refl _)
  omega

-- ============================================================================
-- 8. MASTER WORLD-FIRST THEOREM: Correctness + Exact O(N^{1/3}) Complexity!
-- ============================================================================

theorem lehman_factor_theorem (N : Nat) (hN : 2 ≤ N) :
    let (d, steps) := lehmanRun N
    1 < d ∧ d ≤ N ∧ d ∣ N ∧
    (d = N ↔ IsPrime N) ∧
    steps ≤ 5 * cbrt N + 2 := by
  have hB1 : 1 ≤ cbrt N := cbrt_pos (by omega)
  let p1 := trialDiv N 2 (max 2 (cbrt N)) 0
  have htd := trialDiv_spec N 2 (max 2 (cbrt N)) 0 (by decide)
  by_cases hfound : (p1.1 != 0) = true
  · have hrun : lehmanRun N = p1 := by
      unfold lehmanRun; dsimp only
      change (if p1.1 != 0 then p1 else _) = p1
      simp only [hfound, ↓reduceIte]
    rw [hrun]
    dsimp only
    have hne : p1.1 ≠ 0 := by simpa using hfound
    have hok := htd.2.1 hne
    have hst1 : p1.2 ≤ 0 + (max 2 (cbrt N) + 1 - 2) := htd.1
    refine ⟨hok.1, Nat.le_of_lt hok.2.1, hok.2.2, ?_, by omega⟩
    constructor
    · intro heq; have hlt : p1.1 < N := hok.2.1; omega
    · intro hpr
      rcases hpr.2 p1.1 hok.2.2 with h1 | hN_eq
      · have hgt : 1 < p1.1 := hok.1; omega
      · have hlt : p1.1 < N := hok.2.1; omega
  · have hfound_f : (p1.1 != 0) = false := Bool.eq_false_iff.mpr hfound
    have hrun : lehmanRun N = lehmanOuter N (cbrt N) 1 p1.2 := by
      unfold lehmanRun; dsimp only
      change (if p1.1 != 0 then p1 else lehmanOuter N (cbrt N) 1 p1.2) = _
      simp only [hfound_f, Bool.false_eq_true, ↓reduceIte]
    rw [hrun]
    dsimp only
    have hd1z : p1.1 = 0 := by simpa using hfound_f
    have hno_small := htd.2.2 hd1z
    let p2 := lehmanOuter N (cbrt N) 1 p1.2
    have hout := lehmanOuter_spec N (cbrt N) 1 p1.2 hN
    have hbudget := innerBudgetSum_le_4B N hN
    have hst1 : p1.2 ≤ 0 + (max 2 (cbrt N) + 1 - 2) := htd.1
    have hst2 : p2.2 ≤ p1.2 + innerBudgetSum N (cbrt N) 1 := hout.1
    have hst_bound : p2.2 ≤ 5 * cbrt N + 2 := by omega
    refine ⟨hout.2.1.1, hout.2.1.2.1, hout.2.1.2.2, ?_, hst_bound⟩
    constructor
    · intro hd2N
      rcases no_small_divisor_semiprime hN hno_small with hprime | ⟨p, q, hp, hq, hpq, hBp, hpleq⟩
      · exact hprime
      · exfalso
        have hBp' : cbrt N < p := by omega
        have h2p : 2 < p := by omega
        obtain ⟨u, v, hu1, hv1, huv_le, happrox⟩ := lehman_approx hN hB1 hpq hBp' hpleq
        let k := u * v
        have hk1 : 1 ≤ k := Nat.mul_pos hu1 hv1
        have hkB : k ≤ cbrt N := huv_le
        let a := u * p + v * q
        let b := absDiff (u * p) (v * q)
        have ha_sq : a * a = 4 * k * N + b * b := by
          have hid : ∀ x y : Nat, (x + y) * (x + y) = 4 * (x * y) + absDiff x y * absDiff x y := by
            intro x y
            unfold absDiff
            by_cases hxy : x ≤ y
            · simp only [hxy, ↓reduceIte]
              have hy : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
              conv => lhs; rw [hy]
              have : (x + (x + (y - x))) * (x + (x + (y - x))) =
                  4 * (x * (x + (y - x))) + (y - x) * (y - x) := by
                simp only [Nat.add_mul, Nat.mul_add]
                have hc : (y - x) * x = x * (y - x) := Nat.mul_comm _ _
                omega
              rw [this, ← hy]
            · simp only [hxy, ↓reduceIte]
              have hx : x = y + (x - y) := (Nat.add_sub_of_le (Nat.le_of_not_ge hxy)).symm
              conv => lhs; rw [hx]
              have : (y + (x - y) + y) * (y + (x - y) + y) =
                  4 * ((y + (x - y)) * y) + (x - y) * (x - y) := by
                simp only [Nat.add_mul, Nat.mul_add]
                have hc : y * (x - y) = (x - y) * y := Nat.mul_comm _ _
                omega
              rw [this, ← hx]
          have h4kN : 4 * (u * p * (v * q)) = 4 * k * N := by
            rw [← hpq]; dsimp only [k]; ac_rfl
          rw [← h4kN]
          exact hid (u * p) (v * q)
        let a0 := ceilSqrt (4 * k * N)
        have ha0_le : a0 ≤ a := ceilSqrt_le_of_le_sq (by omega)
        let t := a - a0
        have ha_eq : a = a0 + t := (Nat.add_sub_of_le ha0_le).symm
        have ht_le : t ≤ Nat.sqrt (N / (16 * k * cbrt N * cbrt N)) := by
          have hden_pos : 0 < 16 * k * cbrt N * cbrt N :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk1) hB1) hB1
          rw [le_sqrt_iff, Nat.le_div_iff_mul_le hden_pos]
          have ha0_sq : 4 * k * N ≤ a0 * a0 := le_ceilSqrt_sq (4 * k * N)
          have h2a0t : 2 * a0 * t ≤ b * b := by
            have hexp : a * a = a0 * a0 + 2 * a0 * t + t * t := by
              rw [ha_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
              have hc : t * a0 = a0 * t := Nat.mul_comm t a0
              have h2 : 2 * a0 * t = a0 * t + a0 * t := by rw [Nat.two_mul, Nat.add_mul]
              omega
            omega
          have h16 : (16 * k * cbrt N * cbrt N * (t * t)) * N ≤ N * N := by
            have h4sq : 16 * k * N ≤ 4 * (a0 * a0) := by
              have : 16 * k * N = 4 * (4 * k * N) := by
                have h44 : 16 = 4 * 4 := rfl; rw [h44]; ac_rfl
              rw [this]; exact Nat.mul_le_mul_left 4 ha0_sq
            have hstep1 : 16 * k * N * (cbrt N * cbrt N * (t * t)) ≤ 4 * (a0 * a0) * (cbrt N * cbrt N * (t * t)) :=
              Nat.mul_le_mul_right _ h4sq
            have hstep2 : 4 * (a0 * a0) * (cbrt N * cbrt N * (t * t)) =
                (cbrt N * (2 * a0 * t)) * (cbrt N * (2 * a0 * t)) := by
              have h22 : 4 = 2 * 2 := rfl; rw [h22]; ac_rfl
            have hstep3 : cbrt N * (2 * a0 * t) ≤ N :=
              Nat.le_trans (Nat.mul_le_mul_left (cbrt N) h2a0t) happrox
            have hstep4 : (cbrt N * (2 * a0 * t)) * (cbrt N * (2 * a0 * t)) ≤ N * N :=
              Nat.mul_le_mul hstep3 hstep3
            have hrew : (16 * k * cbrt N * cbrt N * (t * t)) * N =
                16 * k * N * (cbrt N * cbrt N * (t * t)) := by ac_rfl
            omega
          have hcancel := Nat.le_of_mul_le_mul_right h16 (by omega : 0 < N)
          have hcomm : t * t * (16 * k * cbrt N * cbrt N) = 16 * k * cbrt N * cbrt N * (t * t) := Nat.mul_comm _ _
          omega
        have hdiff_eq : (a0 + t) * (a0 + t) - 4 * k * N = b * b := by
          rw [← ha_eq, ha_sq]; omega
        have hsqrt_b : Nat.sqrt ((a0 + t) * (a0 + t) - 4 * k * N) = b := by
          rw [hdiff_eq]; exact sqrt_sq b
        have hu_lt_p : u < p := by
          have : u ≤ u * v := Nat.le_mul_of_pos_right u hv1
          omega
        have hv_lt_p : v < p := by
          have : v ≤ u * v := Nat.le_mul_of_pos_left v hu1
          omega
        have hgcd := lehman_gcd_nontrivial hp hq hpq h2p hpleq hu1 hv1 hu_lt_p hv_lt_p
        have hcontra := hout.2.2 hd2N k hk1 hkB t ht_le (by rw [hsqrt_b, hdiff_eq])
        rw [hsqrt_b, ← ha_eq] at hcontra
        exact hcontra hgcd
    · intro hprime
      rcases hprime.2 p2.1 hout.2.1.2.2 with h1 | hN_eq
      · exfalso; have hgt : 1 < p2.1 := hout.2.1.1; omega
      · exact hN_eq

#print axioms lehman_factor_theorem

end ClearSpring.LehmanFactor
