module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Fast Algebraic Conway Nim-Multiplication on `< 4096`

Constructs the Fermat 2-power tower `nm2 → nm4 → nm16 → nm256 → nm65536` in pure Lean 4
(zero Mathlib imports, zero `native_decide`) and proves Conway's `mex` characterization:
* `nm65536_not_excluded`: for `a, b < 4096` and `a' < a, b' < b`,
  `nm65536 a b ≠ (nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b'`.
* `nm65536_lt_attained`: for `a, b < 4096` and `z < nm65536 a b`, there exist `a' < a, b' < b`
  with `z = (nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b'`.
-/

@[expose] public section

namespace NimField

/-! ## Basic bitwise & XOR helpers -/

theorem xor_comm' (a b : Nat) : a ^^^ b = b ^^^ a := Nat.xor_comm a b
theorem xor_assoc' (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := Nat.xor_assoc a b c
theorem xor_self' (a : Nat) : a ^^^ a = 0 := Nat.xor_self a
theorem xor_zero' (a : Nat) : a ^^^ 0 = a := Nat.xor_zero a
theorem zero_xor' (a : Nat) : 0 ^^^ a = a := Nat.zero_xor a

theorem xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    exact this
  · intro h; subst h; exact Nat.xor_self a

theorem xor_lt_pow2 {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ^^^ b < 2 ^ k :=
  Nat.xor_lt_two_pow ha hb

theorem testBit_eq_false_of_lt_pow2 {a k i : Nat} (ha : a < 2 ^ k) (hi : k ≤ i) :
    a.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hi)

theorem add_mul_pow2_xor {k a1 a0 b1 b0 : Nat} (ha0 : a0 < 2 ^ k) (hb0 : b0 < 2 ^ k) :
    (a1 * 2 ^ k + a0) ^^^ (b1 * 2 ^ k + b0) = (a1 ^^^ b1) * 2 ^ k + (a0 ^^^ b0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hL : ∀ x y, y < 2 ^ k → (x * 2 ^ k + y).testBit i =
      if i < k then y.testBit i else x.testBit (i - k) := by
    intro x y hy
    rw [Nat.mul_comm x (2 ^ k), Nat.testBit_two_pow_mul_add _ hy]
  rw [Nat.testBit_xor, hL a1 a0 ha0, hL b1 b0 hb0, hL (a1 ^^^ b1) (a0 ^^^ b0) (xor_lt_pow2 ha0 hb0)]
  by_cases hi : i < k
  · simp [hi, Nat.testBit_xor]
  · simp [hi, Nat.testBit_xor]

theorem mul_pow2_add_div {k a1 a0 : Nat} (ha0 : a0 < 2 ^ k) :
    (a1 * 2 ^ k + a0) / 2 ^ k = a1 := by
  rw [Nat.mul_comm a1 (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha0, Nat.add_zero]

theorem mul_pow2_add_mod {k a1 a0 : Nat} (ha0 : a0 < 2 ^ k) :
    (a1 * 2 ^ k + a0) % 2 ^ k = a0 := by
  rw [Nat.mul_comm a1 (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]

theorem testBit_top_of_lt {n x : Nat} (hx : x < 2 ^ (n + 1)) :
    x.testBit n = decide (2 ^ n ≤ x) := by
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.lt_or_ge x (2 ^ n) with hlt | hge
  · rw [Nat.div_eq_of_lt hlt]
    have hnot : ¬ (2 ^ n ≤ x) := Nat.not_le_of_gt hlt
    simp [hnot]
  · have h1 : 1 ≤ x / 2 ^ n := Nat.div_pos hge (Nat.two_pow_pos n)
    have h2 : x / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
    have heq : x / 2 ^ n = 1 := by omega
    rw [heq]
    simp [hge]

theorem exists_highest_diff_bit : ∀ {n z x : Nat}, z < 2 ^ n → x < 2 ^ n → z < x →
    ∃ k < n, (∀ i, k < i → (x ^^^ z).testBit i = false) ∧
      (x ^^^ z).testBit k = true ∧ x.testBit k = true ∧ z.testBit k = false
  | 0, z, x, hz, hx, hzx => by omega
  | n + 1, z, x, hz, hx, hzx => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hxtop := testBit_top_of_lt hx
    have hztop := testBit_top_of_lt hz
    if htop : x.testBit n = z.testBit n then
      have hx_div : x / 2 ^ n = z / 2 ^ n := by
        rw [hxtop, hztop] at htop
        rcases Nat.lt_or_ge x (2 ^ n) with hxl | hxg <;>
        rcases Nat.lt_or_ge z (2 ^ n) with hzl | hzg
        · rw [Nat.div_eq_of_lt hxl, Nat.div_eq_of_lt hzl]
        · omega
        · have : decide (2 ^ n ≤ x) = true := by simp [hxg]
          have : decide (2 ^ n ≤ z) = false := by simp [Nat.not_le_of_gt hzl]
          rw [‹decide (2 ^ n ≤ x) = true›, ‹decide (2 ^ n ≤ z) = false›] at htop
          exact Bool.noConfusion htop
        · have hx1 : 1 ≤ x / 2 ^ n := Nat.div_pos hxg (Nat.two_pow_pos n)
          have hx2 : x / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
          have hz1 : 1 ≤ z / 2 ^ n := Nat.div_pos hzg (Nat.two_pow_pos n)
          have hz2 : z / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
          omega
      have hmod_lt : z % 2 ^ n < x % 2 ^ n := by
        have hx_eq := Nat.div_add_mod x (2 ^ n)
        have hz_eq := Nat.div_add_mod z (2 ^ n)
        rw [hx_div] at hx_eq
        omega
      obtain ⟨k, hkn, hall, hxk, hxbit, hzbit⟩ :=
        exists_highest_diff_bit (Nat.mod_lt z (Nat.two_pow_pos n)) (Nat.mod_lt x (Nat.two_pow_pos n)) hmod_lt
      refine ⟨k, Nat.lt_trans hkn (Nat.lt_succ_self n), ?_, ?_, ?_, ?_⟩
      · intro i hi
        if hin : i < n then
          have h1 := hall i hi
          rw [Nat.testBit_xor] at h1 ⊢
          rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simpa [hin] using h1
        else if hieq : i = n then
          subst hieq; rw [Nat.testBit_xor, htop, Bool.xor_self]
        else
          rw [Nat.testBit_xor,
              testBit_eq_false_of_lt_pow2 hx (by omega),
              testBit_eq_false_of_lt_pow2 hz (by omega)]
          rfl
      · rw [Nat.testBit_xor] at hxk ⊢
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hxk
        simpa [hkn] using hxk
      · rw [Nat.testBit_mod_two_pow] at hxbit; simpa [hkn] using hxbit
      · rw [Nat.testBit_mod_two_pow] at hzbit; simpa [hkn] using hzbit
    else
      have hxb : x.testBit n = true := by
        rw [hxtop]
        rcases Nat.lt_or_ge x (2 ^ n) with hxl | hxg
        · exfalso
          have hzl : z < 2 ^ n := Nat.lt_trans hzx hxl
          apply htop
          rw [hxtop, hztop]
          simp [Nat.not_le_of_gt hxl, Nat.not_le_of_gt hzl]
        · simp [hxg]
      have hzb : z.testBit n = false := by
        cases h : z.testBit n
        · rfl
        · exfalso; exact htop (hxb.trans h.symm)
      refine ⟨n, Nat.lt_succ_self n, ?_, ?_, hxb, hzb⟩
      · intro i hi
        rw [Nat.testBit_xor,
            testBit_eq_false_of_lt_pow2 hx (by omega),
            testBit_eq_false_of_lt_pow2 hz (by omega)]
        rfl
      · rw [Nat.testBit_xor, hxb, hzb]; rfl

theorem lt_of_highest_bit_true : ∀ {n a b : Nat}, a < 2 ^ n → b < 2 ^ n →
    (∃ k < n, (∀ i, k < i → a.testBit i = b.testBit i) ∧
      a.testBit k = false ∧ b.testBit k = true) → a < b
  | 0, _, _, _, _, ⟨k, hk, _⟩ => by omega
  | n + 1, a, b, ha, hb, ⟨k, hkn, hall, hak, hbk⟩ => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    if hk_eq : k = n then
      subst hk_eq
      have ha_top := testBit_top_of_lt ha
      have hb_top := testBit_top_of_lt hb
      rw [hak] at ha_top
      rw [hbk] at hb_top
      have ha_lt : a < 2 ^ k := by
        rcases Nat.lt_or_ge a (2 ^ k) with h | h
        · exact h
        · simp [h] at ha_top
      have hb_ge : 2 ^ k ≤ b := by
        rcases Nat.lt_or_ge b (2 ^ k) with h | h
        · simp [Nat.not_le_of_gt h] at hb_top
        · exact h
      omega
    else
      have hk_lt : k < n := by omega
      have htop : a.testBit n = b.testBit n := hall n hk_lt
      have ha_top := testBit_top_of_lt ha
      have hb_top := testBit_top_of_lt hb
      have hdiv : a / 2 ^ n = b / 2 ^ n := by
        rw [ha_top, hb_top] at htop
        rcases Nat.lt_or_ge a (2 ^ n) with hal | hag <;>
        rcases Nat.lt_or_ge b (2 ^ n) with hbl | hbg
        · rw [Nat.div_eq_of_lt hal, Nat.div_eq_of_lt hbl]
        · have : decide (2 ^ n ≤ a) = false := by simp [Nat.not_le_of_gt hal]
          have : decide (2 ^ n ≤ b) = true := by simp [hbg]
          rw [‹decide (2 ^ n ≤ a) = false›, ‹decide (2 ^ n ≤ b) = true›] at htop
          exact Bool.noConfusion htop
        · have : decide (2 ^ n ≤ a) = true := by simp [hag]
          have : decide (2 ^ n ≤ b) = false := by simp [Nat.not_le_of_gt hbl]
          rw [‹decide (2 ^ n ≤ a) = true›, ‹decide (2 ^ n ≤ b) = false›] at htop
          exact Bool.noConfusion htop
        · have ha1 : 1 ≤ a / 2 ^ n := Nat.div_pos hag (Nat.two_pow_pos n)
          have ha2 : a / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
          have hb1 : 1 ≤ b / 2 ^ n := Nat.div_pos hbg (Nat.two_pow_pos n)
          have hb2 : b / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
          omega
      have hmod : a % 2 ^ n < b % 2 ^ n := by
        apply lt_of_highest_bit_true (Nat.mod_lt a (Nat.two_pow_pos n)) (Nat.mod_lt b (Nat.two_pow_pos n))
        refine ⟨k, hk_lt, ?_, ?_, ?_⟩
        · intro i hi
          if hin : i < n then
            rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp [hin, hall i hi]
          else
            rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp [hin]
        · rw [Nat.testBit_mod_two_pow]; simp [hk_lt, hak]
        · rw [Nat.testBit_mod_two_pow]; simp [hk_lt, hbk]
      have ha_eq := Nat.div_add_mod a (2 ^ n)
      have hb_eq := Nat.div_add_mod b (2 ^ n)
      rw [hdiv] at ha_eq
      omega

theorem xor_lt_self_of_bit {n a d k : Nat} (ha : a < 2 ^ n) (hd : d < 2 ^ n) (hkn : k < n)
    (hall : ∀ i, k < i → d.testBit i = false) (hdk : d.testBit k = true) (hak : a.testBit k = true) :
    a ^^^ d < a := by
  apply lt_of_highest_bit_true (xor_lt_pow2 ha hd) ha
  refine ⟨k, hkn, ?_, ?_, hak⟩
  · intro i hi; rw [Nat.testBit_xor, hall i hi, Bool.xor_false]
  · rw [Nat.testBit_xor, hak, hdk]; rfl

theorem xor_lt_of_lt_xor2 {n a b z : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hz : z < a ^^^ b) :
    (b ^^^ z < a) ∨ (a ^^^ z < b) := by
  have hab : a ^^^ b < 2 ^ n := xor_lt_pow2 ha hb
  have hz_lt : z < 2 ^ n := Nat.lt_trans hz hab
  obtain ⟨k, hkn, hall, hdk, hxbit, _⟩ := exists_highest_diff_bit hz_lt hab hz
  have hd_lt : (a ^^^ b) ^^^ z < 2 ^ n := xor_lt_pow2 hab hz_lt
  rw [Nat.testBit_xor] at hxbit
  cases h1 : a.testBit k
  · rw [h1, Bool.false_xor] at hxbit
    right
    have heq : b ^^^ ((a ^^^ b) ^^^ z) = a ^^^ z := by
      rw [← Nat.xor_assoc, Nat.xor_comm b (a ^^^ b), Nat.xor_assoc a b b, Nat.xor_self, Nat.xor_zero]
    rw [← heq]
    exact xor_lt_self_of_bit hb hd_lt hkn hall hdk hxbit
  · left
    have heq : a ^^^ ((a ^^^ b) ^^^ z) = b ^^^ z := by
      rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [← heq]
    exact xor_lt_self_of_bit ha hd_lt hkn hall hdk h1

theorem xor_lt_of_lt_xor3 {n a b c z : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hc : c < 2 ^ n)
    (hz : z < (a ^^^ b) ^^^ c) :
    ((b ^^^ c) ^^^ z < a) ∨ ((a ^^^ c) ^^^ z < b) ∨ ((a ^^^ b) ^^^ z < c) := by
  have hab : a ^^^ b < 2 ^ n := xor_lt_pow2 ha hb
  rcases xor_lt_of_lt_xor2 hab hc hz with h1 | h2
  · -- c ^^^ z < a ^^^ b
    rcases xor_lt_of_lt_xor2 ha hb h1 with h1a | h1b
    · left; simpa [Nat.xor_assoc] using h1a
    · right; left; simpa [Nat.xor_assoc] using h1b
  · right; right; exact h2

/-! ## Level 1: Fermat 2-power tower `nm2 → nm4 → nm16 → nm256 → nm65536` -/

def nm2 (a b : Nat) : Nat := if a == 1 && b == 1 then 1 else 0

def doubleMul (F half : Nat) (mul : Nat → Nat → Nat) (a b : Nat) : Nat :=
  ((mul (a / F) (b / F) ^^^ mul (a / F) (b % F)) ^^^ mul (a % F) (b / F)) * F +
  (mul (mul (a / F) (b / F)) half ^^^ mul (a % F) (b % F))

def nm4 : Nat → Nat → Nat := doubleMul 2 1 nm2
def nm16 : Nat → Nat → Nat := doubleMul 4 2 nm4
def nm256 : Nat → Nat → Nat := doubleMul 16 8 nm16
def nm65536 : Nat → Nat → Nat := doubleMul 256 128 nm256

/-! ## `Fin 16` Field & Mex Properties (verified in milliseconds by `decide`) -/

def nm16Fast (a b : Nat) : Nat :=
  match a with
  | 0 => match b with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | _ => 0
  | 1 => match b with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9 | 10 => 10 | 11 => 11 | 12 => 12 | 13 => 13 | 14 => 14 | 15 => 15 | _ => 0
  | 2 => match b with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 8 | 5 => 10 | 6 => 11 | 7 => 9 | 8 => 12 | 9 => 14 | 10 => 15 | 11 => 13 | 12 => 4 | 13 => 6 | 14 => 7 | 15 => 5 | _ => 0
  | 3 => match b with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 12 | 5 => 15 | 6 => 13 | 7 => 14 | 8 => 4 | 9 => 7 | 10 => 5 | 11 => 6 | 12 => 8 | 13 => 11 | 14 => 9 | 15 => 10 | _ => 0
  | 4 => match b with | 0 => 0 | 1 => 4 | 2 => 8 | 3 => 12 | 4 => 6 | 5 => 2 | 6 => 14 | 7 => 10 | 8 => 11 | 9 => 15 | 10 => 3 | 11 => 7 | 12 => 13 | 13 => 9 | 14 => 5 | 15 => 1 | _ => 0
  | 5 => match b with | 0 => 0 | 1 => 5 | 2 => 10 | 3 => 15 | 4 => 2 | 5 => 7 | 6 => 8 | 7 => 13 | 8 => 3 | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 1 | 13 => 4 | 14 => 11 | 15 => 14 | _ => 0
  | 6 => match b with | 0 => 0 | 1 => 6 | 2 => 11 | 3 => 13 | 4 => 14 | 5 => 8 | 6 => 5 | 7 => 3 | 8 => 7 | 9 => 1 | 10 => 12 | 11 => 10 | 12 => 9 | 13 => 15 | 14 => 2 | 15 => 4 | _ => 0
  | 7 => match b with | 0 => 0 | 1 => 7 | 2 => 9 | 3 => 14 | 4 => 10 | 5 => 13 | 6 => 3 | 7 => 4 | 8 => 15 | 9 => 8 | 10 => 6 | 11 => 1 | 12 => 5 | 13 => 2 | 14 => 12 | 15 => 11 | _ => 0
  | 8 => match b with | 0 => 0 | 1 => 8 | 2 => 12 | 3 => 4 | 4 => 11 | 5 => 3 | 6 => 7 | 7 => 15 | 8 => 13 | 9 => 5 | 10 => 1 | 11 => 9 | 12 => 6 | 13 => 14 | 14 => 10 | 15 => 2 | _ => 0
  | 9 => match b with | 0 => 0 | 1 => 9 | 2 => 14 | 3 => 7 | 4 => 15 | 5 => 6 | 6 => 1 | 7 => 8 | 8 => 5 | 9 => 12 | 10 => 11 | 11 => 2 | 12 => 10 | 13 => 3 | 14 => 4 | 15 => 13 | _ => 0
  | 10 => match b with | 0 => 0 | 1 => 10 | 2 => 15 | 3 => 5 | 4 => 3 | 5 => 9 | 6 => 12 | 7 => 6 | 8 => 1 | 9 => 11 | 10 => 14 | 11 => 4 | 12 => 2 | 13 => 8 | 14 => 13 | 15 => 7 | _ => 0
  | 11 => match b with | 0 => 0 | 1 => 11 | 2 => 13 | 3 => 6 | 4 => 7 | 5 => 12 | 6 => 10 | 7 => 1 | 8 => 9 | 9 => 2 | 10 => 4 | 11 => 15 | 12 => 14 | 13 => 5 | 14 => 3 | 15 => 8 | _ => 0
  | 12 => match b with | 0 => 0 | 1 => 12 | 2 => 4 | 3 => 8 | 4 => 13 | 5 => 1 | 6 => 9 | 7 => 5 | 8 => 6 | 9 => 10 | 10 => 2 | 11 => 14 | 12 => 11 | 13 => 7 | 14 => 15 | 15 => 3 | _ => 0
  | 13 => match b with | 0 => 0 | 1 => 13 | 2 => 6 | 3 => 11 | 4 => 9 | 5 => 4 | 6 => 15 | 7 => 2 | 8 => 14 | 9 => 3 | 10 => 8 | 11 => 5 | 12 => 7 | 13 => 10 | 14 => 1 | 15 => 12 | _ => 0
  | 14 => match b with | 0 => 0 | 1 => 14 | 2 => 7 | 3 => 9 | 4 => 5 | 5 => 11 | 6 => 2 | 7 => 12 | 8 => 10 | 9 => 4 | 10 => 13 | 11 => 3 | 12 => 15 | 13 => 1 | 14 => 8 | 15 => 6 | _ => 0
  | 15 => match b with | 0 => 0 | 1 => 15 | 2 => 5 | 3 => 10 | 4 => 1 | 5 => 14 | 6 => 4 | 7 => 11 | 8 => 2 | 9 => 13 | 10 => 7 | 11 => 8 | 12 => 3 | 13 => 12 | 14 => 6 | 15 => 9 | _ => 0
  | _ => 0

theorem nm16_eq_fast : ∀ a b : Fin 16, nm16 a.val b.val = nm16Fast a.val b.val := by decide

def inv16 (a : Nat) : Nat :=
  match a with
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 15 | 5 => 12 | 6 => 9 | 7 => 11
  | 8 => 10 | 9 => 6 | 10 => 8 | 11 => 7 | 12 => 5 | 13 => 14 | 14 => 13 | 15 => 4
  | _ => 0

def sqrt16 (a : Nat) : Nat :=
  match a with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 7 | 5 => 6 | 6 => 4 | 7 => 5
  | 8 => 14 | 9 => 15 | 10 => 13 | 11 => 12 | 12 => 9 | 13 => 8 | 14 => 10 | 15 => 11
  | _ => 0

def quad16 (t : Nat) : Nat :=
  match t with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 10 | 5 => 8 | 6 => 14 | 7 => 12
  | _ => 0

theorem nm16_lt_fin : ∀ a b : Fin 16, nm16 a.val b.val < 16 := by decide
theorem nm16_comm_fin : ∀ a b : Fin 16, nm16 a.val b.val = nm16 b.val a.val := by decide
theorem nm16_assoc_fin : ∀ a b c : Fin 16,
    nm16 (nm16 a.val b.val) c.val = nm16 a.val (nm16 b.val c.val) := by decide
theorem nm16_xor_left_fin : ∀ a b c : Fin 16,
    nm16 (a.val ^^^ b.val) c.val = nm16 a.val c.val ^^^ nm16 b.val c.val := by decide
theorem nm16_zero_left_fin : ∀ b : Fin 16, nm16 0 b.val = 0 := by decide
theorem nm16_one_left_fin : ∀ b : Fin 16, nm16 1 b.val = b.val := by decide
theorem nm16_no_zero_div_fin : ∀ a b : Fin 16, a.val ≠ 0 → b.val ≠ 0 → nm16 a.val b.val ≠ 0 := by decide
theorem inv16_lt_fin : ∀ a : Fin 16, inv16 a.val < 16 := by decide
theorem nm16_inv_fin : ∀ a : Fin 16, a.val ≠ 0 → nm16 a.val (inv16 a.val) = 1 := by decide
theorem sqrt16_lt_fin : ∀ a : Fin 16, sqrt16 a.val < 16 := by decide
theorem nm16_sqrt_fin : ∀ a : Fin 16, nm16 (sqrt16 a.val) (sqrt16 a.val) = a.val := by decide
theorem quad16_lt_fin : ∀ t : Fin 8, quad16 t.val < 16 := by decide
theorem nm16_quad_fin : ∀ t : Fin 8, nm16 (quad16 t.val) (quad16 t.val) ^^^ quad16 t.val = t.val := by decide
theorem nm16_quad_lt8_fin : ∀ x : Fin 16, nm16 x.val x.val ^^^ x.val < 8 := by decide
def findPair (P : Nat → Nat → Bool) (a b : Nat) : Nat × Nat :=
  let rec goA : Nat → Nat × Nat
    | 0 => (0, 0)
    | i + 1 =>
      let rec goB : Nat → Option Nat
        | 0 => none
        | j + 1 => if P i j then some j else goB j
      match goB b with
      | some j => (i, j)
      | none => goA i
  goA a

def findAttained16 (a b z : Nat) : Nat × Nat :=
  findPair (fun a' b' => nm16Fast (a ^^^ a') (b ^^^ b') == nm16Fast a b ^^^ z) a b

def findHalfTrace16 (a b w : Nat) : Nat × Nat :=
  let target := nm16Fast (nm16Fast a b) 8 ^^^ w
  findPair (fun a' b' => 8 ≤ nm16Fast target (inv16 (nm16Fast (a ^^^ a') (b ^^^ b')))) a b

theorem findAttained16_ok : ∀ a b z : Fin 16, z.val < nm16Fast a.val b.val →
    let p := findAttained16 a.val b.val z.val
    p.1 < a.val ∧ p.2 < b.val ∧ nm16Fast (a.val ^^^ p.1) (b.val ^^^ p.2) = nm16Fast a.val b.val ^^^ z.val := by
  decide

theorem findHalfTrace16_ok : ∀ a b w : Fin 16, w.val < nm16Fast (nm16Fast a.val b.val) 8 →
    let p := findHalfTrace16 a.val b.val w.val
    p.1 < a.val ∧ p.2 < b.val ∧
      8 ≤ nm16Fast (nm16Fast (nm16Fast a.val b.val) 8 ^^^ w.val)
        (inv16 (nm16Fast (a.val ^^^ p.1) (b.val ^^^ p.2))) := by
  decide

theorem nm16_lt_attained_fin (a b z : Fin 16) (hz : z.val < nm16 a.val b.val) :
    ∃ a' b' : Fin 16, a'.val < a.val ∧ b'.val < b.val ∧
      nm16 (a.val ^^^ a'.val) (b.val ^^^ b'.val) = nm16 a.val b.val ^^^ z.val := by
  rw [nm16_eq_fast a b] at hz
  have h := findAttained16_ok a b z hz
  have hp1 : (findAttained16 a.val b.val z.val).1 < 16 := Nat.lt_trans h.1 a.isLt
  have hp2 : (findAttained16 a.val b.val z.val).2 < 16 := Nat.lt_trans h.2.1 b.isLt
  refine ⟨⟨(findAttained16 a.val b.val z.val).1, hp1⟩,
          ⟨(findAttained16 a.val b.val z.val).2, hp2⟩,
          h.1, h.2.1, ?_⟩
  rw [nm16_eq_fast ⟨a.val ^^^ (findAttained16 a.val b.val z.val).1, xor_lt_pow2 (k := 4) a.isLt hp1⟩
                   ⟨b.val ^^^ (findAttained16 a.val b.val z.val).2, xor_lt_pow2 (k := 4) b.isLt hp2⟩,
      nm16_eq_fast a b]
  exact h.2.2

theorem nm16_eq_fast' {a b : Nat} (ha : a < 16) (hb : b < 16) : nm16 a b = nm16Fast a b :=
  nm16_eq_fast ⟨a, ha⟩ ⟨b, hb⟩

theorem nm16_half_trace_fin (a b w : Fin 16) (hw : w.val < nm16 (nm16 a.val b.val) 8) :
    ∃ a' b' : Fin 16, a'.val < a.val ∧ b'.val < b.val ∧
      8 ≤ nm16 (nm16 (nm16 a.val b.val) 8 ^^^ w.val)
        (inv16 (nm16 (a.val ^^^ a'.val) (b.val ^^^ b'.val))) := by
  have hab : nm16 a.val b.val < 16 := nm16_lt_fin a b
  have hw' : w.val < nm16Fast (nm16Fast a.val b.val) 8 := by
    rw [nm16_eq_fast' hab (by omega), nm16_eq_fast' a.isLt b.isLt] at hw
    exact hw
  have h := findHalfTrace16_ok a b w hw'
  have hp1 : (findHalfTrace16 a.val b.val w.val).1 < 16 := Nat.lt_trans h.1 a.isLt
  have hp2 : (findHalfTrace16 a.val b.val w.val).2 < 16 := Nat.lt_trans h.2.1 b.isLt
  refine ⟨⟨(findHalfTrace16 a.val b.val w.val).1, hp1⟩,
          ⟨(findHalfTrace16 a.val b.val w.val).2, hp2⟩,
          h.1, h.2.1, ?_⟩
  have h1 : nm16 (nm16 a.val b.val) 8 < 16 := nm16_lt_fin ⟨nm16 a.val b.val, hab⟩ ⟨8, by omega⟩
  have h2 : nm16 (nm16 a.val b.val) 8 ^^^ w.val < 16 := xor_lt_pow2 (k := 4) h1 w.isLt
  have h3 : nm16 (a.val ^^^ (findHalfTrace16 a.val b.val w.val).1)
                 (b.val ^^^ (findHalfTrace16 a.val b.val w.val).2) < 16 :=
    nm16_lt_fin ⟨_, xor_lt_pow2 (k := 4) a.isLt hp1⟩ ⟨_, xor_lt_pow2 (k := 4) b.isLt hp2⟩
  have h4 : inv16 (nm16 (a.val ^^^ (findHalfTrace16 a.val b.val w.val).1)
                        (b.val ^^^ (findHalfTrace16 a.val b.val w.val).2)) < 16 :=
    inv16_lt_fin ⟨_, h3⟩
  rw [nm16_eq_fast' h2 h4, nm16_eq_fast' hab (by omega), nm16_eq_fast' a.isLt b.isLt,
      nm16_eq_fast' (xor_lt_pow2 (k := 4) a.isLt hp1) (xor_lt_pow2 (k := 4) b.isLt hp2)]
  exact h.2.2

-- Unwrapped Nat versions of Fin 16 lemmas
theorem nm16_lt {a b : Nat} (ha : a < 16) (hb : b < 16) : nm16 a b < 16 :=
  nm16_lt_fin ⟨a, ha⟩ ⟨b, hb⟩
theorem nm16_comm {a b : Nat} (ha : a < 16) (hb : b < 16) : nm16 a b = nm16 b a :=
  nm16_comm_fin ⟨a, ha⟩ ⟨b, hb⟩
theorem nm16_assoc {a b c : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    nm16 (nm16 a b) c = nm16 a (nm16 b c) :=
  nm16_assoc_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
theorem nm16_xor_left {a b c : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    nm16 (a ^^^ b) c = nm16 a c ^^^ nm16 b c :=
  nm16_xor_left_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
theorem nm16_xor_right {a b c : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    nm16 a (b ^^^ c) = nm16 a b ^^^ nm16 a c := by
  have hbc : b ^^^ c < 16 := xor_lt_pow2 (k := 4) hb hc
  rw [nm16_comm ha hbc, nm16_xor_left hb hc ha, nm16_comm hb ha, nm16_comm hc ha]
theorem nm16_zero_left {b : Nat} (hb : b < 16) : nm16 0 b = 0 := nm16_zero_left_fin ⟨b, hb⟩
theorem nm16_zero_right {a : Nat} (ha : a < 16) : nm16 a 0 = 0 := by
  rw [nm16_comm ha (by omega), nm16_zero_left ha]
theorem nm16_one_left {b : Nat} (hb : b < 16) : nm16 1 b = b := nm16_one_left_fin ⟨b, hb⟩
theorem nm16_one_right {a : Nat} (ha : a < 16) : nm16 a 1 = a := by
  rw [nm16_comm ha (by omega), nm16_one_left ha]
theorem nm16_no_zero_div {a b : Nat} (ha : a < 16) (hb : b < 16) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    nm16 a b ≠ 0 := nm16_no_zero_div_fin ⟨a, ha⟩ ⟨b, hb⟩ ha0 hb0
theorem inv16_lt {a : Nat} (ha : a < 16) : inv16 a < 16 := inv16_lt_fin ⟨a, ha⟩
theorem nm16_inv {a : Nat} (ha : a < 16) (ha0 : a ≠ 0) : nm16 a (inv16 a) = 1 :=
  nm16_inv_fin ⟨a, ha⟩ ha0
theorem sqrt16_lt {a : Nat} (ha : a < 16) : sqrt16 a < 16 := sqrt16_lt_fin ⟨a, ha⟩
theorem nm16_sqrt {a : Nat} (ha : a < 16) : nm16 (sqrt16 a) (sqrt16 a) = a :=
  nm16_sqrt_fin ⟨a, ha⟩
theorem quad16_lt {t : Nat} (ht : t < 8) : quad16 t < 16 := quad16_lt_fin ⟨t, ht⟩
theorem nm16_quad {t : Nat} (ht : t < 8) : nm16 (quad16 t) (quad16 t) ^^^ quad16 t = t :=
  nm16_quad_fin ⟨t, ht⟩
theorem nm16_quad_lt8 {x : Nat} (hx : x < 16) : nm16 x x ^^^ x < 8 :=
  nm16_quad_lt8_fin ⟨x, hx⟩

/-! ## Level 2: Algebraic Field & Mex Properties of `nm256` on `< 256` -/

theorem nm256_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : nm256 a b < 256 := by
  unfold nm256 doubleMul
  have ha1 : a / 16 < 16 := by omega
  have ha0 : a % 16 < 16 := by omega
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  have h1 : (nm16 (a / 16) (b / 16) ^^^ nm16 (a / 16) (b % 16)) ^^^ nm16 (a % 16) (b / 16) < 16 :=
    xor_lt_pow2 (k := 4) (xor_lt_pow2 (k := 4) (nm16_lt ha1 hb1) (nm16_lt ha1 hb0)) (nm16_lt ha0 hb1)
  have h2 : nm16 (nm16 (a / 16) (b / 16)) 8 ^^^ nm16 (a % 16) (b % 16) < 16 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt ha1 hb1) (by omega)) (nm16_lt ha0 hb0)
  omega

theorem nm256_comm {a b : Nat} (ha : a < 256) (hb : b < 256) : nm256 a b = nm256 b a := by
  unfold nm256 doubleMul
  have ha1 : a / 16 < 16 := by omega
  have ha0 : a % 16 < 16 := by omega
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  rw [nm16_comm ha1 hb1, nm16_comm ha1 hb0, nm16_comm ha0 hb1, nm16_comm ha0 hb0]
  rw [Nat.xor_assoc, Nat.xor_comm (nm16 (b % 16) (a / 16)), ← Nat.xor_assoc]

theorem nm256_div16 {a b : Nat} (ha : a < 256) (hb : b < 256) :
    nm256 a b / 16 = (nm16 (a / 16) (b / 16) ^^^ nm16 (a / 16) (b % 16)) ^^^ nm16 (a % 16) (b / 16) := by
  unfold nm256 doubleMul
  have hlo : nm16 (nm16 (a / 16) (b / 16)) 8 ^^^ nm16 (a % 16) (b % 16) < 2 ^ 4 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt (by omega) (by omega)) (by omega)) (nm16_lt (by omega) (by omega))
  exact mul_pow2_add_div (k := 4) hlo

theorem nm256_mod16 {a b : Nat} (ha : a < 256) (hb : b < 256) :
    nm256 a b % 16 = nm16 (nm16 (a / 16) (b / 16)) 8 ^^^ nm16 (a % 16) (b % 16) := by
  unfold nm256 doubleMul
  have hlo : nm16 (nm16 (a / 16) (b / 16)) 8 ^^^ nm16 (a % 16) (b % 16) < 2 ^ 4 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt (by omega) (by omega)) (by omega)) (nm16_lt (by omega) (by omega))
  exact mul_pow2_add_mod (k := 4) hlo

theorem nm256_parts {a1 a0 b1 b0 : Nat} (_ha1 : a1 < 16) (ha0 : a0 < 16) (_hb1 : b1 < 16) (hb0 : b0 < 16) :
    nm256 (a1 * 16 + a0) (b1 * 16 + b0) =
      ((nm16 a1 b1 ^^^ nm16 a1 b0) ^^^ nm16 a0 b1) * 16 + (nm16 (nm16 a1 b1) 8 ^^^ nm16 a0 b0) := by
  unfold nm256 doubleMul
  rw [mul_pow2_add_div (k := 4) ha0, mul_pow2_add_mod (k := 4) ha0,
      mul_pow2_add_div (k := 4) hb0, mul_pow2_add_mod (k := 4) hb0]

theorem nm256_xor_left {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    nm256 (a ^^^ b) c = nm256 a c ^^^ nm256 b c := by
  have ha_eq : a = (a / 16) * 16 + a % 16 := by omega
  have hb_eq : b = (b / 16) * 16 + b % 16 := by omega
  have hc_eq : c = (c / 16) * 16 + c % 16 := by omega
  have ha1 : a / 16 < 16 := by omega
  have ha0 : a % 16 < 16 := by omega
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  have hc1 : c / 16 < 16 := by omega
  have hc0 : c % 16 < 16 := by omega
  have hxab : a ^^^ b = ((a / 16) ^^^ (b / 16)) * 16 + ((a % 16) ^^^ (b % 16)) := by
    conv => lhs; rw [ha_eq, hb_eq]
    exact add_mul_pow2_xor (k := 4) ha0 hb0
  rw [hxab]
  conv => rhs; rw [ha_eq, hb_eq, hc_eq]
  conv => lhs; rw [hc_eq]
  rw [nm256_parts (xor_lt_pow2 (k := 4) ha1 hb1) (xor_lt_pow2 (k := 4) ha0 hb0) hc1 hc0,
      nm256_parts ha1 ha0 hc1 hc0, nm256_parts hb1 hb0 hc1 hc0]
  have hloA : nm16 (nm16 (a / 16) (c / 16)) 8 ^^^ nm16 (a % 16) (c % 16) < 2 ^ 4 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt ha1 hc1) (by omega)) (nm16_lt ha0 hc0)
  have hloB : nm16 (nm16 (b / 16) (c / 16)) 8 ^^^ nm16 (b % 16) (c % 16) < 2 ^ 4 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt hb1 hc1) (by omega)) (nm16_lt hb0 hc0)
  rw [add_mul_pow2_xor (k := 4) hloA hloB]
  rw [nm16_xor_left ha1 hb1 hc1, nm16_xor_left ha1 hb1 hc0, nm16_xor_left ha0 hb0 hc1,
      nm16_xor_left ha0 hb0 hc0, nm16_xor_left (nm16_lt ha1 hc1) (nm16_lt hb1 hc1) (by omega)]
  congr 1
  · congr 1
    -- XOR rearrange
    ac_rfl
  · ac_rfl

theorem nm256_xor_right {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    nm256 a (b ^^^ c) = nm256 a b ^^^ nm256 a c := by
  have hbc : b ^^^ c < 256 := xor_lt_pow2 (k := 8) hb hc
  rw [nm256_comm ha hbc, nm256_xor_left hb hc ha, nm256_comm hb ha, nm256_comm hc ha]

theorem nm256_zero_left {b : Nat} (hb : b < 256) : nm256 0 b = 0 := by
  unfold nm256 doubleMul
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  simp [nm16_zero_left hb1, nm16_zero_left hb0, nm16_zero_left (by omega : 8 < 16)]

theorem nm256_zero_right {a : Nat} (ha : a < 256) : nm256 a 0 = 0 := by
  rw [nm256_comm ha (by omega), nm256_zero_left ha]

theorem nm256_one_left {b : Nat} (hb : b < 256) : nm256 1 b = b := by
  unfold nm256 doubleMul
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  have h1 : (1 : Nat) / 16 = 0 := rfl
  have h2 : (1 : Nat) % 16 = 1 := rfl
  rw [h1, h2, nm16_zero_left hb1, nm16_zero_left hb0, nm16_zero_left (by omega : 8 < 16),
      nm16_one_left hb1, nm16_one_left hb0]
  simp only [Nat.zero_xor]
  omega

theorem nm256_one_right {a : Nat} (ha : a < 256) : nm256 a 1 = a := by
  rw [nm256_comm ha (by omega), nm256_one_left ha]

theorem nm256_assoc {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    nm256 (nm256 a b) c = nm256 a (nm256 b c) := by
  -- Prove by expanding into high/low nibbles via nm16 associativity & distributivity!
  have h8 : (8 : Nat) < 16 := by omega
  have ha1 : a / 16 < 16 := by omega
  have ha0 : a % 16 < 16 := by omega
  have hb1 : b / 16 < 16 := by omega
  have hb0 : b % 16 < 16 := by omega
  have hc1 : c / 16 < 16 := by omega
  have hc0 : c % 16 < 16 := by omega
  have hab := nm256_lt ha hb
  have hbc := nm256_lt hb hc
  -- Show both sides have equal / 16 and % 16!
  have hdiv : nm256 (nm256 a b) c / 16 = nm256 a (nm256 b c) / 16 := by
    rw [nm256_div16 hab hc, nm256_div16 ha hbc,
        nm256_div16 ha hb, nm256_mod16 ha hb, nm256_div16 hb hc, nm256_mod16 hb hc]
    -- Expand all nm16 over XOR
    have p1 := nm16_lt ha1 hb1
    have p2 := nm16_lt ha1 hb0
    have p3 := nm16_lt ha0 hb1
    have p4 := nm16_lt ha0 hb0
    have p5 := nm16_lt p1 h8
    have q1 := nm16_lt hb1 hc1
    have q2 := nm16_lt hb1 hc0
    have q3 := nm16_lt hb0 hc1
    have q4 := nm16_lt hb0 hc0
    have q5 := nm16_lt q1 h8
    rw [nm16_xor_left (xor_lt_pow2 (k := 4) p1 p2) p3 hc1, nm16_xor_left p1 p2 hc1,
        nm16_xor_left (xor_lt_pow2 (k := 4) p1 p2) p3 hc0, nm16_xor_left p1 p2 hc0,
        nm16_xor_left p5 p4 hc1,
        nm16_xor_right ha1 (xor_lt_pow2 (k := 4) q1 q2) q3, nm16_xor_right ha1 q1 q2,
        nm16_xor_right ha1 q5 q4,
        nm16_xor_right ha0 (xor_lt_pow2 (k := 4) q1 q2) q3, nm16_xor_right ha0 q1 q2]
    have hterm8 : nm16 (nm16 (nm16 (a / 16) (b / 16)) 8) (c / 16) =
        nm16 (a / 16) (nm16 (nm16 (b / 16) (c / 16)) 8) := by
      rw [nm16_assoc p1 h8 hc1, nm16_comm h8 hc1, ← nm16_assoc p1 hc1 h8,
          nm16_assoc ha1 hb1 hc1, nm16_assoc ha1 q1 h8]
    rw [hterm8, nm16_assoc ha1 hb1 hc1, nm16_assoc ha1 hb0 hc1, nm16_assoc ha0 hb1 hc1,
        nm16_assoc ha1 hb1 hc0, nm16_assoc ha1 hb0 hc0, nm16_assoc ha0 hb1 hc0,
        nm16_assoc ha0 hb0 hc1]
    ac_rfl
  have hmod : nm256 (nm256 a b) c % 16 = nm256 a (nm256 b c) % 16 := by
    rw [nm256_mod16 hab hc, nm256_mod16 ha hbc,
        nm256_div16 ha hb, nm256_mod16 ha hb, nm256_div16 hb hc, nm256_mod16 hb hc]
    have p1 := nm16_lt ha1 hb1
    have p2 := nm16_lt ha1 hb0
    have p3 := nm16_lt ha0 hb1
    have p4 := nm16_lt ha0 hb0
    have p5 := nm16_lt p1 h8
    have q1 := nm16_lt hb1 hc1
    have q2 := nm16_lt hb1 hc0
    have q3 := nm16_lt hb0 hc1
    have q4 := nm16_lt hb0 hc0
    have q5 := nm16_lt q1 h8
    rw [nm16_xor_left (xor_lt_pow2 (k := 4) p1 p2) p3 hc1, nm16_xor_left p1 p2 hc1,
        nm16_xor_left (xor_lt_pow2 (k := 4) (nm16_lt p1 hc1) (nm16_lt p2 hc1)) (nm16_lt p3 hc1) h8,
        nm16_xor_left (nm16_lt p1 hc1) (nm16_lt p2 hc1) h8,
        nm16_xor_left p5 p4 hc0,
        nm16_xor_right ha1 (xor_lt_pow2 (k := 4) q1 q2) q3, nm16_xor_right ha1 q1 q2,
        nm16_xor_left (xor_lt_pow2 (k := 4) (nm16_lt ha1 q1) (nm16_lt ha1 q2)) (nm16_lt ha1 q3) h8,
        nm16_xor_left (nm16_lt ha1 q1) (nm16_lt ha1 q2) h8,
        nm16_xor_right ha0 q5 q4]
    rw [nm16_assoc ha1 hb1 hc1, nm16_assoc ha1 hb0 hc1, nm16_assoc ha0 hb1 hc1,
        nm16_assoc ha0 hb0 hc0, nm16_assoc p1 h8 hc0, nm16_comm h8 hc0, ← nm16_assoc p1 hc0 h8,
        nm16_assoc ha1 hb1 hc0, nm16_assoc ha0 q1 h8]
    ac_rfl
  omega

theorem nm256_of_lt16 {a b : Nat} (ha : a < 16) (hb : b < 16) : nm256 a b = nm16 a b := by
  unfold nm256 doubleMul
  have ha1 : a / 16 = 0 := Nat.div_eq_of_lt ha
  have ha0 : a % 16 = a := Nat.mod_eq_of_lt ha
  have hb1 : b / 16 = 0 := Nat.div_eq_of_lt hb
  have hb0 : b % 16 = b := Nat.mod_eq_of_lt hb
  rw [ha1, ha0, hb1, hb0, nm16_zero_left (by omega : 0 < 16), nm16_zero_left hb,
      nm16_zero_right ha, nm16_zero_left (by omega : 8 < 16)]
  simp

theorem nm256_mul_128_of_lt16 {a : Nat} (ha : a < 16) : nm256 a 128 = nm16 a 8 * 16 := by
  unfold nm256 doubleMul
  have ha1 : a / 16 = 0 := Nat.div_eq_of_lt ha
  have ha0 : a % 16 = a := Nat.mod_eq_of_lt ha
  have hb1 : (128 : Nat) / 16 = 8 := rfl
  have hb0 : (128 : Nat) % 16 = 0 := rfl
  rw [ha1, ha0, hb1, hb0, nm16_zero_left (by omega : 8 < 16), nm16_zero_left (by omega : 0 < 16),
      nm16_zero_right ha, nm16_zero_left (by omega : 8 < 16)]
  simp

theorem nm256_no_zero_div {a b : Nat} (ha : a < 256) (hb : b < 256) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    nm256 a b ≠ 0 := by
  intro hzero
  have hdiv : nm256 a b / 16 = 0 := by rw [hzero]
  have hmod : nm256 a b % 16 = 0 := by rw [hzero]
  rw [nm256_div16 ha hb] at hdiv
  rw [nm256_mod16 ha hb] at hmod
  let a1 := a / 16
  let a0' := a % 16
  let b1 := b / 16
  let b0' := b % 16
  change (nm16 a1 b1 ^^^ nm16 a1 b0') ^^^ nm16 a0' b1 = 0 at hdiv
  change nm16 (nm16 a1 b1) 8 ^^^ nm16 a0' b0' = 0 at hmod
  have ha1lt : a1 < 16 := by omega
  have ha0lt : a0' < 16 := by omega
  have hb1lt : b1 < 16 := by omega
  have hb0lt : b0' < 16 := by omega
  by_cases ha1z : a1 = 0
  · have ha0nz : a0' ≠ 0 := by omega
    rw [ha1z, nm16_zero_left hb1lt, nm16_zero_left hb0lt, Nat.zero_xor, Nat.zero_xor] at hdiv
    rw [ha1z, nm16_zero_left hb1lt, nm16_zero_left (by omega : 8 < 16), Nat.zero_xor] at hmod
    by_cases hb1z : b1 = 0
    · exact nm16_no_zero_div ha0lt hb0lt ha0nz (by omega) hmod
    · exact nm16_no_zero_div ha0lt hb1lt ha0nz hb1z hdiv
  · by_cases hb1z : b1 = 0
    · have hb0nz : b0' ≠ 0 := by omega
      rw [hb1z, nm16_zero_right ha1lt, nm16_zero_right ha0lt, Nat.zero_xor, Nat.xor_zero] at hdiv
      exact nm16_no_zero_div ha1lt hb0lt ha1z hb0nz hdiv
    · -- Both a1 ≠ 0 and b1 ≠ 0; divide by a1 * b1 in F_16!
      let x := nm16 a0' (inv16 a1)
      let y := nm16 b0' (inv16 b1)
      have hxlt : x < 16 := nm16_lt ha0lt (inv16_lt ha1lt)
      have hylt : y < 16 := nm16_lt hb0lt (inv16_lt hb1lt)
      have ha0_eq : a0' = nm16 a1 x := by
        show a0' = nm16 a1 (nm16 a0' (inv16 a1))
        rw [nm16_comm ha0lt (inv16_lt ha1lt), ← nm16_assoc ha1lt (inv16_lt ha1lt) ha0lt,
            nm16_inv ha1lt ha1z, nm16_one_left ha0lt]
      have hb0_eq : b0' = nm16 b1 y := by
        show b0' = nm16 b1 (nm16 b0' (inv16 b1))
        rw [nm16_comm hb0lt (inv16_lt hb1lt), ← nm16_assoc hb1lt (inv16_lt hb1lt) hb0lt,
            nm16_inv hb1lt hb1z, nm16_one_left hb0lt]
      have hp11 : nm16 a1 b1 ≠ 0 := nm16_no_zero_div ha1lt hb1lt ha1z hb1z
      have hp11lt : nm16 a1 b1 < 16 := nm16_lt ha1lt hb1lt
      -- From hdiv: (a1*b1)*(1 ^^^ y ^^^ x) = 0 => y = x ^^^ 1
      have hdiv2 : nm16 (nm16 a1 b1) ((1 ^^^ y) ^^^ x) = 0 := by
        have hbx : nm16 (nm16 a1 b1) x = nm16 a0' b1 := by
          rw [nm16_comm ha1lt hb1lt, nm16_assoc hb1lt ha1lt hxlt, ← ha0_eq, nm16_comm hb1lt ha0lt]
        rw [nm16_xor_right hp11lt (xor_lt_pow2 (k := 4) (by omega) hylt) hxlt,
            nm16_xor_right hp11lt (by omega) hylt, nm16_one_right hp11lt,
            nm16_assoc ha1lt hb1lt hylt, ← hb0_eq, hbx]
        exact hdiv
      have h1yx : (1 ^^^ y) ^^^ x = 0 := by
        if hnz : (1 ^^^ y) ^^^ x = 0 then exact hnz
        else exfalso; exact nm16_no_zero_div hp11lt (xor_lt_pow2 (k := 4) (xor_lt_pow2 (k := 4) (by omega) hylt) hxlt) hp11 hnz hdiv2
      have hy_eq : y = x ^^^ 1 := by
        have := (xor_eq_zero_iff (1 ^^^ y) x).mp h1yx
        have h2 := congrArg (· ^^^ 1) this
        rw [Nat.xor_comm 1 y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
        exact h2
      -- From hmod: (a1*b1)*(8 ^^^ x*y) = 0 => x*y = 8 => x^2 ^^^ x = 8, impossible since < 8!
      have hmod2 : nm16 (nm16 a1 b1) (8 ^^^ nm16 x y) = 0 := by
        rw [nm16_xor_right hp11lt (by omega) (nm16_lt hxlt hylt)]
        have hxy : nm16 (nm16 a1 b1) (nm16 x y) = nm16 a0' b0' := by
          rw [ha0_eq, hb0_eq, nm16_assoc ha1lt hxlt (nm16_lt hb1lt hylt),
              ← nm16_assoc hxlt hb1lt hylt, nm16_comm hxlt hb1lt,
              nm16_assoc hb1lt hxlt hylt, ← nm16_assoc ha1lt hb1lt (nm16_lt hxlt hylt)]
        rw [hxy]; exact hmod
      have h8xy : 8 ^^^ nm16 x y = 0 := by
        if hnz : 8 ^^^ nm16 x y = 0 then exact hnz
        else exfalso; exact nm16_no_zero_div hp11lt (xor_lt_pow2 (k := 4) (by omega) (nm16_lt hxlt hylt)) hp11 hnz hmod2
      have hxy8 : nm16 x y = 8 := ((xor_eq_zero_iff 8 (nm16 x y)).mp h8xy).symm
      rw [hy_eq, nm16_xor_right hxlt hxlt (by omega), nm16_one_right hxlt] at hxy8
      have hlt8 := nm16_quad_lt8 hxlt
      omega

/-- Explicit inverse in `F_256 = F_16[X]/(X^2 + X + 8)`. -/
def inv256 (a : Nat) : Nat :=
  nm16 (a / 16) (inv16 ((nm16 (nm16 (a / 16) (a / 16)) 8 ^^^ nm16 (a / 16) (a % 16)) ^^^ nm16 (a % 16) (a % 16))) * 16 +
  nm16 (a / 16 ^^^ a % 16) (inv16 ((nm16 (nm16 (a / 16) (a / 16)) 8 ^^^ nm16 (a / 16) (a % 16)) ^^^ nm16 (a % 16) (a % 16)))

theorem inv256_lt {a : Nat} (ha : a < 256) : inv256 a < 256 := by
  unfold inv256
  have ha1 : a / 16 < 16 := by omega
  have ha0 : a % 16 < 16 := by omega
  have hnorm : (nm16 (nm16 (a / 16) (a / 16)) 8 ^^^ nm16 (a / 16) (a % 16)) ^^^ nm16 (a % 16) (a % 16) < 16 :=
    xor_lt_pow2 (k := 4) (xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt ha1 ha1) (by omega)) (nm16_lt ha1 ha0)) (nm16_lt ha0 ha0)
  have h1 : nm16 (a / 16) (inv16 _) < 16 := nm16_lt ha1 (inv16_lt hnorm)
  have h2 : nm16 (a / 16 ^^^ a % 16) (inv16 _) < 16 := nm16_lt (xor_lt_pow2 (k := 4) ha1 ha0) (inv16_lt hnorm)
  omega

theorem nm256_inv {a : Nat} (ha : a < 256) (ha0 : a ≠ 0) : nm256 a (inv256 a) = 1 := by
  have ha1lt : a / 16 < 16 := by omega
  have ha0lt : a % 16 < 16 := by omega
  let a1 := a / 16
  let a0' := a % 16
  let norm := (nm16 (nm16 a1 a1) 8 ^^^ nm16 a1 a0') ^^^ nm16 a0' a0'
  have hnorm_lt : norm < 16 :=
    xor_lt_pow2 (k := 4) (xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt ha1lt ha1lt) (by omega)) (nm16_lt ha1lt ha0lt)) (nm16_lt ha0lt ha0lt)
  -- Show norm ≠ 0 (since (a1 X + a0')(a1 X + (a1 ^^^ a0')) = norm, and both factors ≠ 0!)
  have hnorm_nz : norm ≠ 0 := by
    have hconj_lt : a1 * 16 + (a1 ^^^ a0') < 256 := by
      have hxor : a1 ^^^ a0' < 16 := xor_lt_pow2 (k := 4) ha1lt ha0lt
      omega
    have hconj_nz : a1 * 16 + (a1 ^^^ a0') ≠ 0 := by
      intro h
      have hxor_lt : a1 ^^^ a0' < 16 := xor_lt_pow2 (k := 4) ha1lt ha0lt
      have h1 : a1 = 0 := by omega
      have h2 : a1 ^^^ a0' = 0 := by omega
      rw [h1, Nat.zero_xor] at h2; omega
    have hprod_nz := nm256_no_zero_div ha hconj_lt ha0 hconj_nz
    have hprod_eq : nm256 a (a1 * 16 + (a1 ^^^ a0')) = norm := by
      have haeq : a = a1 * 16 + a0' := by omega
      conv => lhs; rw [haeq]
      rw [nm256_parts ha1lt ha0lt ha1lt (xor_lt_pow2 (k := 4) ha1lt ha0lt)]
      rw [nm16_xor_right ha1lt ha1lt ha0lt, nm16_xor_right ha0lt ha1lt ha0lt,
          nm16_comm ha0lt ha1lt]
      have hhi : ((nm16 a1 a1 ^^^ (nm16 a1 a1 ^^^ nm16 a1 a0')) ^^^ nm16 a1 a0') = 0 := by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_self]
      rw [hhi, Nat.zero_mul, Nat.zero_add]
      show nm16 (nm16 a1 a1) 8 ^^^ (nm16 a1 a0' ^^^ nm16 a0' a0') = norm
      rw [← Nat.xor_assoc]
    rw [hprod_eq] at hprod_nz; exact hprod_nz
  have hin_lt : inv16 norm < 16 := inv16_lt hnorm_lt
  have haeq : a = a1 * 16 + a0' := by omega
  unfold inv256
  show nm256 a (nm16 a1 (inv16 norm) * 16 + nm16 (a1 ^^^ a0') (inv16 norm)) = 1
  conv => lhs; rw [haeq]
  rw [nm256_parts ha1lt ha0lt (nm16_lt ha1lt hin_lt) (nm16_lt (xor_lt_pow2 (k := 4) ha1lt ha0lt) hin_lt)]
  rw [← nm16_assoc ha1lt ha1lt hin_lt, ← nm16_assoc ha1lt (xor_lt_pow2 (k := 4) ha1lt ha0lt) hin_lt,
      ← nm16_assoc ha0lt ha1lt hin_lt, ← nm16_assoc ha0lt (xor_lt_pow2 (k := 4) ha1lt ha0lt) hin_lt,
      nm16_xor_right ha1lt ha1lt ha0lt, nm16_xor_right ha0lt ha1lt ha0lt, nm16_comm ha0lt ha1lt]
  rw [nm16_xor_left (nm16_lt ha1lt ha1lt) (nm16_lt ha1lt ha0lt) hin_lt,
      nm16_xor_left (nm16_lt ha1lt ha0lt) (nm16_lt ha0lt ha0lt) hin_lt]
  have hhi : (nm16 (nm16 a1 a1) (inv16 norm) ^^^
              (nm16 (nm16 a1 a1) (inv16 norm) ^^^ nm16 (nm16 a1 a0') (inv16 norm))) ^^^
             nm16 (nm16 a1 a0') (inv16 norm) = 0 := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_self]
  rw [hhi, Nat.zero_mul, Nat.zero_add]
  rw [nm16_assoc (nm16_lt ha1lt ha1lt) hin_lt (by omega : 8 < 16),
      nm16_comm hin_lt (by omega : 8 < 16),
      ← nm16_assoc (nm16_lt ha1lt ha1lt) (by omega : 8 < 16) hin_lt,
      ← Nat.xor_assoc,
      ← nm16_xor_left (nm16_lt (nm16_lt ha1lt ha1lt) (by omega)) (nm16_lt ha1lt ha0lt) hin_lt,
      ← nm16_xor_left (xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt ha1lt ha1lt) (by omega)) (nm16_lt ha1lt ha0lt)) (nm16_lt ha0lt ha0lt) hin_lt]
  exact nm16_inv hnorm_lt hnorm_nz

/-- Explicit square root in `F_256`. -/
def sqrt256 (c : Nat) : Nat :=
  sqrt16 (c / 16) * 16 + sqrt16 (c % 16 ^^^ nm16 (c / 16) 8)

theorem sqrt256_lt {c : Nat} (hc : c < 256) : sqrt256 c < 256 := by
  unfold sqrt256
  have hc1 : c / 16 < 16 := by omega
  have hc0 : c % 16 < 16 := by omega
  have h1 := sqrt16_lt hc1
  have h2 := sqrt16_lt (xor_lt_pow2 (k := 4) hc0 (nm16_lt hc1 (by omega : 8 < 16)))
  omega

theorem nm256_sqrt {c : Nat} (hc : c < 256) : nm256 (sqrt256 c) (sqrt256 c) = c := by
  unfold sqrt256
  have hc1 : c / 16 < 16 := by omega
  have hc0 : c % 16 < 16 := by omega
  have h1 := sqrt16_lt hc1
  have h2 := sqrt16_lt (xor_lt_pow2 (k := 4) hc0 (nm16_lt hc1 (by omega : 8 < 16)))
  rw [nm256_parts h1 h2 h1 h2, nm16_sqrt hc1, nm16_sqrt (xor_lt_pow2 (k := 4) hc0 (nm16_lt hc1 (by omega : 8 < 16)))]
  rw [nm16_comm h1 h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [Nat.xor_comm (c % 16) (nm16 (c / 16) 8), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  omega

theorem nm256_quad_lt128 {x : Nat} (hx : x < 256) : nm256 x x ^^^ x < 128 := by
  have hx1 : x / 16 < 16 := by omega
  have hx0 : x % 16 < 16 := by omega
  have hxeq : x = (x / 16) * 16 + x % 16 := by omega
  conv => lhs; rw [hxeq]
  rw [nm256_parts hx1 hx0 hx1 hx0, nm16_comm hx1 hx0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hlo : nm16 (nm16 (x / 16) (x / 16)) 8 ^^^ nm16 (x % 16) (x % 16) < 2 ^ 4 :=
    xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt hx1 hx1) (by omega)) (nm16_lt hx0 hx0)
  rw [add_mul_pow2_xor (k := 4) hlo hx0]
  have hhi : nm16 (x / 16) (x / 16) ^^^ x / 16 < 8 := nm16_quad_lt8 hx1
  have hlo2 : (nm16 (nm16 (x / 16) (x / 16)) 8 ^^^ nm16 (x % 16) (x % 16)) ^^^ x % 16 < 16 :=
    xor_lt_pow2 (k := 4) hlo hx0
  omega

/-- Explicit solution to `x^2 ^^^ x = t` in `F_256` for any `t < 128`. -/
def quad256 (t : Nat) : Nat :=
  (if t % 16 ^^^ nm16 (nm16 (quad16 (t / 16)) (quad16 (t / 16))) 8 < 8 then quad16 (t / 16) else quad16 (t / 16) ^^^ 1) * 16 +
  quad16 (t % 16 ^^^ nm16 (nm16 (if t % 16 ^^^ nm16 (nm16 (quad16 (t / 16)) (quad16 (t / 16))) 8 < 8 then quad16 (t / 16) else quad16 (t / 16) ^^^ 1)
    (if t % 16 ^^^ nm16 (nm16 (quad16 (t / 16)) (quad16 (t / 16))) 8 < 8 then quad16 (t / 16) else quad16 (t / 16) ^^^ 1)) 8)

theorem quad256_spec {t : Nat} (ht : t < 128) :
    quad256 t < 256 ∧ nm256 (quad256 t) (quad256 t) ^^^ quad256 t = t := by
  unfold quad256
  have ht1 : t / 16 < 8 := by omega
  have ht0 : t % 16 < 16 := by omega
  let x1a := quad16 (t / 16)
  have hx1a : x1a < 16 := quad16_lt ht1
  have hx1a_sq : nm16 x1a x1a ^^^ x1a = t / 16 := nm16_quad ht1
  let rhs_a := t % 16 ^^^ nm16 (nm16 x1a x1a) 8
  have hrhs_a_lt : rhs_a < 16 := xor_lt_pow2 (k := 4) ht0 (nm16_lt (nm16_lt hx1a hx1a) (by omega))
  -- Either rhs_a < 8 or rhs_a ^^^ 8 < 8!
  have hflip_sq : nm16 (x1a ^^^ 1) (x1a ^^^ 1) = nm16 x1a x1a ^^^ 1 := by
    have h1lt : (1 : Nat) < 16 := by omega
    rw [nm16_xor_left hx1a h1lt (xor_lt_pow2 (k := 4) hx1a h1lt),
        nm16_xor_right hx1a hx1a h1lt, nm16_xor_right h1lt hx1a h1lt,
        nm16_one_right hx1a, nm16_one_left hx1a, nm16_one_left h1lt]
    rw [Nat.xor_assoc, ← Nat.xor_assoc x1a x1a 1, Nat.xor_self, Nat.zero_xor]
  have hflip_quad : nm16 (x1a ^^^ 1) (x1a ^^^ 1) ^^^ (x1a ^^^ 1) = t / 16 := by
    rw [hflip_sq, Nat.xor_assoc, Nat.xor_comm 1 (x1a ^^^ 1), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact hx1a_sq
  have hflip_rhs : t % 16 ^^^ nm16 (nm16 (x1a ^^^ 1) (x1a ^^^ 1)) 8 = rhs_a ^^^ 8 := by
    rw [hflip_sq, nm16_xor_left (nm16_lt hx1a hx1a) (by omega) (by omega),
        nm16_one_left (by omega : 8 < 16), ← Nat.xor_assoc]
  have hmain : ∀ (x1 : Nat), x1 < 16 → nm16 x1 x1 ^^^ x1 = t / 16 →
      t % 16 ^^^ nm16 (nm16 x1 x1) 8 < 8 →
      let rhs := t % 16 ^^^ nm16 (nm16 x1 x1) 8
      x1 * 16 + quad16 rhs < 256 ∧
      nm256 (x1 * 16 + quad16 rhs) (x1 * 16 + quad16 rhs) ^^^ (x1 * 16 + quad16 rhs) = t := by
    intro x1 hx1 hsq hrhs
    have hq_lt := quad16_lt hrhs
    refine ⟨by omega, ?_⟩
    rw [nm256_parts hx1 hq_lt hx1 hq_lt, nm16_comm hx1 hq_lt, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hlo : nm16 (nm16 x1 x1) 8 ^^^ nm16 (quad16 (t % 16 ^^^ nm16 (nm16 x1 x1) 8))
        (quad16 (t % 16 ^^^ nm16 (nm16 x1 x1) 8)) < 2 ^ 4 :=
      xor_lt_pow2 (k := 4) (nm16_lt (nm16_lt hx1 hx1) (by omega)) (nm16_lt hq_lt hq_lt)
    rw [add_mul_pow2_xor (k := 4) hlo hq_lt, hsq, Nat.xor_assoc, nm16_quad hrhs,
        Nat.xor_comm (t % 16) _, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    omega
  by_cases hlt : rhs_a < 8
  · have hlt' : t % 16 ^^^ nm16 (nm16 (quad16 (t / 16)) (quad16 (t / 16))) 8 < 8 := hlt
    simp only [hlt', ↓reduceIte]
    exact hmain x1a hx1a hx1a_sq hlt
  · have hlt' : ¬ (t % 16 ^^^ nm16 (nm16 (quad16 (t / 16)) (quad16 (t / 16))) 8 < 8) := hlt
    simp only [hlt', ↓reduceIte]
    have hrhs_b : t % 16 ^^^ nm16 (nm16 (x1a ^^^ 1) (x1a ^^^ 1)) 8 < 8 := by
      rw [hflip_rhs]
      have hge8 : 8 ≤ rhs_a := Nat.le_of_not_lt hlt
      have : rhs_a = 1 * 2 ^ 3 + (rhs_a - 8) := by omega
      have h8eq : (8 : Nat) = 1 * 2 ^ 3 + 0 := rfl
      rw [this, h8eq, add_mul_pow2_xor (k := 3) (by omega) (by omega), Nat.xor_self, Nat.xor_zero]
      omega
    exact hmain (x1a ^^^ 1) (xor_lt_pow2 (k := 4) hx1a (by omega)) hflip_quad hrhs_b

/-! ### Conway `mex` characterization for `nm256` on `< 256` -/

theorem nm256_not_excluded {a b a' b' : Nat} (ha : a < 256) (hb : b < 256)
    (ha' : a' < a) (hb' : b' < b) :
    nm256 a b ≠ (nm256 a' b ^^^ nm256 a b') ^^^ nm256 a' b' := by
  intro heq
  have ha'lt : a' < 256 := Nat.lt_trans ha' ha
  have hb'lt : b' < 256 := Nat.lt_trans hb' hb
  have h1 : nm256 (a ^^^ a') (b ^^^ b') =
      nm256 a b ^^^ ((nm256 a' b ^^^ nm256 a b') ^^^ nm256 a' b') := by
    rw [nm256_xor_left ha ha'lt (xor_lt_pow2 (k := 8) hb hb'lt),
        nm256_xor_right ha hb hb'lt, nm256_xor_right ha'lt hb hb'lt]
    ac_rfl
  rw [← heq, Nat.xor_self] at h1
  have hnz1 : a ^^^ a' ≠ 0 := by intro h; exact Nat.ne_of_gt ha' ((xor_eq_zero_iff a a').mp h)
  have hnz2 : b ^^^ b' ≠ 0 := by intro h; exact Nat.ne_of_gt hb' ((xor_eq_zero_iff b b').mp h)
  exact nm256_no_zero_div (xor_lt_pow2 (k := 8) ha ha'lt) (xor_lt_pow2 (k := 8) hb hb'lt) hnz1 hnz2 h1

theorem nm256_lt_attained_diff {a b z : Nat} (ha : a < 256) (hb : b < 256) (hz : z < nm256 a b) :
    ∃ a' b', a' < a ∧ b' < b ∧ nm256 (a ^^^ a') (b ^^^ b') = nm256 a b ^^^ z := by
  let a1 := a / 16
  let a0 := a % 16
  let b1 := b / 16
  let b0 := b % 16
  let c := nm256 a b
  have hc : c < 256 := nm256_lt ha hb
  have hz_lt : z < 256 := Nat.lt_trans hz hc
  let c1 := c / 16
  let c0 := c % 16
  let z1 := z / 16
  let z0 := z % 16
  have ha1 : a1 < 16 := by omega
  have ha0 : a0 < 16 := by omega
  have hb1 : b1 < 16 := by omega
  have hb0 : b0 < 16 := by omega
  have hz1 : z1 < 16 := by omega
  have hz0 : z0 < 16 := by omega
  have hc1_eq : c1 = (nm16 a1 b1 ^^^ nm16 a1 b0) ^^^ nm16 a0 b1 := nm256_div16 ha hb
  have hc0_eq : c0 = nm16 (nm16 a1 b1) 8 ^^^ nm16 a0 b0 := nm256_mod16 ha hb
  have hd_eq : c ^^^ z = (c1 ^^^ z1) * 16 + (c0 ^^^ z0) := by
    have hceq : c = c1 * 16 + c0 := by omega
    have hzeq : z = z1 * 16 + z0 := by omega
    conv => lhs; rw [hceq, hzeq]
    exact add_mul_pow2_xor (k := 4) (by omega) hz0
  let d1 := c1 ^^^ z1
  let d0 := c0 ^^^ z0
  have hd_eq' : c ^^^ z = d1 * 16 + d0 := hd_eq
  have hd1 : d1 < 16 := xor_lt_pow2 (k := 4) (by omega) hz1
  have hd0 : d0 < 16 := xor_lt_pow2 (k := 4) (by omega) hz0
  by_cases hz1_lt : z1 < c1
  · -- CASE 1: z1 < c1 = (a1*b1 ^^^ a1*b0) ^^^ a0*b1
    rw [hc1_eq] at hz1_lt
    rcases xor_lt_of_lt_xor3 (n := 4) (nm16_lt ha1 hb1) (nm16_lt ha1 hb0) (nm16_lt ha0 hb1) hz1_lt with h1 | h2 | h3
    · -- Subcase 1a: (a1*b0 ^^^ a0*b1) ^^^ z1 < a1*b1 => d1 = (a1*b1) ^^^ w with w < a1*b1
      let w := (nm16 a1 b0 ^^^ nm16 a0 b1) ^^^ z1
      have hwlt : w < 16 := Nat.lt_trans h1 (nm16_lt ha1 hb1)
      obtain ⟨a1', b1', ha1', hb1', huv⟩ := nm16_lt_attained_fin ⟨a1, ha1⟩ ⟨b1, hb1⟩ ⟨w, hwlt⟩ h1
      -- u1 = a1 ^^^ a1', v1 = b1 ^^^ b1', u1 * v1 = d1
      let u1 := a1 ^^^ a1'.val
      let v1 := b1 ^^^ b1'.val
      have hu1 : u1 < 16 := xor_lt_pow2 (k := 4) ha1 a1'.isLt
      have hv1 : v1 < 16 := xor_lt_pow2 (k := 4) hb1 b1'.isLt
      have ha1'_lt : a1'.val < a1 := ha1'
      have hb1'_lt : b1'.val < b1 := hb1'
      have hu1v1_eq : nm16 u1 v1 = d1 := by
        rw [huv]; change nm16 a1 b1 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hu1nz : u1 ≠ 0 := by intro h; exact Nat.ne_of_gt ha1' ((xor_eq_zero_iff a1 a1'.val).mp h)
      have hv1nz : v1 ≠ 0 := by intro h; exact Nat.ne_of_gt hb1' ((xor_eq_zero_iff b1 b1'.val).mp h)
      have hd1nz : d1 ≠ 0 := by rw [← hu1v1_eq]; exact nm16_no_zero_div hu1 hv1 hu1nz hv1nz
      -- Pick x = sqrt16(d0 / d1 ^^^ 8), y = x, u0 = u1 * x, v0 = v1 * x!
      let beta := nm16 d0 (inv16 d1)
      have hbeta : beta < 16 := nm16_lt hd0 (inv16_lt hd1)
      let x := sqrt16 (beta ^^^ 8)
      have hxlt : x < 16 := sqrt16_lt (xor_lt_pow2 (k := 4) hbeta (by omega))
      let u0 := nm16 u1 x
      let v0 := nm16 v1 x
      have hu0 : u0 < 16 := nm16_lt hu1 hxlt
      have hv0 : v0 < 16 := nm16_lt hv1 hxlt
      refine ⟨a1'.val * 16 + (a0 ^^^ u0), b1'.val * 16 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 4) ha0 hu0; omega
      · have := xor_lt_pow2 (k := 4) hb0 hv0; omega
      · have hxa : a ^^^ (a1'.val * 16 + (a0 ^^^ u0)) = u1 * 16 + u0 := by
          have haeq : a = a1 * 16 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 4) ha0 (xor_lt_pow2 (k := 4) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1'.val * 16 + (b0 ^^^ v0)) = v1 * 16 + v0 := by
          have hbeq : b = b1 * 16 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 4) hb0 (xor_lt_pow2 (k := 4) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm256_parts hu1 hu0 hv1 hv0, hd_eq]
        -- High part: u1*v1 ^^^ u1*(v1*x) ^^^ (u1*x)*v1 = u1*v1 = d1
        have hhi : (nm16 u1 v1 ^^^ nm16 u1 v0) ^^^ nm16 u0 v1 = d1 := by
          have heq1 : nm16 u1 v0 = nm16 u0 v1 := by
            show nm16 u1 (nm16 v1 x) = nm16 (nm16 u1 x) v1
            rw [← nm16_assoc hu1 hv1 hxlt, nm16_assoc hu1 hxlt hv1, nm16_comm hxlt hv1, ← nm16_assoc hu1 hv1 hxlt]
          rw [heq1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hu1v1_eq]
        -- Low part: (u1*v1)*8 ^^^ (u1*x)*(v1*x) = d1*8 ^^^ d1*(beta ^^^ 8) = d1*beta = d0
        have hlo : nm16 (nm16 u1 v1) 8 ^^^ nm16 u0 v0 = d0 := by
          have hprod : nm16 u0 v0 = nm16 d1 (nm16 x x) := by
            show nm16 (nm16 u1 x) (nm16 v1 x) = nm16 d1 (nm16 x x)
            rw [← hu1v1_eq, nm16_assoc hu1 hxlt (nm16_lt hv1 hxlt), ← nm16_assoc hxlt hv1 hxlt,
                nm16_comm hxlt hv1, nm16_assoc hv1 hxlt hxlt, ← nm16_assoc hu1 hv1 (nm16_lt hxlt hxlt)]
          rw [hprod, hu1v1_eq, nm16_sqrt (xor_lt_pow2 (k := 4) hbeta (by omega)),
              Nat.xor_comm beta 8, nm16_xor_right hd1 (by omega) hbeta,
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          show nm16 d1 (nm16 d0 (inv16 d1)) = d0
          rw [nm16_comm hd0 (inv16_lt hd1), ← nm16_assoc hd1 (inv16_lt hd1) hd0,
              nm16_inv hd1 hd1nz, nm16_one_left hd0]
        rw [hhi, hlo]
    · -- Subcase 1b: (a1*b1 ^^^ a0*b1) ^^^ z1 < a1*b0 => u1 != 0, v1 = 0!
      let w := (nm16 a1 b1 ^^^ nm16 a0 b1) ^^^ z1
      have hwlt : w < 16 := Nat.lt_trans h2 (nm16_lt ha1 hb0)
      obtain ⟨a1', b0', ha1', hb0', huv⟩ := nm16_lt_attained_fin ⟨a1, ha1⟩ ⟨b0, hb0⟩ ⟨w, hwlt⟩ h2
      let u1 := a1 ^^^ a1'.val
      let v0 := b0 ^^^ b0'.val
      have hu1 : u1 < 16 := xor_lt_pow2 (k := 4) ha1 a1'.isLt
      have hv0 : v0 < 16 := xor_lt_pow2 (k := 4) hb0 b0'.isLt
      have ha1'_lt : a1'.val < a1 := ha1'
      have hb0'_lt : b0'.val < b0 := hb0'
      have huv_eq : nm16 u1 v0 = d1 := by
        rw [huv]; change nm16 a1 b0 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hv0nz : v0 ≠ 0 := by intro h; exact Nat.ne_of_gt hb0' ((xor_eq_zero_iff b0 b0'.val).mp h)
      let u0 := nm16 d0 (inv16 v0)
      have hu0 : u0 < 16 := nm16_lt hd0 (inv16_lt hv0)
      refine ⟨a1'.val * 16 + (a0 ^^^ u0), b1 * 16 + b0'.val, ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 4) ha0 hu0; omega
      · omega
      · have hxa : a ^^^ (a1'.val * 16 + (a0 ^^^ u0)) = u1 * 16 + u0 := by
          have haeq : a = a1 * 16 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 4) ha0 (xor_lt_pow2 (k := 4) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1 * 16 + b0'.val) = 0 * 16 + v0 := by
          have hbeq : b = b1 * 16 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 4) hb0 b0'.isLt, Nat.xor_self]
        rw [hxa, hxb, nm256_parts hu1 hu0 (by omega : 0 < 16) hv0, hd_eq,
            nm16_zero_right hu1, nm16_zero_right hu0, nm16_zero_left (by omega : 8 < 16),
            Nat.zero_xor, Nat.xor_zero, Nat.zero_xor, huv_eq]
        have hu0v0 : nm16 u0 v0 = d0 := by
          show nm16 (nm16 d0 (inv16 v0)) v0 = d0
          rw [nm16_assoc hd0 (inv16_lt hv0) hv0, nm16_comm (inv16_lt hv0) hv0,
              nm16_inv hv0 hv0nz, nm16_one_right hd0]
        rw [hu0v0]
    · -- Subcase 1c: (a1*b1 ^^^ a1*b0) ^^^ z1 < a0*b1 => u1 = 0, v1 != 0!
      let w := (nm16 a1 b1 ^^^ nm16 a1 b0) ^^^ z1
      have hwlt : w < 16 := Nat.lt_trans h3 (nm16_lt ha0 hb1)
      obtain ⟨a0', b1', ha0', hb1', huv⟩ := nm16_lt_attained_fin ⟨a0, ha0⟩ ⟨b1, hb1⟩ ⟨w, hwlt⟩ h3
      let u0 := a0 ^^^ a0'.val
      let v1 := b1 ^^^ b1'.val
      have hu0 : u0 < 16 := xor_lt_pow2 (k := 4) ha0 a0'.isLt
      have hv1 : v1 < 16 := xor_lt_pow2 (k := 4) hb1 b1'.isLt
      have ha0'_lt : a0'.val < a0 := ha0'
      have hb1'_lt : b1'.val < b1 := hb1'
      have huv_eq : nm16 u0 v1 = d1 := by
        rw [huv]; change nm16 a0 b1 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hu0nz : u0 ≠ 0 := by intro h; exact Nat.ne_of_gt ha0' ((xor_eq_zero_iff a0 a0'.val).mp h)
      let v0 := nm16 d0 (inv16 u0)
      have hv0 : v0 < 16 := nm16_lt hd0 (inv16_lt hu0)
      refine ⟨a1 * 16 + a0'.val, b1'.val * 16 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · omega
      · have := xor_lt_pow2 (k := 4) hb0 hv0; omega
      · have hxa : a ^^^ (a1 * 16 + a0'.val) = 0 * 16 + u0 := by
          have haeq : a = a1 * 16 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 4) ha0 a0'.isLt, Nat.xor_self]
        have hxb : b ^^^ (b1'.val * 16 + (b0 ^^^ v0)) = v1 * 16 + v0 := by
          have hbeq : b = b1 * 16 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 4) hb0 (xor_lt_pow2 (k := 4) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm256_parts (by omega : 0 < 16) hu0 hv1 hv0, hd_eq,
            nm16_zero_left hv1, nm16_zero_left hv0, nm16_zero_left (by omega : 8 < 16),
            Nat.zero_xor, Nat.zero_xor, Nat.zero_xor, huv_eq]
        have hu0v0 : nm16 u0 v0 = d0 := by
          show nm16 u0 (nm16 d0 (inv16 u0)) = d0
          rw [nm16_comm hd0 (inv16_lt hu0), ← nm16_assoc hu0 (inv16_lt hu0) hd0,
              nm16_inv hu0 hu0nz, nm16_one_left hd0]
        rw [hu0v0]
  · -- CASE 2: z1 = c1 and z0 < c0 = (a1*b1)*8 ^^^ a0*b0
    have hz1_eq : z1 = c1 := by omega
    have hz0_lt : z0 < c0 := by omega
    have hd1_zero : d1 = 0 := by show c1 ^^^ z1 = 0; rw [hz1_eq, Nat.xor_self]
    rw [hc0_eq] at hz0_lt
    rcases xor_lt_of_lt_xor2 (n := 4) (nm16_lt (nm16_lt ha1 hb1) (by omega)) (nm16_lt ha0 hb0) hz0_lt with h1 | h2
    · -- Subcase 2b: a0*b0 ^^^ z0 < (a1*b1)*8 => use nm16_half_trace_fin!
      let w := nm16 a0 b0 ^^^ z0
      have hwlt : w < 16 := Nat.lt_trans h1 (nm16_lt (nm16_lt ha1 hb1) (by omega))
      obtain ⟨a1', b1', ha1', hb1', hge8⟩ := nm16_half_trace_fin ⟨a1, ha1⟩ ⟨b1, hb1⟩ ⟨w, hwlt⟩ h1
      let u1 := a1 ^^^ a1'.val
      let v1 := b1 ^^^ b1'.val
      have hu1 : u1 < 16 := xor_lt_pow2 (k := 4) ha1 a1'.isLt
      have hv1 : v1 < 16 := xor_lt_pow2 (k := 4) hb1 b1'.isLt
      have hu1nz : u1 ≠ 0 := by intro h; exact Nat.ne_of_gt ha1' ((xor_eq_zero_iff a1 a1'.val).mp h)
      have hv1nz : v1 ≠ 0 := by intro h; exact Nat.ne_of_gt hb1' ((xor_eq_zero_iff b1 b1'.val).mp h)
      have huv_lt : nm16 u1 v1 < 16 := nm16_lt hu1 hv1
      have huv_nz : nm16 u1 v1 ≠ 0 := nm16_no_zero_div hu1 hv1 hu1nz hv1nz
      have hd0_eq : nm16 (nm16 a1 b1) 8 ^^^ w = d0 := by
        show nm16 (nm16 a1 b1) 8 ^^^ (nm16 a0 b0 ^^^ z0) = c0 ^^^ z0
        rw [hc0_eq, Nat.xor_assoc]
      rw [hd0_eq] at hge8
      have ha1'_lt : a1'.val < a1 := ha1'
      have hb1'_lt : b1'.val < b1 := hb1'
      let q := nm16 d0 (inv16 (nm16 u1 v1))
      have hq_lt : q < 16 := nm16_lt hd0 (inv16_lt huv_lt)
      have hge8' : 8 ≤ q := hge8
      have hq8_lt : q ^^^ 8 < 8 := by
        have h1 : q = 1 * 2 ^ 3 + (q - 8) := by omega
        have h2 : (8 : Nat) = 1 * 2 ^ 3 + 0 := rfl
        rw [h1, h2, add_mul_pow2_xor (k := 3) (by omega) (by omega), Nat.xor_self, Nat.xor_zero]
        omega
      let x := quad16 (q ^^^ 8)
      have hxlt : x < 16 := quad16_lt hq8_lt
      have hxsq : nm16 x x ^^^ x = q ^^^ 8 := nm16_quad hq8_lt
      let y := x ^^^ 1
      have hylt : y < 16 := xor_lt_pow2 (k := 4) hxlt (by omega)
      let u0 := nm16 u1 x
      let v0 := nm16 v1 y
      have hu0 : u0 < 16 := nm16_lt hu1 hxlt
      have hv0 : v0 < 16 := nm16_lt hv1 hylt
      refine ⟨a1'.val * 16 + (a0 ^^^ u0), b1'.val * 16 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 4) ha0 hu0; omega
      · have := xor_lt_pow2 (k := 4) hb0 hv0; omega
      · have hxa : a ^^^ (a1'.val * 16 + (a0 ^^^ u0)) = u1 * 16 + u0 := by
          have haeq : a = a1 * 16 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 4) ha0 (xor_lt_pow2 (k := 4) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1'.val * 16 + (b0 ^^^ v0)) = v1 * 16 + v0 := by
          have hbeq : b = b1 * 16 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 4) hb0 (xor_lt_pow2 (k := 4) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm256_parts hu1 hu0 hv1 hv0, hd_eq', hd1_zero]
        have hhi : (nm16 u1 v1 ^^^ nm16 u1 v0) ^^^ nm16 u0 v1 = 0 := by
          show (nm16 u1 v1 ^^^ nm16 u1 (nm16 v1 (x ^^^ 1))) ^^^ nm16 (nm16 u1 x) v1 = 0
          rw [nm16_xor_right hv1 hxlt (by omega), nm16_one_right hv1,
              nm16_xor_right hu1 (nm16_lt hv1 hxlt) hv1,
              nm16_assoc hu1 hxlt hv1, nm16_comm hxlt hv1, ← nm16_assoc hu1 hv1 hxlt,
              nm16_assoc hu1 hv1 hxlt]
          have : (nm16 u1 v1 ^^^ (nm16 u1 (nm16 v1 x) ^^^ nm16 u1 v1)) ^^^ nm16 u1 (nm16 v1 x) = 0 := by
            rw [Nat.xor_comm (nm16 u1 (nm16 v1 x)) (nm16 u1 v1), ← Nat.xor_assoc, Nat.xor_self,
                Nat.zero_xor, Nat.xor_self]
          exact this
        have hlo : nm16 (nm16 u1 v1) 8 ^^^ nm16 u0 v0 = d0 := by
          have hprod : nm16 u0 v0 = nm16 (nm16 u1 v1) (nm16 x y) := by
            show nm16 (nm16 u1 x) (nm16 v1 y) = nm16 (nm16 u1 v1) (nm16 x y)
            rw [nm16_assoc hu1 hxlt (nm16_lt hv1 hylt), ← nm16_assoc hxlt hv1 hylt,
                nm16_comm hxlt hv1, nm16_assoc hv1 hxlt hylt, ← nm16_assoc hu1 hv1 (nm16_lt hxlt hylt)]
          have hxy : nm16 x y = q ^^^ 8 := by
            show nm16 x (x ^^^ 1) = q ^^^ 8
            rw [nm16_xor_right hxlt hxlt (by omega), nm16_one_right hxlt]; exact hxsq
          rw [hprod, hxy, Nat.xor_comm q 8, nm16_xor_right huv_lt (by omega) hq_lt,
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          show nm16 (nm16 u1 v1) (nm16 d0 (inv16 (nm16 u1 v1))) = d0
          rw [nm16_comm hd0 (inv16_lt huv_lt), ← nm16_assoc huv_lt (inv16_lt huv_lt) hd0,
              nm16_inv huv_lt huv_nz, nm16_one_left hd0]
        rw [hhi, hlo]
    · -- Subcase 2a: (a1*b1)*8 ^^^ z0 < a0*b0 => u1 = 0, v1 = 0!
      let w := nm16 (nm16 a1 b1) 8 ^^^ z0
      have hwlt : w < 16 := Nat.lt_trans h2 (nm16_lt ha0 hb0)
      obtain ⟨a0', b0', ha0', hb0', huv⟩ := nm16_lt_attained_fin ⟨a0, ha0⟩ ⟨b0, hb0⟩ ⟨w, hwlt⟩ h2
      have ha0'_lt : a0'.val < a0 := ha0'
      have hb0'_lt : b0'.val < b0 := hb0'
      refine ⟨a1 * 16 + a0'.val, b1 * 16 + b0'.val, by omega, by omega, ?_⟩
      have hxa : a ^^^ (a1 * 16 + a0'.val) = 0 * 16 + (a0 ^^^ a0'.val) := by
        have haeq : a = a1 * 16 + a0 := by omega
        conv => lhs; rw [haeq]
        rw [add_mul_pow2_xor (k := 4) ha0 a0'.isLt, Nat.xor_self]
      have hxb : b ^^^ (b1 * 16 + b0'.val) = 0 * 16 + (b0 ^^^ b0'.val) := by
        have hbeq : b = b1 * 16 + b0 := by omega
        conv => lhs; rw [hbeq]
        rw [add_mul_pow2_xor (k := 4) hb0 b0'.isLt, Nat.xor_self]
      rw [hxa, hxb, nm256_parts (by omega : 0 < 16) (xor_lt_pow2 (k := 4) ha0 a0'.isLt)
          (by omega : 0 < 16) (xor_lt_pow2 (k := 4) hb0 b0'.isLt), hd_eq', hd1_zero]
      rw [nm16_zero_left (by omega : 0 < 16), nm16_zero_left (xor_lt_pow2 (k := 4) hb0 b0'.isLt),
          nm16_zero_right (xor_lt_pow2 (k := 4) ha0 a0'.isLt), nm16_zero_left (by omega : 8 < 16)]
      simp only [Nat.zero_xor, Nat.zero_mul, Nat.zero_add]
      rw [huv]; show nm16 a0 b0 ^^^ (nm16 (nm16 a1 b1) 8 ^^^ z0) = c0 ^^^ z0
      rw [hc0_eq]; ac_rfl

/-! ## Level 3: Algebraic Properties & Conway `mex` for `nm65536` on `< 4096` -/

theorem nm65536_lt {a b : Nat} (ha : a < 65536) (hb : b < 65536) : nm65536 a b < 65536 := by
  unfold nm65536 doubleMul
  have ha1 : a / 256 < 256 := by omega
  have ha0 : a % 256 < 256 := by omega
  have hb1 : b / 256 < 256 := by omega
  have hb0 : b % 256 < 256 := by omega
  have h1 : (nm256 (a / 256) (b / 256) ^^^ nm256 (a / 256) (b % 256)) ^^^ nm256 (a % 256) (b / 256) < 256 :=
    xor_lt_pow2 (k := 8) (xor_lt_pow2 (k := 8) (nm256_lt ha1 hb1) (nm256_lt ha1 hb0)) (nm256_lt ha0 hb1)
  have h2 : nm256 (nm256 (a / 256) (b / 256)) 128 ^^^ nm256 (a % 256) (b % 256) < 256 :=
    xor_lt_pow2 (k := 8) (nm256_lt (nm256_lt ha1 hb1) (by omega)) (nm256_lt ha0 hb0)
  omega

theorem nm65536_comm {a b : Nat} (ha : a < 65536) (hb : b < 65536) : nm65536 a b = nm65536 b a := by
  unfold nm65536 doubleMul
  have ha1 : a / 256 < 256 := by omega
  have ha0 : a % 256 < 256 := by omega
  have hb1 : b / 256 < 256 := by omega
  have hb0 : b % 256 < 256 := by omega
  rw [nm256_comm ha1 hb1, nm256_comm ha1 hb0, nm256_comm ha0 hb1, nm256_comm ha0 hb0]
  rw [Nat.xor_assoc, Nat.xor_comm (nm256 (b % 256) (a / 256)), ← Nat.xor_assoc]

theorem nm65536_div256 {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    nm65536 a b / 256 = (nm256 (a / 256) (b / 256) ^^^ nm256 (a / 256) (b % 256)) ^^^ nm256 (a % 256) (b / 256) := by
  unfold nm65536 doubleMul
  have hlo : nm256 (nm256 (a / 256) (b / 256)) 128 ^^^ nm256 (a % 256) (b % 256) < 2 ^ 8 :=
    xor_lt_pow2 (k := 8) (nm256_lt (nm256_lt (by omega) (by omega)) (by omega)) (nm256_lt (by omega) (by omega))
  exact mul_pow2_add_div (k := 8) hlo

theorem nm65536_mod256 {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    nm65536 a b % 256 = nm256 (nm256 (a / 256) (b / 256)) 128 ^^^ nm256 (a % 256) (b % 256) := by
  unfold nm65536 doubleMul
  have hlo : nm256 (nm256 (a / 256) (b / 256)) 128 ^^^ nm256 (a % 256) (b % 256) < 2 ^ 8 :=
    xor_lt_pow2 (k := 8) (nm256_lt (nm256_lt (by omega) (by omega)) (by omega)) (nm256_lt (by omega) (by omega))
  exact mul_pow2_add_mod (k := 8) hlo

theorem nm65536_parts {a1 a0 b1 b0 : Nat} (_ha1 : a1 < 256) (ha0 : a0 < 256) (_hb1 : b1 < 256) (hb0 : b0 < 256) :
    nm65536 (a1 * 256 + a0) (b1 * 256 + b0) =
      ((nm256 a1 b1 ^^^ nm256 a1 b0) ^^^ nm256 a0 b1) * 256 + (nm256 (nm256 a1 b1) 128 ^^^ nm256 a0 b0) := by
  unfold nm65536 doubleMul
  rw [mul_pow2_add_div (k := 8) ha0, mul_pow2_add_mod (k := 8) ha0,
      mul_pow2_add_div (k := 8) hb0, mul_pow2_add_mod (k := 8) hb0]

theorem nm65536_xor_left {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    nm65536 (a ^^^ b) c = nm65536 a c ^^^ nm65536 b c := by
  have ha_eq : a = (a / 256) * 256 + a % 256 := by omega
  have hb_eq : b = (b / 256) * 256 + b % 256 := by omega
  have hc_eq : c = (c / 256) * 256 + c % 256 := by omega
  have ha1 : a / 256 < 256 := by omega
  have ha0 : a % 256 < 256 := by omega
  have hb1 : b / 256 < 256 := by omega
  have hb0 : b % 256 < 256 := by omega
  have hc1 : c / 256 < 256 := by omega
  have hc0 : c % 256 < 256 := by omega
  have hxab : a ^^^ b = ((a / 256) ^^^ (b / 256)) * 256 + ((a % 256) ^^^ (b % 256)) := by
    conv => lhs; rw [ha_eq, hb_eq]
    exact add_mul_pow2_xor (k := 8) ha0 hb0
  rw [hxab]
  conv => rhs; rw [ha_eq, hb_eq, hc_eq]
  conv => lhs; rw [hc_eq]
  rw [nm65536_parts (xor_lt_pow2 (k := 8) ha1 hb1) (xor_lt_pow2 (k := 8) ha0 hb0) hc1 hc0,
      nm65536_parts ha1 ha0 hc1 hc0, nm65536_parts hb1 hb0 hc1 hc0]
  have hloA : nm256 (nm256 (a / 256) (c / 256)) 128 ^^^ nm256 (a % 256) (c % 256) < 2 ^ 8 :=
    xor_lt_pow2 (k := 8) (nm256_lt (nm256_lt ha1 hc1) (by omega)) (nm256_lt ha0 hc0)
  have hloB : nm256 (nm256 (b / 256) (c / 256)) 128 ^^^ nm256 (b % 256) (c % 256) < 2 ^ 8 :=
    xor_lt_pow2 (k := 8) (nm256_lt (nm256_lt hb1 hc1) (by omega)) (nm256_lt hb0 hc0)
  rw [add_mul_pow2_xor (k := 8) hloA hloB]
  rw [nm256_xor_left ha1 hb1 hc1, nm256_xor_left ha1 hb1 hc0, nm256_xor_left ha0 hb0 hc1,
      nm256_xor_left ha0 hb0 hc0, nm256_xor_left (nm256_lt ha1 hc1) (nm256_lt hb1 hc1) (by omega)]
  have h6 : ∀ x1 x2 x3 y1 y2 y3 : Nat,
      ((x1 ^^^ y1) ^^^ (x2 ^^^ y2)) ^^^ (x3 ^^^ y3) =
      ((x1 ^^^ x2) ^^^ x3) ^^^ ((y1 ^^^ y2) ^^^ y3) := fun _ _ _ _ _ _ => by ac_rfl
  have h4 : ∀ x1 x2 y1 y2 : Nat,
      (x1 ^^^ y1) ^^^ (x2 ^^^ y2) = (x1 ^^^ x2) ^^^ (y1 ^^^ y2) := fun _ _ _ _ => by ac_rfl
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256]
  have hl := h6 (nm256 (a / 256) (c / 256)) (nm256 (a / 256) (c % 256)) (nm256 (a % 256) (c / 256))
                (nm256 (b / 256) (c / 256)) (nm256 (b / 256) (c % 256)) (nm256 (b % 256) (c / 256))
  have hr := h4 (nm256 (nm256 (a / 256) (c / 256)) 128) (nm256 (a % 256) (c % 256))
                (nm256 (nm256 (b / 256) (c / 256)) 128) (nm256 (b % 256) (c % 256))
  rw [hl, hr]

theorem nm65536_xor_right {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    nm65536 a (b ^^^ c) = nm65536 a b ^^^ nm65536 a c := by
  have hbc : b ^^^ c < 65536 := xor_lt_pow2 (k := 16) hb hc
  rw [nm65536_comm ha hbc, nm65536_xor_left hb hc ha, nm65536_comm hb ha, nm65536_comm hc ha]

theorem nm65536_zero_left {b : Nat} (hb : b < 65536) : nm65536 0 b = 0 := by
  unfold nm65536 doubleMul
  have hb1 : b / 256 < 256 := by omega
  have hb0 : b % 256 < 256 := by omega
  simp [nm256_zero_left hb1, nm256_zero_left hb0, nm256_zero_left (by omega : 128 < 256)]

theorem nm65536_zero_right {a : Nat} (ha : a < 65536) : nm65536 a 0 = 0 := by
  rw [nm65536_comm ha (by omega), nm65536_zero_left ha]

theorem nm65536_no_zero_div {a b : Nat} (ha : a < 65536) (hb : b < 65536) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    nm65536 a b ≠ 0 := by
  intro hzero
  have hdiv : nm65536 a b / 256 = 0 := by rw [hzero]
  have hmod : nm65536 a b % 256 = 0 := by rw [hzero]
  rw [nm65536_div256 ha hb] at hdiv
  rw [nm65536_mod256 ha hb] at hmod
  let a1 := a / 256
  let a0' := a % 256
  let b1 := b / 256
  let b0' := b % 256
  change (nm256 a1 b1 ^^^ nm256 a1 b0') ^^^ nm256 a0' b1 = 0 at hdiv
  change nm256 (nm256 a1 b1) 128 ^^^ nm256 a0' b0' = 0 at hmod
  have ha1lt : a1 < 256 := by omega
  have ha0lt : a0' < 256 := by omega
  have hb1lt : b1 < 256 := by omega
  have hb0lt : b0' < 256 := by omega
  by_cases ha1z : a1 = 0
  · have ha0nz : a0' ≠ 0 := by omega
    rw [ha1z, nm256_zero_left hb1lt, nm256_zero_left hb0lt, Nat.zero_xor, Nat.zero_xor] at hdiv
    rw [ha1z, nm256_zero_left hb1lt, nm256_zero_left (by omega : 128 < 256), Nat.zero_xor] at hmod
    by_cases hb1z : b1 = 0
    · exact nm256_no_zero_div ha0lt hb0lt ha0nz (by omega) hmod
    · exact nm256_no_zero_div ha0lt hb1lt ha0nz hb1z hdiv
  · by_cases hb1z : b1 = 0
    · have hb0nz : b0' ≠ 0 := by omega
      rw [hb1z, nm256_zero_right ha1lt, nm256_zero_right ha0lt, Nat.zero_xor, Nat.xor_zero] at hdiv
      exact nm256_no_zero_div ha1lt hb0lt ha1z hb0nz hdiv
    · let x := nm256 a0' (inv256 a1)
      let y := nm256 b0' (inv256 b1)
      have hxlt : x < 256 := nm256_lt ha0lt (inv256_lt ha1lt)
      have hylt : y < 256 := nm256_lt hb0lt (inv256_lt hb1lt)
      have ha0_eq : a0' = nm256 a1 x := by
        show a0' = nm256 a1 (nm256 a0' (inv256 a1))
        rw [nm256_comm ha0lt (inv256_lt ha1lt), ← nm256_assoc ha1lt (inv256_lt ha1lt) ha0lt,
            nm256_inv ha1lt ha1z, nm256_one_left ha0lt]
      have hb0_eq : b0' = nm256 b1 y := by
        show b0' = nm256 b1 (nm256 b0' (inv256 b1))
        rw [nm256_comm hb0lt (inv256_lt hb1lt), ← nm256_assoc hb1lt (inv256_lt hb1lt) hb0lt,
            nm256_inv hb1lt hb1z, nm256_one_left hb0lt]
      have hp11 : nm256 a1 b1 ≠ 0 := nm256_no_zero_div ha1lt hb1lt ha1z hb1z
      have hp11lt : nm256 a1 b1 < 256 := nm256_lt ha1lt hb1lt
      have hdiv2 : nm256 (nm256 a1 b1) ((1 ^^^ y) ^^^ x) = 0 := by
        have hbx : nm256 (nm256 a1 b1) x = nm256 a0' b1 := by
          rw [nm256_comm ha1lt hb1lt, nm256_assoc hb1lt ha1lt hxlt, ← ha0_eq, nm256_comm hb1lt ha0lt]
        rw [nm256_xor_right hp11lt (xor_lt_pow2 (k := 8) (by omega) hylt) hxlt,
            nm256_xor_right hp11lt (by omega) hylt, nm256_one_right hp11lt,
            nm256_assoc ha1lt hb1lt hylt, ← hb0_eq, hbx]
        exact hdiv
      have h1yx : (1 ^^^ y) ^^^ x = 0 := by
        if hnz : (1 ^^^ y) ^^^ x = 0 then exact hnz
        else exfalso; exact nm256_no_zero_div hp11lt (xor_lt_pow2 (k := 8) (xor_lt_pow2 (k := 8) (by omega) hylt) hxlt) hp11 hnz hdiv2
      have hy_eq : y = x ^^^ 1 := by
        have := (xor_eq_zero_iff (1 ^^^ y) x).mp h1yx
        have h2 := congrArg (· ^^^ 1) this
        rw [Nat.xor_comm 1 y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
        exact h2
      have hmod2 : nm256 (nm256 a1 b1) (128 ^^^ nm256 x y) = 0 := by
        rw [nm256_xor_right hp11lt (by omega) (nm256_lt hxlt hylt)]
        have hxy : nm256 (nm256 a1 b1) (nm256 x y) = nm256 a0' b0' := by
          rw [ha0_eq, hb0_eq, nm256_assoc ha1lt hxlt (nm256_lt hb1lt hylt),
              ← nm256_assoc hxlt hb1lt hylt, nm256_comm hxlt hb1lt,
              nm256_assoc hb1lt hxlt hylt, ← nm256_assoc ha1lt hb1lt (nm256_lt hxlt hylt)]
        rw [hxy]; exact hmod
      have h128xy : 128 ^^^ nm256 x y = 0 := by
        if hnz : 128 ^^^ nm256 x y = 0 then exact hnz
        else exfalso; exact nm256_no_zero_div hp11lt (xor_lt_pow2 (k := 8) (by omega) (nm256_lt hxlt hylt)) hp11 hnz hmod2
      have hxy128 : nm256 x y = 128 := ((xor_eq_zero_iff 128 (nm256 x y)).mp h128xy).symm
      rw [hy_eq, nm256_xor_right hxlt hxlt (by omega), nm256_one_right hxlt] at hxy128
      have hlt128 := nm256_quad_lt128 hxlt
      omega

theorem nm65536_not_excluded {a b a' b' : Nat} (ha : a < 65536) (hb : b < 65536)
    (ha' : a' < a) (hb' : b' < b) :
    nm65536 a b ≠ (nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b' := by
  intro heq
  have ha'lt : a' < 65536 := Nat.lt_trans ha' ha
  have hb'lt : b' < 65536 := Nat.lt_trans hb' hb
  have h1 : nm65536 (a ^^^ a') (b ^^^ b') =
      nm65536 a b ^^^ ((nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b') := by
    rw [nm65536_xor_left ha ha'lt (xor_lt_pow2 (k := 16) hb hb'lt),
        nm65536_xor_right ha hb hb'lt, nm65536_xor_right ha'lt hb hb'lt]
    ac_rfl
  rw [← heq, Nat.xor_self] at h1
  have hnz1 : a ^^^ a' ≠ 0 := by intro h; exact Nat.ne_of_gt ha' ((xor_eq_zero_iff a a').mp h)
  have hnz2 : b ^^^ b' ≠ 0 := by intro h; exact Nat.ne_of_gt hb' ((xor_eq_zero_iff b b').mp h)
  exact nm65536_no_zero_div (xor_lt_pow2 (k := 16) ha ha'lt) (xor_lt_pow2 (k := 16) hb hb'lt) hnz1 hnz2 h1

theorem nm65536_lt_attained {a b z : Nat} (ha : a < 4096) (hb : b < 4096) (hz : z < nm65536 a b) :
    ∃ a' b', a' < a ∧ b' < b ∧
      z = (nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b' := by
  suffices h : ∃ a' b', a' < a ∧ b' < b ∧ nm65536 (a ^^^ a') (b ^^^ b') = nm65536 a b ^^^ z by
    obtain ⟨a', b', ha', hb', heq⟩ := h
    refine ⟨a', b', ha', hb', ?_⟩
    have ha6 : a < 65536 := by omega
    have hb6 : b < 65536 := by omega
    have ha'6 : a' < 65536 := by omega
    have hb'6 : b' < 65536 := by omega
    have hexp : nm65536 (a ^^^ a') (b ^^^ b') =
        nm65536 a b ^^^ ((nm65536 a' b ^^^ nm65536 a b') ^^^ nm65536 a' b') := by
      rw [nm65536_xor_left ha6 ha'6 (xor_lt_pow2 (k := 16) hb6 hb'6),
          nm65536_xor_right ha6 hb6 hb'6, nm65536_xor_right ha'6 hb6 hb'6]
      ac_rfl
    rw [hexp] at heq
    have h2 := congrArg (nm65536 a b ^^^ ·) heq
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
    exact h2.symm
  have ha6 : a < 65536 := by omega
  have hb6 : b < 65536 := by omega
  let a1 := a / 256
  let a0 := a % 256
  let b1 := b / 256
  let b0 := b % 256
  let c := nm65536 a b
  have hc : c < 65536 := nm65536_lt ha6 hb6
  have hz_lt : z < 65536 := Nat.lt_trans hz hc
  let c1 := c / 256
  let c0 := c % 256
  let z1 := z / 256
  let z0 := z % 256
  have ha1_16 : a1 < 16 := by omega
  have hb1_16 : b1 < 16 := by omega
  have ha1 : a1 < 256 := by omega
  have ha0 : a0 < 256 := by omega
  have hb1 : b1 < 256 := by omega
  have hb0 : b0 < 256 := by omega
  have hz1 : z1 < 256 := by omega
  have hz0 : z0 < 256 := by omega
  have hc1_eq : c1 = (nm256 a1 b1 ^^^ nm256 a1 b0) ^^^ nm256 a0 b1 := nm65536_div256 ha6 hb6
  have hc0_eq : c0 = nm256 (nm256 a1 b1) 128 ^^^ nm256 a0 b0 := nm65536_mod256 ha6 hb6
  have hd_eq : c ^^^ z = (c1 ^^^ z1) * 256 + (c0 ^^^ z0) := by
    have hceq : c = c1 * 256 + c0 := by omega
    have hzeq : z = z1 * 256 + z0 := by omega
    conv => lhs; rw [hceq, hzeq]
    exact add_mul_pow2_xor (k := 8) (by omega) hz0
  let d1 := c1 ^^^ z1
  let d0 := c0 ^^^ z0
  have hd_eq' : c ^^^ z = d1 * 256 + d0 := hd_eq
  have hd1 : d1 < 256 := xor_lt_pow2 (k := 8) (by omega) hz1
  have hd0 : d0 < 256 := xor_lt_pow2 (k := 8) (by omega) hz0
  by_cases hz1_lt : z1 < c1
  · -- CASE 1: z1 < c1 = (a1*b1 ^^^ a1*b0) ^^^ a0*b1
    rw [hc1_eq] at hz1_lt
    rcases xor_lt_of_lt_xor3 (n := 8) (nm256_lt ha1 hb1) (nm256_lt ha1 hb0) (nm256_lt ha0 hb1) hz1_lt with h1 | h2 | h3
    · -- Subcase 1a: u1 * v1 = d1
      let w := (nm256 a1 b0 ^^^ nm256 a0 b1) ^^^ z1
      obtain ⟨a1', b1', ha1', hb1', huv⟩ := nm256_lt_attained_diff ha1 hb1 h1
      let u1 := a1 ^^^ a1'
      let v1 := b1 ^^^ b1'
      have ha1'lt : a1' < 256 := Nat.lt_trans ha1' ha1
      have hb1'lt : b1' < 256 := Nat.lt_trans hb1' hb1
      have hu1 : u1 < 256 := xor_lt_pow2 (k := 8) ha1 ha1'lt
      have hv1 : v1 < 256 := xor_lt_pow2 (k := 8) hb1 hb1'lt
      have hu1v1_eq : nm256 u1 v1 = d1 := by
        rw [huv]; change nm256 a1 b1 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hu1nz : u1 ≠ 0 := by intro h; exact Nat.ne_of_gt ha1' ((xor_eq_zero_iff a1 a1').mp h)
      have hv1nz : v1 ≠ 0 := by intro h; exact Nat.ne_of_gt hb1' ((xor_eq_zero_iff b1 b1').mp h)
      have hd1nz : d1 ≠ 0 := by rw [← hu1v1_eq]; exact nm256_no_zero_div hu1 hv1 hu1nz hv1nz
      let beta := nm256 d0 (inv256 d1)
      have hbeta : beta < 256 := nm256_lt hd0 (inv256_lt hd1)
      let x := sqrt256 (beta ^^^ 128)
      have hxlt : x < 256 := sqrt256_lt (xor_lt_pow2 (k := 8) hbeta (by omega))
      let u0 := nm256 u1 x
      let v0 := nm256 v1 x
      have hu0 : u0 < 256 := nm256_lt hu1 hxlt
      have hv0 : v0 < 256 := nm256_lt hv1 hxlt
      refine ⟨a1' * 256 + (a0 ^^^ u0), b1' * 256 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 8) ha0 hu0; omega
      · have := xor_lt_pow2 (k := 8) hb0 hv0; omega
      · have hxa : a ^^^ (a1' * 256 + (a0 ^^^ u0)) = u1 * 256 + u0 := by
          have haeq : a = a1 * 256 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 8) ha0 (xor_lt_pow2 (k := 8) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1' * 256 + (b0 ^^^ v0)) = v1 * 256 + v0 := by
          have hbeq : b = b1 * 256 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 8) hb0 (xor_lt_pow2 (k := 8) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm65536_parts hu1 hu0 hv1 hv0, hd_eq]
        have hhi : (nm256 u1 v1 ^^^ nm256 u1 v0) ^^^ nm256 u0 v1 = d1 := by
          have heq1 : nm256 u1 v0 = nm256 u0 v1 := by
            show nm256 u1 (nm256 v1 x) = nm256 (nm256 u1 x) v1
            rw [← nm256_assoc hu1 hv1 hxlt, nm256_assoc hu1 hxlt hv1, nm256_comm hxlt hv1, ← nm256_assoc hu1 hv1 hxlt]
          rw [heq1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hu1v1_eq]
        have hlo : nm256 (nm256 u1 v1) 128 ^^^ nm256 u0 v0 = d0 := by
          have hprod : nm256 u0 v0 = nm256 d1 (nm256 x x) := by
            show nm256 (nm256 u1 x) (nm256 v1 x) = nm256 d1 (nm256 x x)
            rw [← hu1v1_eq, nm256_assoc hu1 hxlt (nm256_lt hv1 hxlt), ← nm256_assoc hxlt hv1 hxlt,
                nm256_comm hxlt hv1, nm256_assoc hv1 hxlt hxlt, ← nm256_assoc hu1 hv1 (nm256_lt hxlt hxlt)]
          rw [hprod, hu1v1_eq, nm256_sqrt (xor_lt_pow2 (k := 8) hbeta (by omega)),
              Nat.xor_comm beta 128, nm256_xor_right hd1 (by omega) hbeta,
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          show nm256 d1 (nm256 d0 (inv256 d1)) = d0
          rw [nm256_comm hd0 (inv256_lt hd1), ← nm256_assoc hd1 (inv256_lt hd1) hd0,
              nm256_inv hd1 hd1nz, nm256_one_left hd0]
        rw [hhi, hlo]
    · -- Subcase 1b: u1 * v0 = d1, v1 = 0
      let w := (nm256 a1 b1 ^^^ nm256 a0 b1) ^^^ z1
      obtain ⟨a1', b0', ha1', hb0', huv⟩ := nm256_lt_attained_diff ha1 hb0 h2
      let u1 := a1 ^^^ a1'
      let v0 := b0 ^^^ b0'
      have hu1 : u1 < 256 := xor_lt_pow2 (k := 8) ha1 (Nat.lt_trans ha1' ha1)
      have hv0 : v0 < 256 := xor_lt_pow2 (k := 8) hb0 (Nat.lt_trans hb0' hb0)
      have huv_eq : nm256 u1 v0 = d1 := by
        rw [huv]; change nm256 a1 b0 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hv0nz : v0 ≠ 0 := by intro h; exact Nat.ne_of_gt hb0' ((xor_eq_zero_iff b0 b0').mp h)
      let u0 := nm256 d0 (inv256 v0)
      have hu0 : u0 < 256 := nm256_lt hd0 (inv256_lt hv0)
      refine ⟨a1' * 256 + (a0 ^^^ u0), b1 * 256 + b0', ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 8) ha0 hu0; omega
      · omega
      · have hxa : a ^^^ (a1' * 256 + (a0 ^^^ u0)) = u1 * 256 + u0 := by
          have haeq : a = a1 * 256 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 8) ha0 (xor_lt_pow2 (k := 8) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1 * 256 + b0') = 0 * 256 + v0 := by
          have hbeq : b = b1 * 256 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 8) hb0 (Nat.lt_trans hb0' hb0), Nat.xor_self]
        rw [hxa, hxb, nm65536_parts hu1 hu0 (by omega : 0 < 256) hv0, hd_eq,
            nm256_zero_right hu1, nm256_zero_right hu0, nm256_zero_left (by omega : 128 < 256),
            Nat.zero_xor, Nat.xor_zero, Nat.zero_xor, huv_eq]
        have hu0v0 : nm256 u0 v0 = d0 := by
          show nm256 (nm256 d0 (inv256 v0)) v0 = d0
          rw [nm256_assoc hd0 (inv256_lt hv0) hv0, nm256_comm (inv256_lt hv0) hv0,
              nm256_inv hv0 hv0nz, nm256_one_right hd0]
        rw [hu0v0]
    · -- Subcase 1c: u0 * v1 = d1, u1 = 0
      let w := (nm256 a1 b1 ^^^ nm256 a1 b0) ^^^ z1
      obtain ⟨a0', b1', ha0', hb1', huv⟩ := nm256_lt_attained_diff ha0 hb1 h3
      let u0 := a0 ^^^ a0'
      let v1 := b1 ^^^ b1'
      have hu0 : u0 < 256 := xor_lt_pow2 (k := 8) ha0 (Nat.lt_trans ha0' ha0)
      have hv1 : v1 < 256 := xor_lt_pow2 (k := 8) hb1 (Nat.lt_trans hb1' hb1)
      have huv_eq : nm256 u0 v1 = d1 := by
        rw [huv]; change nm256 a0 b1 ^^^ w = c1 ^^^ z1; dsimp only [w]; rw [hc1_eq]; ac_rfl
      have hu0nz : u0 ≠ 0 := by intro h; exact Nat.ne_of_gt ha0' ((xor_eq_zero_iff a0 a0').mp h)
      let v0 := nm256 d0 (inv256 u0)
      have hv0 : v0 < 256 := nm256_lt hd0 (inv256_lt hu0)
      refine ⟨a1 * 256 + a0', b1' * 256 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · omega
      · have := xor_lt_pow2 (k := 8) hb0 hv0; omega
      · have hxa : a ^^^ (a1 * 256 + a0') = 0 * 256 + u0 := by
          have haeq : a = a1 * 256 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 8) ha0 (Nat.lt_trans ha0' ha0), Nat.xor_self]
        have hxb : b ^^^ (b1' * 256 + (b0 ^^^ v0)) = v1 * 256 + v0 := by
          have hbeq : b = b1 * 256 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 8) hb0 (xor_lt_pow2 (k := 8) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm65536_parts (by omega : 0 < 256) hu0 hv1 hv0, hd_eq,
            nm256_zero_left hv1, nm256_zero_left hv0, nm256_zero_left (by omega : 128 < 256),
            Nat.zero_xor, Nat.zero_xor, Nat.zero_xor, huv_eq]
        have hu0v0 : nm256 u0 v0 = d0 := by
          show nm256 u0 (nm256 d0 (inv256 u0)) = d0
          rw [nm256_comm hd0 (inv256_lt hu0), ← nm256_assoc hu0 (inv256_lt hu0) hd0,
              nm256_inv hu0 hu0nz, nm256_one_left hd0]
        rw [hu0v0]
  · -- CASE 2: z1 = c1 and z0 < c0 = (a1*b1)*128 ^^^ a0*b0
    have hz1_eq : z1 = c1 := by omega
    have hz0_lt : z0 < c0 := by omega
    have hd1_zero : d1 = 0 := by show c1 ^^^ z1 = 0; rw [hz1_eq, Nat.xor_self]
    rw [hc0_eq] at hz0_lt
    rcases xor_lt_of_lt_xor2 (n := 8) (nm256_lt (nm256_lt ha1 hb1) (by omega)) (nm256_lt ha0 hb0) hz0_lt with h1 | h2
    · -- Subcase 2b: w = a0*b0 ^^^ z0 < (a1*b1)*128 = (nm16 (nm16 a1 b1) 8) * 16!
      let w := nm256 a0 b0 ^^^ z0
      have h128_eq : nm256 (nm256 a1 b1) 128 = nm16 (nm16 a1 b1) 8 * 16 := by
        rw [nm256_of_lt16 ha1_16 hb1_16, nm256_mul_128_of_lt16 (nm16_lt ha1_16 hb1_16)]
      rw [h128_eq] at h1
      have hw_hi_lt : w / 16 < nm16 (nm16 a1 b1) 8 := by omega
      have hw_hi_16 : w / 16 < 16 := Nat.lt_trans hw_hi_lt (nm16_lt (nm16_lt ha1_16 hb1_16) (by omega))
      obtain ⟨a1', b1', ha1', hb1', hge8⟩ := nm16_half_trace_fin ⟨a1, ha1_16⟩ ⟨b1, hb1_16⟩ ⟨w / 16, hw_hi_16⟩ hw_hi_lt
      let u1 := a1 ^^^ a1'.val
      let v1 := b1 ^^^ b1'.val
      have hu1_16 : u1 < 16 := xor_lt_pow2 (k := 4) ha1_16 a1'.isLt
      have hv1_16 : v1 < 16 := xor_lt_pow2 (k := 4) hb1_16 b1'.isLt
      have hu1 : u1 < 256 := by omega
      have hv1 : v1 < 256 := by omega
      have hu1nz : u1 ≠ 0 := by intro h; exact Nat.ne_of_gt ha1' ((xor_eq_zero_iff a1 a1'.val).mp h)
      have hv1nz : v1 ≠ 0 := by intro h; exact Nat.ne_of_gt hb1' ((xor_eq_zero_iff b1 b1'.val).mp h)
      have huv_16 : nm16 u1 v1 < 16 := nm16_lt hu1_16 hv1_16
      have huv_nz : nm16 u1 v1 ≠ 0 := nm16_no_zero_div hu1_16 hv1_16 hu1nz hv1nz
      have huv_eq256 : nm256 u1 v1 = nm16 u1 v1 := nm256_of_lt16 hu1_16 hv1_16
      -- Show inv256 (nm256 u1 v1) = inv16 (nm16 u1 v1) (uniqueness of inverse in F_256!)
      have hinv_eq : inv256 (nm256 u1 v1) = inv16 (nm16 u1 v1) := by
        have hin16 : inv16 (nm16 u1 v1) < 16 := inv16_lt huv_16
        have hmul1 : nm256 (nm256 u1 v1) (inv16 (nm16 u1 v1)) = 1 := by
          rw [huv_eq256, nm256_of_lt16 huv_16 hin16, nm16_inv huv_16 huv_nz]
        have hmul2 : nm256 (nm256 u1 v1) (inv256 (nm256 u1 v1)) = 1 :=
          nm256_inv (by omega) (by rw [huv_eq256]; exact huv_nz)
        have hdiff : nm256 (nm256 u1 v1) (inv256 (nm256 u1 v1) ^^^ inv16 (nm16 u1 v1)) = 0 := by
          rw [nm256_xor_right (by omega) (inv256_lt (by omega)) (by omega), hmul2, hmul1, Nat.xor_self]
        if hne : inv256 (nm256 u1 v1) = inv16 (nm16 u1 v1) then exact hne
        else
          exfalso
          have hnz : inv256 (nm256 u1 v1) ^^^ inv16 (nm16 u1 v1) ≠ 0 := by
            intro h; exact hne ((xor_eq_zero_iff _ _).mp h)
          exact nm256_no_zero_div (by omega) (xor_lt_pow2 (k := 8) (inv256_lt (by omega)) (by omega))
            (by rw [huv_eq256]; exact huv_nz) hnz hdiff
      -- Show d0 / 16 = nm16 (nm16 a1 b1) 8 ^^^ w / 16
      have hd0_eq_w : d0 = nm16 (nm16 a1 b1) 8 * 16 ^^^ w := by
        change c0 ^^^ z0 = nm16 (nm16 a1 b1) 8 * 16 ^^^ w
        dsimp only [w]; rw [hc0_eq, h128_eq]; ac_rfl
      have hd0_div16 : d0 / 16 = nm16 (nm16 a1 b1) 8 ^^^ w / 16 := by
        have hw_lt256 : w < 256 := xor_lt_pow2 (k := 8) (nm256_lt ha0 hb0) hz0
        have hweq : w = (w / 16) * 16 + w % 16 := by omega
        have h128e : nm16 (nm16 a1 b1) 8 * 16 = nm16 (nm16 a1 b1) 8 * 16 + 0 := by omega
        rw [hd0_eq_w, h128e, hweq, add_mul_pow2_xor (k := 4) (by omega : 0 < 2 ^ 4) (by omega : w % 16 < 2 ^ 4)]
        have hmodlt : 0 ^^^ w % 16 < 2 ^ 4 := by rw [Nat.zero_xor]; omega
        rw [mul_pow2_add_div (k := 4) hmodlt, ← hweq]
      -- Compute q = nm256 d0 (inv256 (nm256 u1 v1)), and show q >= 128!
      let q := nm256 d0 (inv256 (nm256 u1 v1))
      have hq_lt : q < 256 := nm256_lt hd0 (inv256_lt (nm256_lt hu1 hv1))
      have hq_ge128 : 128 ≤ q := by
        have hq_div : q / 16 = nm16 (d0 / 16) (inv16 (nm16 u1 v1)) := by
          show nm256 d0 (inv256 (nm256 u1 v1)) / 16 = _
          rw [hinv_eq, nm256_div16 hd0 (by have := inv16_lt huv_16; omega)]
          have hin16 : inv16 (nm16 u1 v1) < 16 := inv16_lt huv_16
          rw [Nat.div_eq_of_lt hin16, Nat.mod_eq_of_lt hin16,
              nm16_zero_right (by omega : d0 / 16 < 16), nm16_zero_right (by omega : d0 % 16 < 16),
              Nat.zero_xor, Nat.xor_zero]
        rw [hd0_div16] at hq_div
        have hge8' : 8 ≤ nm16 (nm16 (nm16 a1 b1) 8 ^^^ w / 16) (inv16 (nm16 u1 v1)) := hge8
        omega
      have ha1'_lt : a1'.val < a1 := ha1'
      have hb1'_lt : b1'.val < b1 := hb1'
      have hq128_lt : q ^^^ 128 < 128 := by
        have h1 : q = 1 * 2 ^ 7 + (q - 128) := by omega
        have h2 : (128 : Nat) = 1 * 2 ^ 7 + 0 := rfl
        rw [h1, h2, add_mul_pow2_xor (k := 7) (by omega) (by omega), Nat.xor_self, Nat.xor_zero]
        omega
      obtain ⟨hxlt, hxsq⟩ := quad256_spec hq128_lt
      let x := quad256 (q ^^^ 128)
      let y := x ^^^ 1
      have hylt : y < 256 := xor_lt_pow2 (k := 8) hxlt (by omega)
      let u0 := nm256 u1 x
      let v0 := nm256 v1 y
      have hu0 : u0 < 256 := nm256_lt hu1 hxlt
      have hv0 : v0 < 256 := nm256_lt hv1 hylt
      refine ⟨a1'.val * 256 + (a0 ^^^ u0), b1'.val * 256 + (b0 ^^^ v0), ?_, ?_, ?_⟩
      · have := xor_lt_pow2 (k := 8) ha0 hu0; omega
      · have := xor_lt_pow2 (k := 8) hb0 hv0; omega
      · have hxa : a ^^^ (a1'.val * 256 + (a0 ^^^ u0)) = u1 * 256 + u0 := by
          have haeq : a = a1 * 256 + a0 := by omega
          conv => lhs; rw [haeq]
          rw [add_mul_pow2_xor (k := 8) ha0 (xor_lt_pow2 (k := 8) ha0 hu0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hxb : b ^^^ (b1'.val * 256 + (b0 ^^^ v0)) = v1 * 256 + v0 := by
          have hbeq : b = b1 * 256 + b0 := by omega
          conv => lhs; rw [hbeq]
          rw [add_mul_pow2_xor (k := 8) hb0 (xor_lt_pow2 (k := 8) hb0 hv0),
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hxa, hxb, nm65536_parts hu1 hu0 hv1 hv0, hd_eq', hd1_zero]
        have hhi : (nm256 u1 v1 ^^^ nm256 u1 v0) ^^^ nm256 u0 v1 = 0 := by
          show (nm256 u1 v1 ^^^ nm256 u1 (nm256 v1 (x ^^^ 1))) ^^^ nm256 (nm256 u1 x) v1 = 0
          rw [nm256_xor_right hv1 hxlt (by omega), nm256_one_right hv1,
              nm256_xor_right hu1 (nm256_lt hv1 hxlt) hv1,
              nm256_assoc hu1 hxlt hv1, nm256_comm hxlt hv1, ← nm256_assoc hu1 hv1 hxlt,
              nm256_assoc hu1 hv1 hxlt]
          rw [Nat.xor_comm (nm256 u1 (nm256 v1 x)) (nm256 u1 v1), ← Nat.xor_assoc, Nat.xor_self,
              Nat.zero_xor, Nat.xor_self]
        have hlo : nm256 (nm256 u1 v1) 128 ^^^ nm256 u0 v0 = d0 := by
          have huv_lt256 : nm256 u1 v1 < 256 := nm256_lt hu1 hv1
          have huv_nz256 : nm256 u1 v1 ≠ 0 := nm256_no_zero_div hu1 hv1 hu1nz hv1nz
          have hprod : nm256 u0 v0 = nm256 (nm256 u1 v1) (nm256 x y) := by
            show nm256 (nm256 u1 x) (nm256 v1 y) = nm256 (nm256 u1 v1) (nm256 x y)
            rw [nm256_assoc hu1 hxlt (nm256_lt hv1 hylt), ← nm256_assoc hxlt hv1 hylt,
                nm256_comm hxlt hv1, nm256_assoc hv1 hxlt hylt, ← nm256_assoc hu1 hv1 (nm256_lt hxlt hylt)]
          have hxy : nm256 x y = q ^^^ 128 := by
            show nm256 x (x ^^^ 1) = q ^^^ 128
            rw [nm256_xor_right hxlt hxlt (by omega), nm256_one_right hxlt]; exact hxsq
          rw [hprod, hxy, Nat.xor_comm q 128, nm256_xor_right huv_lt256 (by omega) hq_lt,
              ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          show nm256 (nm256 u1 v1) (nm256 d0 (inv256 (nm256 u1 v1))) = d0
          rw [nm256_comm hd0 (inv256_lt huv_lt256), ← nm256_assoc huv_lt256 (inv256_lt huv_lt256) hd0,
              nm256_inv huv_lt256 huv_nz256, nm256_one_left hd0]
        rw [hhi, hlo]
    · -- Subcase 2a: (a1*b1)*128 ^^^ z0 < a0*b0 => u1 = 0, v1 = 0!
      let w := nm256 (nm256 a1 b1) 128 ^^^ z0
      obtain ⟨a0', b0', ha0', hb0', huv⟩ := nm256_lt_attained_diff ha0 hb0 h2
      refine ⟨a1 * 256 + a0', b1 * 256 + b0', by omega, by omega, ?_⟩
      have hxa : a ^^^ (a1 * 256 + a0') = 0 * 256 + (a0 ^^^ a0') := by
        have haeq : a = a1 * 256 + a0 := by omega
        conv => lhs; rw [haeq]
        rw [add_mul_pow2_xor (k := 8) ha0 (Nat.lt_trans ha0' ha0), Nat.xor_self]
      have hxb : b ^^^ (b1 * 256 + b0') = 0 * 256 + (b0 ^^^ b0') := by
        have hbeq : b = b1 * 256 + b0 := by omega
        conv => lhs; rw [hbeq]
        rw [add_mul_pow2_xor (k := 8) hb0 (Nat.lt_trans hb0' hb0), Nat.xor_self]
      rw [hxa, hxb, nm65536_parts (by omega : 0 < 256) (xor_lt_pow2 (k := 8) ha0 (Nat.lt_trans ha0' ha0))
          (by omega : 0 < 256) (xor_lt_pow2 (k := 8) hb0 (Nat.lt_trans hb0' hb0)), hd_eq', hd1_zero]
      rw [nm256_zero_left (by omega : 0 < 256), nm256_zero_left (xor_lt_pow2 (k := 8) hb0 (Nat.lt_trans hb0' hb0)),
          nm256_zero_right (xor_lt_pow2 (k := 8) ha0 (Nat.lt_trans ha0' ha0)), nm256_zero_left (by omega : 128 < 256)]
      simp only [Nat.zero_xor, Nat.zero_mul, Nat.zero_add]
      rw [huv]; show nm256 a0 b0 ^^^ (nm256 (nm256 a1 b1) 128 ^^^ z0) = c0 ^^^ z0
      rw [hc0_eq]; ac_rfl

end NimField
