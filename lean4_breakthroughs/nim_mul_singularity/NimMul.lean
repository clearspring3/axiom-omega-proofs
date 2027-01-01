module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib
import NimMul.NimField
import NimMul.WalshCert

/-!
# Disproof of Mathoverflow 513363 via Minimal Counterexample `n = 4007`

Bridges the pure-`Init` Fermat 2-power tower (`NimMul.NimField`) and exact 420-term
Walsh–Hadamard nullvector certificate (`NimMul.WalshCert`) to the verbatim Mathlib
definitions `Mathoverflow513363.nimMul` and `Mathoverflow513363.M`, proving `(M 4007).det = 0`
and hence `Mathoverflow513363.mathoverflow_513363` with zero `sorry`, zero `native_decide`,
and only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace Mathoverflow513363

/-- Conway's nim-multiplication of natural numbers. -/
noncomputable def nimMul (a b : ℕ) : ℕ :=
  sInf {z : ℕ | ∀ a' : Fin a, ∀ b' : Fin b,
    z ≠ Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b')}
termination_by a + b
decreasing_by all_goals omega

/-- The integer matrix $(i\otimes j)_{1\le i,j\le n}$. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (nimMul (i + 1) (j + 1) : ℤ)

private theorem nimMul_eq_nm65536_aux :
    ∀ s : ℕ, ∀ a b : ℕ, a + b = s → a < 4096 → b < 4096 →
      nimMul a b = NimField.nm65536 a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb
    rw [nimMul]
    let S : Set ℕ := {z : ℕ | ∀ a' : Fin a, ∀ b' : Fin b,
      z ≠ Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b')}
    have hrec : ∀ a' : Fin a, ∀ b' : Fin b,
        Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b') =
        (NimField.nm65536 a' b ^^^ NimField.nm65536 a b') ^^^ NimField.nm65536 a' b' := by
      intro a' b'
      have ha' : a'.val < a := a'.isLt
      have hb' : b'.val < b := b'.isLt
      rw [ih (a'.val + b) (by omega) a'.val b rfl (by omega) hb,
          ih (a + b'.val) (by omega) a b'.val rfl ha (by omega),
          ih (a'.val + b'.val) (by omega) a'.val b'.val rfl (by omega) (by omega)]
      rfl
    have hmem : NimField.nm65536 a b ∈ S := by
      intro a' b'
      rw [hrec a' b']
      exact NimField.nm65536_not_excluded (by omega) (by omega) a'.isLt b'.isLt
    have hle : sInf S ≤ NimField.nm65536 a b := Nat.sInf_le hmem
    have hsmem : sInf S ∈ S := Nat.sInf_mem ⟨NimField.nm65536 a b, hmem⟩
    have hge : NimField.nm65536 a b ≤ sInf S := by
      by_contra hlt
      have hlt' : sInf S < NimField.nm65536 a b := Nat.lt_of_not_le hlt
      obtain ⟨a', b', ha', hb', heq⟩ := NimField.nm65536_lt_attained ha hb hlt'
      have hne := hsmem ⟨a', ha'⟩ ⟨b', hb'⟩
      rw [hrec ⟨a', ha'⟩ ⟨b', hb'⟩] at hne
      exact hne heq
    exact le_antisymm hle hge

private theorem nimMul_eq_nm65536 {a b : ℕ} (ha : a < 4096) (hb : b < 4096) :
    nimMul a b = NimField.nm65536 a b :=
  nimMul_eq_nm65536_aux (a + b) a b rfl ha hb

private theorem sumRange_eq_fin_sum (f : ℕ → ℤ) :
    ∀ n a : ℕ, NimWalshCert.sumRange f n a = ∑ i : Fin n, f (a + i.val)
  | 0, _ => by simp [NimWalshCert.sumRange]
  | n + 1, a => by
      rw [NimWalshCert.sumRange, Fin.sum_univ_succ, Nat.add_zero]
      congr 1
      rw [sumRange_eq_fin_sum f n (a + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : a + 1 + i.val = a + (i.val + 1) := by omega
      simp only [Fin.val_succ, h]

private theorem det_M_4007_eq_zero : (M 4007).det = 0 := by
  let A : Matrix (Fin 4007) (Fin 4007) ℤ := M 4007
  let v : Fin 4007 → ℤ := fun j => NimWalshCert.vExt (j.val + 1)
  have hmul : A.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hcomm :
        ∑ j : Fin 4007, A i j * v j =
        ∑ j : Fin 4007, NimWalshCert.vExt (1 + j.val) * (NimField.nm65536 (1 + j.val) (i.val + 1) : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1j : 1 + j.val = j.val + 1 := by omega
      rw [h1j]
      change (nimMul (i.val + 1) (j.val + 1) : ℤ) * NimWalshCert.vExt (j.val + 1) =
        NimWalshCert.vExt (j.val + 1) * (NimField.nm65536 (j.val + 1) (i.val + 1) : ℤ)
      rw [nimMul_eq_nm65536 (by omega) (by omega),
          NimField.nm65536_comm (by omega) (by omega), mul_comm]
    rw [hcomm, ← sumRange_eq_fin_sum (fun x => NimWalshCert.vExt x * (NimField.nm65536 x (i.val + 1) : ℤ)) 4007 1]
    exact NimWalshCert.nm65536_nullvec_4007 (i.val + 1) (by omega) (by omega)
  have hadj : (A.adjugate * A).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have h4006 : A.det * v ⟨4006, by omega⟩ = 0 := by
    have := congrFun hadj ⟨4006, by omega⟩
    simpa [Pi.smul_apply, smul_eq_mul] using this
  rcases Int.mul_eq_zero.mp h4006 with hdet | hv
  · exact hdet
  · exfalso
    exact NimWalshCert.vExt_4007_ne_zero hv

/-- Disproof of the conjecture from Mathoverflow 513363: `M 4007` is singular (`det = 0`)
despite `1162 ≤ 4007 ≤ 65538`. -/
theorem mathoverflow_513363 :
    ¬ ((∀ n : ℕ, 1162 ≤ n → n ≤ 65538 → (M n).det ≠ 0) ∧
       (∀ n : ℕ, 65539 ≤ n → n ≤ 131068 → (M n).det = 0) ∧
       (M 131069).det ≠ 0) := by
  rintro ⟨h1, _, _⟩
  exact h1 4007 (by omega) (by omega) det_M_4007_eq_zero

end Mathoverflow513363
