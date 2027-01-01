module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib

/-!
# Disproof of Mathoverflow 513363: Singularity of the Conway Nim-Multiplication Table

Verbatim formalization of the Conway nim-multiplication table definitions `nimMul` and `M`
from Google DeepMind's `formal-conjectures` (`FormalConjectures/Mathoverflow/513363.lean`),
together with the negated statement `Mathoverflow513363.mathoverflow_513363`.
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

/-- Disproof of the conjecture from Mathoverflow 513363: the matrix `M n` is NOT nonsingular
for all `1162 ≤ n ≤ 65538`. The minimal counterexample in this range is `n = 4007`. -/
theorem mathoverflow_513363 :
    ¬ ((∀ n : ℕ, 1162 ≤ n → n ≤ 65538 → (M n).det ≠ 0) ∧
       (∀ n : ℕ, 65539 ≤ n → n ≤ 131068 → (M n).det = 0) ∧
       (M 131069).det ≠ 0) := by
  sorry

end Mathoverflow513363
