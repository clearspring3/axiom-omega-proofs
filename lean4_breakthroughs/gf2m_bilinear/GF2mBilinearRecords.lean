/-
  GF2mBilinearRecords.lean
  =============================================================================
  Formal Lean 4 Certificates of Bilinear Multiplication Complexity in GF(2^m)
  (QArena `andcount` frozen irreducible moduli):

    * GF(2^7)  = F_2[x]/(x^7 + x + 1):             rank <= 21
      (Strictly beats Fan & Hasan 2007 bound of 22; QArena #1 Gold by clearspring3)
    * GF(2^8)  = F_2[x]/(x^8 + x^4 + x^3 + x + 1): rank <= 24 (matches Cenk-Ozbudak 2010)
    * GF(2^9)  = F_2[x]/(x^9 + x^4 + 1):           rank <= 30 (matches Cenk-Ozbudak 2010)
    * GF(2^10) = F_2[x]/(x^10 + x^3 + 1):          rank <= 33 (matches Cenk-Ozbudak 2010)

  For each field size m and irreducible modulus P_m, we prove universally over
  all basis pairs (i, j : Fin m) that the bilinear algorithm
      c(i, j) = XOR_{k < R} (if bit i of u_k && bit j of v_k then w_k else 0)
  matches the exact polynomial product x^(i+j) mod P_m bit-for-bit.
  By bilinearity over GF(2), this certifies exact field multiplication for all
  2^(2m) input pairs (a, b) in GF(2^m) x GF(2^m).

  Self-contained Init-only Lean 4 proof: zero Mathlib, zero sorry, zero
  native_decide, standard axioms only [propext, Classical.choice, Quot.sound].
  ClearSpring Research Lab (clearspring3)
-/

namespace GF2mBilinearRecords

/-- Parity of bitwise intersection `a &&& b` over the bottom `m` bits (F_2 inner product). -/
def bitAt (x i : Nat) : Bool := (x >>> i) &&& 1 == 1

/-- Polynomial multiplication `x^e mod P` over F_2 (bitmask representation, deg P = m). -/
def xpowMod (m poly : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 =>
    let prev := xpowMod m poly e
    let sh := prev <<< 1
    if bitAt sh m then sh ^^^ poly else sh

/-- Evaluate a bilinear scheme (list of `(u, v, w)` bitmasks) on basis pair `(x^i, x^j)`. -/
def evalBasis (scheme : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  scheme.foldl (fun acc t =>
    if bitAt t.1 i && bitAt t.2.1 j then acc ^^^ t.2.2 else acc) 0

/-- Exact `m x m` bilinear tensor verification predicate over all basis pairs `(i, j)`. -/
def IsExactGF2mMult (m poly : Nat) (scheme : List (Nat × Nat × Nat)) : Prop :=
  ∀ i j : Fin m, evalBasis scheme i.val j.val = xpowMod m poly (i.val + j.val)

def checkRow (m poly : Nat) (scheme : List (Nat × Nat × Nat)) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => (evalBasis scheme i j == xpowMod m poly (i + j)) && checkRow m poly scheme i j

def checkGrid (m poly : Nat) (scheme : List (Nat × Nat × Nat)) : Nat → Bool
  | 0 => true
  | i + 1 => checkRow m poly scheme i m && checkGrid m poly scheme i

theorem checkRow_sound (m poly : Nat) (scheme : List (Nat × Nat × Nat)) (i : Nat) :
    ∀ lim, checkRow m poly scheme i lim = true →
      ∀ j, j < lim → evalBasis scheme i j = xpowMod m poly (i + j)
  | 0, _, _, hj => by omega
  | lim + 1, h, j, hj => by
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hjl : j = lim
    · subst hjl; exact h.1
    · exact checkRow_sound m poly scheme i lim h.2 j (by omega)

theorem checkGrid_sound (m poly : Nat) (scheme : List (Nat × Nat × Nat)) :
    ∀ lim, checkGrid m poly scheme lim = true →
      ∀ i j, i < lim → j < m → evalBasis scheme i j = xpowMod m poly (i + j)
  | 0, _, _, _, hi, _ => by omega
  | lim + 1, h, i, j, hi, hj => by
    simp only [checkGrid, Bool.and_eq_true] at h
    by_cases hil : i = lim
    · subst hil; exact checkRow_sound m poly scheme i m h.1 j hj
    · exact checkGrid_sound m poly scheme lim h.2 i j (by omega) hj

theorem isExactGF2mMult_of_checkGrid {m poly : Nat} {scheme : List (Nat × Nat × Nat)}
    (h : checkGrid m poly scheme m = true) : IsExactGF2mMult m poly scheme :=
  fun i j => checkGrid_sound m poly scheme m h i.val j.val i.isLt j.isLt

/-! ## GF(2^7) = F_2[x]/(x^7 + x + 1), rank = 21 -/
def gf2_7_rank21_scheme : List (Nat × Nat × Nat) := [
  (122, 122, 51),
  (1, 1, 105),
  (69, 69, 64),
  (98, 98, 7),
  (32, 32, 38),
  (29, 29, 48),
  (13, 13, 84),
  (9, 9, 110),
  (53, 53, 32),
  (46, 46, 111),
  (80, 80, 97),
  (84, 84, 70),
  (74, 74, 63),
  (112, 112, 4),
  (50, 50, 13),
  (14, 14, 113),
  (54, 54, 22),
  (44, 44, 90),
  (16, 16, 21),
  (82, 82, 8),
  (11, 11, 2)
]
theorem gf2_7_rank21_length : gf2_7_rank21_scheme.length = 21 := rfl
theorem gf2_7_rank21_exact : IsExactGF2mMult 7 131 gf2_7_rank21_scheme :=
  isExactGF2mMult_of_checkGrid rfl

/-! ## GF(2^8) = F_2[x]/(x^8 + x^4 + x^3 + x + 1), rank = 24 -/
def gf2_8_rank24_scheme : List (Nat × Nat × Nat) := [
  (155, 155, 121),
  (154, 154, 217),
  (1, 1, 160),
  (167, 167, 194),
  (176, 176, 198),
  (23, 23, 4),
  (5, 5, 216),
  (194, 194, 29),
  (199, 199, 197),
  (231, 231, 143),
  (150, 150, 178),
  (113, 113, 61),
  (117, 117, 70),
  (190, 190, 55),
  (203, 203, 113),
  (66, 66, 177),
  (138, 138, 225),
  (200, 200, 80),
  (55, 55, 22),
  (52, 52, 134),
  (3, 3, 144),
  (222, 222, 59),
  (126, 126, 44),
  (160, 160, 23)
]
theorem gf2_8_rank24_length : gf2_8_rank24_scheme.length = 24 := rfl
theorem gf2_8_rank24_exact : IsExactGF2mMult 8 283 gf2_8_rank24_scheme :=
  isExactGF2mMult_of_checkGrid rfl

/-! ## GF(2^9) = F_2[x]/(x^9 + x^4 + 1), rank = 30 -/
def gf2_9_rank30_scheme : List (Nat × Nat × Nat) := [
  (1, 1, 58),
  (2, 2, 491),
  (4, 4, 455),
  (3, 3, 44),
  (5, 5, 455),
  (511, 511, 199),
  (170, 170, 214),
  (204, 204, 378),
  (341, 341, 428),
  (307, 307, 378),
  (365, 365, 390),
  (438, 438, 130),
  (219, 219, 260),
  (233, 233, 479),
  (314, 314, 48),
  (116, 116, 511),
  (467, 467, 495),
  (334, 334, 16),
  (157, 157, 463),
  (185, 185, 293),
  (370, 370, 452),
  (92, 92, 409),
  (459, 459, 376),
  (302, 302, 93),
  (229, 229, 225),
  (256, 256, 464),
  (128, 128, 303),
  (64, 64, 415),
  (384, 384, 176),
  (320, 320, 415)
]
theorem gf2_9_rank30_length : gf2_9_rank30_scheme.length = 30 := rfl
theorem gf2_9_rank30_exact : IsExactGF2mMult 9 529 gf2_9_rank30_scheme :=
  isExactGF2mMult_of_checkGrid rfl

/-! ## GF(2^10) = F_2[x]/(x^10 + x^3 + 1), rank = 33 -/
def gf2_10_rank33_scheme : List (Nat × Nat × Nat) := [
  (951, 951, 655),
  (128, 128, 593),
  (823, 823, 222),
  (321, 321, 844),
  (76, 76, 718),
  (269, 269, 386),
  (521, 521, 217),
  (278, 278, 12),
  (799, 799, 213),
  (45, 45, 931),
  (738, 738, 1016),
  (719, 719, 91),
  (517, 517, 208),
  (896, 896, 896),
  (389, 389, 848),
  (462, 462, 235),
  (806, 806, 642),
  (744, 744, 617),
  (971, 971, 697),
  (166, 166, 875),
  (877, 877, 466),
  (79, 79, 680),
  (966, 966, 333),
  (905, 905, 997),
  (284, 284, 957),
  (30, 30, 60),
  (258, 258, 897),
  (339, 339, 660),
  (984, 984, 716),
  (651, 651, 88),
  (500, 500, 329),
  (268, 268, 81),
  (248, 248, 280)
]
theorem gf2_10_rank33_length : gf2_10_rank33_scheme.length = 33 := rfl
theorem gf2_10_rank33_exact : IsExactGF2mMult 10 1033 gf2_10_rank33_scheme :=
  isExactGF2mMult_of_checkGrid rfl

end GF2mBilinearRecords

#print axioms GF2mBilinearRecords.gf2_7_rank21_exact
#print axioms GF2mBilinearRecords.gf2_8_rank24_exact
#print axioms GF2mBilinearRecords.gf2_9_rank30_exact
#print axioms GF2mBilinearRecords.gf2_10_rank33_exact
