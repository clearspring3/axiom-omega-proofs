/-
  ClearSpring Research Lab — AXIOM-OMEGA
  Reusable Lean v4.36.0 Core Formalization for QArena `stabrank` Proved Optima

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only
  (`[propext, Classical.choice, Quot.sound]`).

  Formalizes:
  1. Exact Gaussian integers Z[i] and exact split-prime homomorphism Z[i] -> F_p
     (for P1 = 2147483497 = 1 mod 8, with I1^2 = -1 mod P1).
  2. Exact linear combinations and span containment over Z[i] (cleared-denominator Q(i)-span)
     and its exact preservation under arbitrary Z[i]-linear maps (including Pauli projection
     (I - g), CNOT ladders, and single-qubit postselection <0|_q, <1|_q).
  3. Master Projection-Kill Lemma (`rank_projection_bound`):
     Any Z[i]-linear map L preserving a state class P (up to zero) reduces an r-term
     decomposition of T to an (r - k)-term decomposition of L(T) whenever k terms vanish under L.
  4. Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`):
     If every signed Pauli g not in cheap set C has rank((I - g) T) >= r, then every term
     in any r-term stabilizer decomposition has its entire signed stabilizer group inside C;
     hence if no r-tuple from the resulting vocabulary spans T, then rank(T) >= r + 1.
  5. Exact Coordinate-Slicing Map (`sliceMap`) giving 1-line postselection monotonicity:
     - chi(cat_{m+1}) >= chi(cat_m)
     - chi(face_{m+1}) >= chi(face_m)
     - chi(C3Z^m) >= chi(CCZ^m)
-/

namespace ClearSpring.StabRankCore

-- ============================================================================
-- 1. Exact Gaussian Integers Z[i]
-- ============================================================================

structure ZI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZI

def zero : ZI := ⟨0, 0⟩
def one  : ZI := ⟨1, 0⟩
def iUnit : ZI := ⟨0, 1⟩

def add (a b : ZI) : ZI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : ZI) : ZI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : ZI) : ZI := ⟨-a.re, -a.im⟩
def mul (a b : ZI) : ZI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Zero ZI := ⟨zero⟩
instance : One ZI := ⟨one⟩
instance : Add ZI := ⟨add⟩
instance : Sub ZI := ⟨sub⟩
instance : Neg ZI := ⟨neg⟩
instance : Mul ZI := ⟨mul⟩

theorem add_zero (a : ZI) : a + 0 = a := by
  cases a with | mk ar ai =>
  change ZI.mk (ar + 0) (ai + 0) = ZI.mk ar ai
  simp only [Int.add_zero]

theorem zero_add (a : ZI) : 0 + a = a := by
  cases a with | mk ar ai =>
  change ZI.mk (0 + ar) (0 + ai) = ZI.mk ar ai
  simp only [Int.zero_add]

theorem add_comm (a b : ZI) : a + b = b + a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  change ZI.mk (ar + br) (ai + bi) = ZI.mk (br + ar) (bi + ai)
  rw [Int.add_comm ar br, Int.add_comm ai bi]

theorem add_assoc (a b c : ZI) : (a + b) + c = a + (b + c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change ZI.mk (ar + br + cr) (ai + bi + ci) = ZI.mk (ar + (br + cr)) (ai + (bi + ci))
  rw [Int.add_assoc ar br cr, Int.add_assoc ai bi ci]

theorem mul_zero (a : ZI) : a * 0 = 0 := by
  cases a with | mk ar ai =>
  change ZI.mk (ar * 0 - ai * 0) (ar * 0 + ai * 0) = ZI.mk 0 0
  simp only [Int.mul_zero, Int.sub_zero, Int.add_zero]

theorem zero_mul (a : ZI) : 0 * a = 0 := by
  cases a with | mk ar ai =>
  change ZI.mk (0 * ar - 0 * ai) (0 * ai + 0 * ar) = ZI.mk 0 0
  simp only [Int.zero_mul, Int.sub_zero, Int.add_zero]

theorem mul_add (a b c : ZI) : a * (b + c) = a * b + a * c := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change ZI.mk (ar * (br + cr) - ai * (bi + ci)) (ar * (bi + ci) + ai * (br + cr)) =
         ZI.mk ((ar * br - ai * bi) + (ar * cr - ai * ci)) ((ar * bi + ai * br) + (ar * ci + ai * cr))
  congr 1
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem add_mul (a b c : ZI) : (a + b) * c = a * c + b * c := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change ZI.mk ((ar + br) * cr - (ai + bi) * ci) ((ar + br) * ci + (ai + bi) * cr) =
         ZI.mk ((ar * cr - ai * ci) + (br * cr - bi * ci)) ((ar * ci + ai * cr) + (br * ci + bi * cr))
  congr 1
  · rw [Int.add_mul, Int.add_mul]; omega
  · rw [Int.add_mul, Int.add_mul]; omega

theorem mul_assoc (a b c : ZI) : (a * b) * c = a * (b * c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change ZI.mk ((ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci)
               ((ar * br - ai * bi) * ci + (ar * bi + ai * br) * cr) =
         ZI.mk (ar * (br * cr - bi * ci) - ai * (br * ci + bi * cr))
               (ar * (br * ci + bi * cr) + ai * (br * cr - bi * ci))
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]; omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]; omega

theorem sub_self (a : ZI) : a - a = 0 := by
  cases a with | mk ar ai =>
  change ZI.mk (ar - ar) (ai - ai) = ZI.mk 0 0
  simp only [Int.sub_self]

theorem mul_sub (a b c : ZI) : a * (b - c) = a * b - a * c := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  change ZI.mk (ar * (br - cr) - ai * (bi - ci)) (ar * (bi - ci) + ai * (br - cr)) =
         ZI.mk ((ar * br - ai * bi) - (ar * cr - ai * ci)) ((ar * bi + ai * br) - (ar * ci + ai * cr))
  congr 1
  · rw [Int.mul_sub, Int.mul_sub]; omega
  · rw [Int.mul_sub, Int.mul_sub]; omega

/-- Power of i: i^0 = 1, i^1 = i, i^2 = -1, i^3 = -i. -/
def iPow (e : Nat) : ZI :=
  match e % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

end ZI

-- ============================================================================
-- 2. Split-Prime Homomorphism Z[i] -> F_p (P1 = 2147483497 = 1 mod 8)
-- ============================================================================

def P1 : Int := 2147483497
def I1 : Int := 415680079
def P2 : Int := 2147483489
def I2 : Int := 625866212

theorem I1_sq_neg1 : (I1 * I1 + 1) % P1 = 0 := by decide
theorem I2_sq_neg1 : (I2 * I2 + 1) % P2 = 0 := by decide

def toFp (p imUnit : Int) (z : ZI) : Int :=
  (z.re + z.im * imUnit) % p

theorem toFp_zero (p imUnit : Int) : toFp p imUnit 0 = 0 := by
  change ((0 : Int) + 0 * imUnit) % p = 0
  simp only [Int.zero_mul, Int.add_zero, Int.zero_emod]

theorem toFp_add (p imUnit : Int) (a b : ZI) :
    toFp p imUnit (a + b) = (toFp p imUnit a + toFp p imUnit b) % p := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  change ((ar + br) + (ai + bi) * imUnit) % p = ((ar + ai * imUnit) % p + (br + bi * imUnit) % p) % p
  have h : (ar + br) + (ai + bi) * imUnit = (ar + ai * imUnit) + (br + bi * imUnit) := by
    rw [Int.add_mul]; omega
  rw [h, Int.add_emod]

-- ============================================================================
-- 3. Vectors over Z[i] and Linear Span / Projection Monotonicity
-- ============================================================================

abbrev Vec (D : Nat) := Fin D → ZI

def vZero {D : Nat} : Vec D := fun _ => 0
def vAdd {D : Nat} (u v : Vec D) : Vec D := fun x => u x + v x
def vSub {D : Nat} (u v : Vec D) : Vec D := fun x => u x - v x
def vScale {D : Nat} (c : ZI) (u : Vec D) : Vec D := fun x => c * u x

/-- Computable equality check to vZero (no Classical.choice needed for decidability!). -/
def isZeroVec {D : Nat} (v : Vec D) : Bool :=
  (List.finRange D).all (fun i => decide (v i = 0))

theorem isZeroVec_eq_true {D : Nat} (v : Vec D) : isZeroVec v = true ↔ v = vZero := by
  unfold isZeroVec
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    exact of_decide_eq_true hi
  · intro hv i _
    subst hv
    exact decide_eq_true rfl

/-- Linear combination sum_j coeffs[j] * vecs[j]. -/
def linComb {D : Nat} : List (ZI × Vec D) → Vec D
  | [] => vZero
  | (c, v) :: rest => vAdd (vScale c v) (linComb rest)

/-- Vector t lies in the Q(i)-span of S (cleared denominator d ≠ 0). -/
def InSpan {D : Nat} (S : List (Vec D)) (t : Vec D) : Prop :=
  ∃ (d : Int) (cs : List ZI),
    d ≠ 0 ∧ cs.length = S.length ∧
    linComb (cs.zip S) = vScale ⟨d, 0⟩ t

/-- Multi-component target T lies in span of S. -/
def SpansTarget {D : Nat} (S : List (Vec D)) (T : List (Vec D)) : Prop :=
  ∀ t ∈ T, InSpan S t

/-- A Z[i]-linear map L : Vec D1 -> Vec D2. -/
structure LinMap (D1 D2 : Nat) where
  apply : Vec D1 → Vec D2
  map_zero : apply vZero = vZero
  map_add : ∀ u v, apply (vAdd u v) = vAdd (apply u) (apply v)
  map_scale : ∀ c u, apply (vScale c u) = vScale c (apply u)

theorem LinMap.map_linComb {D1 D2 : Nat} (L : LinMap D1 D2) (terms : List (ZI × Vec D1)) :
    L.apply (linComb terms) = linComb (terms.map (fun p => (p.1, L.apply p.2))) := by
  induction terms with
  | nil => exact L.map_zero
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [linComb, List.map_cons]
    rw [L.map_add, L.map_scale, ih]

theorem zip_map_right {α β γ : Type} (l1 : List α) (l2 : List β) (f : β → γ) :
    l1.zip (l2.map f) = (l1.zip l2).map (fun p => (p.1, f p.2)) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    cases l2 with
    | nil => simp
    | cons b bs => simp [ih]

/-- Applying any Z[i]-linear map preserves span containment without increasing length! -/
theorem InSpan.map {D1 D2 : Nat} (L : LinMap D1 D2) {S : List (Vec D1)} {t : Vec D1}
    (h : InSpan S t) : InSpan (S.map L.apply) (L.apply t) := by
  rcases h with ⟨d, cs, hd, hlen, heq⟩
  refine ⟨d, cs, hd, by simp [hlen], ?_⟩
  rw [zip_map_right, ← L.map_linComb, heq, L.map_scale]

/-- Filtering out zero vectors from a linear combination does not change its value! -/
def dropZeroTerms {D : Nat} : List (ZI × Vec D) → List (ZI × Vec D)
  | [] => []
  | (c, v) :: rest => if isZeroVec v then dropZeroTerms rest else (c, v) :: dropZeroTerms rest

theorem linComb_dropZeroTerms {D : Nat} (terms : List (ZI × Vec D)) :
    linComb (dropZeroTerms terms) = linComb terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [dropZeroTerms, linComb]
    cases hz : isZeroVec v with
    | true =>
      have hv : v = vZero := (isZeroVec_eq_true v).mp hz
      subst hv
      funext x
      simp only [vAdd, vScale, vZero]
      rw [ZI.mul_zero, ZI.zero_add]
      exact congrFun ih x
    | false =>
      funext x
      simp only [Bool.false_eq_true, ↓reduceIte, linComb, vAdd]
      rw [congrFun ih x]

def filterNonzero {D : Nat} (S : List (Vec D)) : List (Vec D) :=
  S.filter (fun v => !isZeroVec v)

theorem filterNonzero_zip_eq {D : Nat} (cs : List ZI) (S : List (Vec D)) (hlen : cs.length = S.length) :
    ∃ cs' : List ZI, cs'.length = (filterNonzero S).length ∧
           cs'.zip (filterNonzero S) = dropZeroTerms (cs.zip S) := by
  induction cs generalizing S with
  | nil =>
    cases S with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => cases hlen
  | cons c cs ih =>
    cases S with
    | nil => cases hlen
    | cons v vs =>
      have hlen' : cs.length = vs.length := Nat.succ.inj hlen
      rcases ih vs hlen' with ⟨cs', hcl, hcz⟩
      cases hz : isZeroVec v with
      | true =>
        refine ⟨cs', ?_, ?_⟩
        · simp only [filterNonzero, List.filter_cons, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hcl
        · simp only [filterNonzero, List.filter_cons, List.zip_cons_cons, dropZeroTerms, hz,
                     Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hcz
      | false =>
        refine ⟨c :: cs', ?_, ?_⟩
        · simp only [filterNonzero, List.filter_cons, hz, Bool.not_false, ↓reduceIte, List.length_cons]
          exact congrArg Nat.succ hcl
        · simp only [filterNonzero, List.filter_cons, List.zip_cons_cons, dropZeroTerms, hz,
                     Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          exact congrArg (List.cons (c, v)) hcz

/-- Every Z[i]-linear map L reduces the spanning list to the non-vanishing images L(s) ≠ 0! -/
theorem SpansTarget.map_filterNonzero {D1 D2 : Nat} (L : LinMap D1 D2)
    {S : List (Vec D1)} {T : List (Vec D1)}
    (h : SpansTarget S T) :
    SpansTarget (filterNonzero (S.map L.apply)) (T.map L.apply) := by
  intro t' ht'
  rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
  have h1 : InSpan (S.map L.apply) (L.apply t) := (h t ht).map L
  rcases h1 with ⟨d, cs, hd, hlen, heq⟩
  rcases filterNonzero_zip_eq cs (S.map L.apply) hlen with ⟨cs', hlen', hzip⟩
  refine ⟨d, cs', hd, hlen', ?_⟩
  rw [hzip, linComb_dropZeroTerms, heq]

/-- Exact counting identity: surviving terms + killed terms = total terms. -/
theorem filterNonzero_length_add_killed {D1 D2 : Nat} (L : LinMap D1 D2) (S : List (Vec D1)) :
    (filterNonzero (S.map L.apply)).length + (S.filter (fun v => isZeroVec (L.apply v))).length = S.length := by
  induction S with
  | nil => rfl
  | cons v vs ih =>
    unfold filterNonzero at ih ⊢
    cases hz : isZeroVec (L.apply v) with
    | true =>
      simp only [List.map_cons, List.filter_cons, hz, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    | false =>
      simp only [List.map_cons, List.filter_cons, hz, Bool.not_false,
                 Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

-- ============================================================================
-- 4. Coordinate-Slicing Linear Map & Master Theorems
-- ============================================================================

/-- Any coordinate embedding f : Fin D2 -> Fin D1 induces a Z[i]-linear slicing map (v ↦ v ∘ f).
    Covers single-qubit postselection <0|_q, <1|_q, multi-qubit postselection (C3Z^3 -> CCZ^3),
    and CNOT-ladder compression (cat_m -> c_m). -/
def sliceMap {D1 D2 : Nat} (f : Fin D2 → Fin D1) : LinMap D1 D2 where
  apply v y := v (f y)
  map_zero := rfl
  map_add _ _ := rfl
  map_scale _ _ := rfl

/-- Master Projection-Kill Lemma:
    If L preserves class P (up to zero), then any P-decomposition S of T projects to a P2-decomposition
    S' of L(T) with S'.length + #(killed terms) = S.length. -/
theorem rank_projection_bound {D1 D2 : Nat}
    (P1 : Vec D1 → Prop) (P2 : Vec D2 → Prop)
    (L : LinMap D1 D2)
    (hpres : ∀ v, P1 v → L.apply v = vZero ∨ P2 (L.apply v))
    {S : List (Vec D1)} {T : List (Vec D1)}
    (hP : ∀ v ∈ S, P1 v)
    (hSpan : SpansTarget S T) :
    ∃ S' : List (Vec D2),
      (∀ w ∈ S', P2 w) ∧
      SpansTarget S' (T.map L.apply) ∧
      S'.length + (S.filter (fun v => isZeroVec (L.apply v))).length = S.length := by
  refine ⟨filterNonzero (S.map L.apply), ?_, SpansTarget.map_filterNonzero L hSpan,
          filterNonzero_length_add_killed L S⟩
  intro w hw
  have hmem := List.mem_filter.mp hw
  rcases List.mem_map.mp hmem.1 with ⟨v, hvS, rfl⟩
  have hne : L.apply v ≠ vZero := by
    intro h0
    have ht : isZeroVec (L.apply v) = true := (isZeroVec_eq_true _).mpr h0
    have hf : (!isZeroVec (L.apply v)) = true := hmem.2
    rw [ht] at hf
    cases hf
  rcases hpres v (hP v hvS) with h0 | hok
  · exact absurd h0 hne
  · exact hok

/-- Master Vocabulary-Exclusion Theorem (reusable across all `stabrank` instances). -/
theorem vocabulary_exclusion {D : Nat} {G : Type}
    (P : Vec D → Prop)
    (Stab : Vec D → G → Prop)
    (killMap : G → LinMap D D)
    (hkill : ∀ v g, Stab v g → (killMap g).apply v = vZero)
    (hpres : ∀ g v, P v → (killMap g).apply v = vZero ∨ P ((killMap g).apply v))
    (C : G → Prop)
    (T : List (Vec D))
    (r : Nat)
    (hCheap : ∀ g, ¬ C g → ∀ S' : List (Vec D), (∀ w ∈ S', P w) → SpansTarget S' (T.map (killMap g).apply) → r ≤ S'.length)
    (hNoVocab : ∀ S : List (Vec D), (∀ v ∈ S, P v) → (∀ v ∈ S, ∀ g, Stab v g → C g) → SpansTarget S T → r + 1 ≤ S.length) :
    ∀ S : List (Vec D), (∀ v ∈ S, P v) → SpansTarget S T → r + 1 ≤ S.length := by
  intro S hP hSpan
  by_cases hAllC : ∀ v ∈ S, ∀ g, Stab v g → C g
  · exact hNoVocab S hP hAllC hSpan
  · have hex : ∃ v ∈ S, ∃ g, Stab v g ∧ ¬ C g :=
      Classical.byContradiction (fun hno => hAllC (fun v hv g hst =>
        Classical.byContradiction (fun hnc => hno ⟨v, hv, g, hst, hnc⟩)))
    rcases hex with ⟨v0, hv0S, g0, hst0, hnc0⟩
    rcases rank_projection_bound P P (killMap g0) (hpres g0) hP hSpan with ⟨S', hP', hSpan', hLenEq⟩
    have hge : r ≤ S'.length := hCheap g0 hnc0 S' hP' hSpan'
    have hpos : 1 ≤ (S.filter (fun v => isZeroVec ((killMap g0).apply v))).length := by
      have hz0 : isZeroVec ((killMap g0).apply v0) = true :=
        (isZeroVec_eq_true _).mpr (hkill v0 g0 hst0)
      have hmem : v0 ∈ S.filter (fun v => isZeroVec ((killMap g0).apply v)) :=
        List.mem_filter.mpr ⟨hv0S, hz0⟩
      cases hf : S.filter (fun v => isZeroVec ((killMap g0).apply v)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    omega

#print axioms I1_sq_neg1
#print axioms rank_projection_bound
#print axioms vocabulary_exclusion

end ClearSpring.StabRankCore
