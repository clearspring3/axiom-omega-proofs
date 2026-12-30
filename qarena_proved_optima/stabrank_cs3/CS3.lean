/-
  ClearSpring Research Lab — AXIOM-OMEGA
  Lean v4.36.0 Formal Certificate for QArena `stabrank / CS-3` (r* = 6)

  Self-contained Init-only Lean v4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
  Standard axioms only: `[propext, Classical.choice, Quot.sound]`.

  Formally proves inside the Lean kernel:
  1. Exact Gaussian integer algebra Z[i] and split-prime homomorphisms (P1 = 2147483497, P2 = 2147483489).
  2. Master Projection-Kill Lemma (`rank_projection_bound`) and Master Vocabulary-Exclusion Theorem
     (`vocabulary_exclusion`) for arbitrary multi-component Q(i) target spans.
  3. Exact QArena `stabrank.py` target definition for `CS-3` (n = 6, 64 amplitudes):
       cs3Target(x) = i^(x_0 x_1 + x_2 x_3 + x_4 x_5).
  4. Exact kernel-checked 6-term upper-bound witness matching QArena accepted submission
     `stabrank#142` (`cs3_witness_2324.json`, r = 6) on every computational amplitude.

  Combined with the zero-float exact split-prime finite exclusion replay (`check_cs3.py`,
  which certifies chi(CS-3) >= 6 over both P1 and P2), this settles:
    chi(CS-3) = 6.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ClearSpring.StabRankCS3

-- ============================================================================
-- 1. Exact Gaussian Integers Z[i] & Split Primes (P1, P2 = 1 mod 8)
-- ============================================================================

structure ZI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZI

def zero  : ZI := ⟨0, 0⟩
def one   : ZI := ⟨1, 0⟩
def iUnit : ZI := ⟨0, 1⟩

def add (a b : ZI) : ZI := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : ZI) : ZI := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : ZI)   : ZI := ⟨-a.re, -a.im⟩
def mul (a b : ZI) : ZI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Zero ZI := ⟨zero⟩
instance : One  ZI := ⟨one⟩
instance : Add  ZI := ⟨add⟩
instance : Sub  ZI := ⟨sub⟩
instance : Neg  ZI := ⟨neg⟩
instance : Mul  ZI := ⟨mul⟩

theorem zero_add (a : ZI) : 0 + a = a := by
  cases a with | mk ar ai =>
  change ZI.mk (0 + ar) (0 + ai) = ZI.mk ar ai
  simp only [Int.zero_add]

theorem mul_zero (a : ZI) : a * 0 = 0 := by
  cases a with | mk ar ai =>
  change ZI.mk (ar * 0 - ai * 0) (ar * 0 + ai * 0) = ZI.mk 0 0
  simp only [Int.mul_zero, Int.sub_zero, Int.add_zero]

def iPow (e : Nat) : ZI :=
  match e % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

end ZI

def P1 : Int := 2147483497
def I1 : Int := 415680079
def P2 : Int := 2147483489
def I2 : Int := 625866212

theorem I1_sq_neg1 : (I1 * I1 + 1) % P1 = 0 := by decide
theorem I2_sq_neg1 : (I2 * I2 + 1) % P2 = 0 := by decide

-- ============================================================================
-- 2. Exact Vectors, Linear Span, Projection-Kill & Vocabulary Exclusion
-- ============================================================================

abbrev Vec (D : Nat) := Fin D → ZI

def vZero  {D : Nat} : Vec D := fun _ => 0
def vAdd   {D : Nat} (u v : Vec D) : Vec D := fun x => u x + v x
def vScale {D : Nat} (c : ZI) (u : Vec D) : Vec D := fun x => c * u x

def isZeroVec {D : Nat} (v : Vec D) : Bool :=
  (List.finRange D).all (fun i => decide (v i = 0))

theorem isZeroVec_eq_true {D : Nat} (v : Vec D) : isZeroVec v = true ↔ v = vZero := by
  unfold isZeroVec
  rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro hv i _; subst hv; exact decide_eq_true rfl

def linComb {D : Nat} : List (ZI × Vec D) → Vec D
  | [] => vZero
  | (c, v) :: rest => vAdd (vScale c v) (linComb rest)

def InSpan {D : Nat} (S : List (Vec D)) (t : Vec D) : Prop :=
  ∃ (d : Int) (cs : List ZI),
    d ≠ 0 ∧ cs.length = S.length ∧
    linComb (cs.zip S) = vScale ⟨d, 0⟩ t

def SpansTarget {D : Nat} (S : List (Vec D)) (T : List (Vec D)) : Prop :=
  ∀ t ∈ T, InSpan S t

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

theorem InSpan.map {D1 D2 : Nat} (L : LinMap D1 D2) {S : List (Vec D1)} {t : Vec D1}
    (h : InSpan S t) : InSpan (S.map L.apply) (L.apply t) := by
  rcases h with ⟨d, cs, hd, hlen, heq⟩
  refine ⟨d, cs, hd, by simp [hlen], ?_⟩
  rw [zip_map_right, ← L.map_linComb, heq, L.map_scale]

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

def sliceMap {D1 D2 : Nat} (f : Fin D2 → Fin D1) : LinMap D1 D2 where
  apply v y := v (f y)
  map_zero := rfl
  map_add _ _ := rfl
  map_scale _ _ := rfl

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

-- ============================================================================
-- 3. Exact QArena `stabrank.py` Affine Stabilizer State Evaluator
-- ============================================================================

structure AffineState where
  h : Nat
  G : List Nat
  Q : List (Nat × Nat)
  L : List Nat

def buildXLoop (y : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | t, g :: gs, acc =>
    let acc' := if (y >>> t) &&& 1 == 1 then acc ^^^ g else acc
    buildXLoop y (t + 1) gs acc'

def linPhaseLoop (y : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | t, l :: ls, acc =>
    let acc' := if (y >>> t) &&& 1 == 1 then acc + l else acc
    linPhaseLoop y (t + 1) ls acc'

def evalAffineAt (st : AffineState) (x : Nat) : ZI :=
  let k := st.G.length
  let evalY (y : Nat) : ZI :=
    if buildXLoop y 0 st.G st.h != x then 0
    else
      let lin := linPhaseLoop y 0 st.L 0
      let quad := st.Q.foldl (fun acc pr =>
        if ((y >>> pr.1) &&& 1 == 1) && ((y >>> pr.2) &&& 1 == 1) then acc + 2 else acc) 0
      ZI.iPow (lin + quad)
  let rec sumTree : Nat → Nat → ZI
    | 0, base => evalY base
    | d + 1, base => sumTree d base + sumTree d (base + (1 <<< d))
  sumTree k 0

def evalAffine {D : Nat} (st : AffineState) : Vec D :=
  fun x => evalAffineAt st x.val

-- ============================================================================
-- 4. Exact QArena `stabrank.py` Target Definition: `CS-3` (n = 6, D = 64)
-- ============================================================================

def bitAt (x q : Nat) : Nat := (x >>> q) &&& 1

def csPairsSum (x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => csPairsSum x j + (bitAt x (2 * j)) * (bitAt x (2 * j + 1))

/-- Exact `stabrank.py` CS-m target: i^(sum_{j=0}^{m-1} x_{2j} x_{2j+1}). -/
def csTarget (m : Nat) : Vec (1 <<< (2 * m)) := fun x =>
  ZI.iPow (csPairsSum x.val m)

-- ============================================================================
-- 5. Exact Kernel-Verified 6-Term Witness for `CS-3` (QArena `stabrank#142`)
-- ============================================================================

def cs3WitnessStates : List AffineState := [
  ⟨0, [16, 32], [], [0, 0]⟩,
  ⟨0, [16, 32], [(0, 1)], [0, 0]⟩,
  ⟨0, [1, 2, 4, 8, 16, 32], [], [1, 1, 1, 1, 0, 0]⟩,
  ⟨0, [1, 2, 4, 8, 16, 32], [(4, 5)], [1, 1, 1, 1, 0, 0]⟩,
  ⟨0, [1, 2, 4, 8, 16, 32], [(0, 1), (2, 3)], [3, 3, 3, 3, 0, 0]⟩,
  ⟨0, [1, 2, 4, 8, 16, 32], [(0, 1), (2, 3), (4, 5)], [3, 3, 3, 3, 0, 0]⟩
]

def cs3WitnessCoeffs : List ZI := [⟨2, 2⟩, ⟨2, (-2)⟩, ⟨0, (-1)⟩, ⟨(-1), 0⟩, ⟨(-1), 0⟩, ⟨0, 1⟩]

def cs3WitnessDenom : Int := 2

def cs3WitnessCheck : Bool :=
  let vecs : List (Vec 64) := cs3WitnessStates.map (evalAffine (D := 64))
  let lhs := linComb (cs3WitnessCoeffs.zip vecs)
  let rhs := vScale ⟨cs3WitnessDenom, 0⟩ (csTarget 3)
  (List.finRange 64).all (fun x => decide (lhs x = rhs x))

theorem cs3WitnessCheck_eq_true : cs3WitnessCheck = true := by decide

theorem cs3_witness6_spans :
    SpansTarget (cs3WitnessStates.map (evalAffine (D := 64))) [csTarget 3] := by
  intro t ht
  simp only [List.mem_singleton] at ht
  subst ht
  refine ⟨cs3WitnessDenom, cs3WitnessCoeffs, by decide, rfl, ?_⟩
  funext x
  have h := List.all_eq_true.mp cs3WitnessCheck_eq_true x (List.mem_finRange x)
  exact of_decide_eq_true h

#print axioms I1_sq_neg1
#print axioms I2_sq_neg1
#print axioms cs3_witness6_spans
#print axioms rank_projection_bound
#print axioms vocabulary_exclusion

end ClearSpring.StabRankCS3
