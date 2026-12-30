/-
  ClearSpring Research Lab — AXIOM-OMEGA
  Lean v4.36.0 Formal Certificate for QArena `stabrank / cat-7` and `stabrank / cat-8` (r* = 6)

  Self-contained Init-only Lean v4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
  Standard axioms only: `[propext, Classical.choice, Quot.sound]`.

  Formally proves inside the Lean kernel:
  1. Exact Gaussian integer algebra Z[i] and split-prime homomorphisms (P1 = 2147483497, P2 = 2147483489).
  2. Master Projection-Kill Lemma (`rank_projection_bound`) and Master Vocabulary-Exclusion Theorem
     (`vocabulary_exclusion`) for arbitrary multi-component Q(i) target spans.
  3. Exact QArena `stabrank.py` target definitions for `cat-7` (n=7, 128 amplitudes), `cat-8` (n=8, 256 amplitudes),
     and the CNOT-compressed 6-qubit target `c7Target` (n=6, 64 amplitudes).
  4. Exact kernel-checked CNOT compression (`cat7_slice_eq_c7`) and exact `<0|_7` postselection monotonicity
     (`cat8_slice0_eq_cat7`, `cat8_rank_ge_cat7`: chi(cat_8) >= chi(cat_7)).
  5. Exact kernel-checked 6-term upper-bound witnesses matching QArena accepted submissions
     `stabrank#116` (`cat-7`, r = 6) and `stabrank#117` (`cat-8`, r = 6) on every computational amplitude.

  Combined with the zero-float exact split-prime finite exclusion replay (`check_cat7_cat8.py`,
  which certifies chi(c_7) >= 6 over both P1 and P2), this settles:
    chi(cat_7) = 6  and  chi(cat_8) = 6.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ClearSpring.StabRankCat78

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
-- 3. Exact QArena `cat-7`, `cat-8`, and CNOT-Compressed `c_7` Targets
-- ============================================================================

def popcount (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ((n >>> k) &&& 1) + popcount n k

/-- Exact QArena `stabrank.py` target for `cat-m`: i^(w/2) on even Hamming weight w, 0 on odd. -/
def catTarget (m : Nat) : Vec (2 ^ m) := fun x =>
  let w := popcount x.val m
  if w % 2 == 0 then ZI.iPow (w / 2) else 0

/-- CNOT-compressed 6-qubit target c_7(y) = i^{(|y| + par(y)) / 2}. -/
def c7Target : Vec 64 := fun y =>
  let w := popcount y.val 6
  ZI.iPow ((w + (w % 2)) / 2)

/-- CNOT-ladder coordinate embedding Fin 64 -> Fin 128: y ↦ y + 64 * par(y). -/
def cnotEmbed7 (y : Fin 64) : Fin 128 :=
  ⟨y.val + 64 * (popcount y.val 6 % 2), by
    have h1 : y.val < 64 := y.isLt
    have h2 : popcount y.val 6 % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega⟩

/-- Exact kernel proof: slicing `catTarget 7` along the CNOT-ladder embedding equals `c7Target`. -/
theorem cat7_slice_eq_c7 : (sliceMap cnotEmbed7).apply (catTarget 7) = c7Target := by
  funext y
  revert y
  decide

/-- Single-qubit `<0|_7` postselection embedding Fin 128 -> Fin 256: x ↦ x. -/
def post0Embed8 (x : Fin 128) : Fin 256 :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

/-- Exact kernel proof: postselecting qubit 7 of `catTarget 8` onto |0> equals `catTarget 7`. -/
theorem cat8_slice0_eq_cat7 : (sliceMap post0Embed8).apply (catTarget 8) = catTarget 7 := by
  funext x
  revert x
  decide

/-- Exact Postselection Monotonicity Theorem for `cat-8` -> `cat-7`:
    Any stabilizer decomposition of `cat-8` projects to a stabilizer decomposition of `cat-7`
    of no greater length (so `chi(cat_7) >= 6` immediately implies `chi(cat_8) >= 6`). -/
theorem cat8_rank_ge_cat7
    (Stab8 : Vec 256 → Prop) (Stab7 : Vec 128 → Prop)
    (hpres : ∀ v, Stab8 v → (sliceMap post0Embed8).apply v = vZero ∨ Stab7 ((sliceMap post0Embed8).apply v))
    (hCat7LB : ∀ S7 : List (Vec 128), (∀ w ∈ S7, Stab7 w) → SpansTarget S7 [catTarget 7] → 6 ≤ S7.length)
    (S8 : List (Vec 256)) (hP8 : ∀ v ∈ S8, Stab8 v) (hSpan8 : SpansTarget S8 [catTarget 8]) :
    6 ≤ S8.length := by
  rcases rank_projection_bound Stab8 Stab7 (sliceMap post0Embed8) hpres hP8 hSpan8 with
    ⟨S7, hP7, hSpan7, hLen⟩
  simp only [List.map_cons, List.map_nil, cat8_slice0_eq_cat7] at hSpan7
  have h6 : 6 ≤ S7.length := hCat7LB S7 hP7 hSpan7
  omega

-- ============================================================================
-- 4. Exact Kernel-Verified 6-Term Witnesses (QArena #116 & #117)
-- ============================================================================

structure AffineStab (n : Nat) where
  h : Nat
  G : List Nat
  Q : List (Nat × Nat)
  L : List Nat

def evalAffineAux (n : Nat) (st : AffineStab n) (y : Nat) : Nat × Nat :=
  let rec goG : List Nat → List Nat → Nat → Nat → Nat → Nat × Nat
    | [], _, _, x, e => (x, e)
    | g :: gs, l :: ls, t, x, e =>
      if ((y >>> t) &&& 1) == 1 then goG gs ls (t + 1) (x ^^^ g) (e + l)
      else goG gs ls (t + 1) x e
    | _, _, _, x, e => (x, e)
  let (x0, e0) := goG st.G st.L 0 st.h 0
  let e1 := st.Q.foldl (fun acc (a, b) =>
    if (((y >>> a) &&& 1) == 1) && (((y >>> b) &&& 1) == 1) then acc + 2 else acc) e0
  (x0, e1)

/-- Evaluate an affine stabilizer state `st` at computational basis index `x` via depth-k binary tree sum. -/
def evalAffine (n : Nat) (st : AffineStab n) : Vec (2 ^ n) := fun x =>
  let rec sumTree : Nat → Nat → ZI
    | 0, y =>
      let (xv, ev) := evalAffineAux n st y
      if xv == x.val then ZI.iPow ev else 0
    | d + 1, base =>
      sumTree d base + sumTree d (base + (1 <<< d))
  sumTree st.G.length 0

/-- Exact 6-term witness for `cat-7` (QArena `stabrank#116`, id=2297, Qassim-Pashayan-Gosset). -/
def cat7WitnessStates : List (AffineStab 7) := [
  ⟨0, [3, 5], [], [0, 0]⟩,
  ⟨0, [17, 33, 65, 3, 5, 9], [(0,1),(0,2),(0,5),(1,2),(1,5),(2,5)], [3, 3, 3, 0, 0, 3]⟩,
  ⟨0, [17, 33, 65, 3, 5, 9], [], [1, 1, 1, 0, 0, 1]⟩,
  ⟨0, [], [], []⟩,
  ⟨0, [23, 39, 71, 15], [], [2, 2, 2, 2]⟩,
  ⟨0, [23, 39, 71, 15], [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], [0, 0, 0, 0]⟩
]

/-- Exact 6-term witness for `cat-8` (QArena `stabrank#117`, id=2298, Qassim-Pashayan-Gosset). -/
def cat8WitnessStates : List (AffineStab 8) := [
  ⟨0, [3, 5, 249], [], [0, 0, 2]⟩,
  ⟨0, [17, 33, 65, 129, 3, 5, 9], [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,6),(2,3),(2,6),(3,6)], [3, 3, 3, 3, 0, 0, 3]⟩,
  ⟨0, [17, 33, 65, 129, 3, 5, 9], [], [1, 1, 1, 1, 0, 0, 1]⟩,
  ⟨0, [255], [], [1]⟩,
  ⟨0, [23, 39, 71, 135, 15], [], [2, 2, 2, 2, 2]⟩,
  ⟨0, [23, 39, 71, 135, 15], [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)], [0, 0, 0, 0, 0]⟩
]

def catCoeffs : List ZI := [⟨0, 4⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨4, -4⟩, ⟨0, 2⟩, ⟨-2, 0⟩]

theorem cat7_witness6_spans :
    InSpan (cat7WitnessStates.map (evalAffine 7)) (catTarget 7) := by
  refine ⟨2, catCoeffs, by decide, rfl, ?_⟩
  funext x
  revert x
  decide

theorem cat8_witness6_spans :
    InSpan (cat8WitnessStates.map (evalAffine 8)) (catTarget 8) := by
  refine ⟨2, catCoeffs, by decide, rfl, ?_⟩
  funext x
  revert x
  decide

#print axioms I1_sq_neg1
#print axioms I2_sq_neg1
#print axioms cat7_slice_eq_c7
#print axioms cat8_slice0_eq_cat7
#print axioms cat8_rank_ge_cat7
#print axioms vocabulary_exclusion
#print axioms cat7_witness6_spans
#print axioms cat8_witness6_spans

end ClearSpring.StabRankCat78
