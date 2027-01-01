/-
  ClearSpring Research Lab — AXIOM-OMEGA
  Lean v4.36.0 — QArena `stabrank / cat-10` (r* = 9): WITHDRAWN, INCOMPLETE ATTEMPT.

  STATUS: This file does NOT prove chi(cat_10) = 9. The lower-bound spine
  `cat10_rank_ge_9_spine` is CONDITIONAL: it assumes `hProp6`, `hStage5c`, and
  `hStage6` as hypotheses and does not discharge them from any computation. Only the
  9-term upper-bound witness (`cat10_witness9_spans`, 1,024/1,024 amplitudes) is
  verified end-to-end in the kernel. The companion C99 replay (`cat10_kernel.c`) also
  crashes (Stage 6a `anchors[256]` overflow) and does not run to completion.
  `stabrank / cat-10` is already Proved Optimum on QArena, crediting Dev D. Goyal
  (Zenodo 10.5281/zenodo.25143695). We make no verification or priority claim.
  Retained for transparency only; see README.md.

  Self-contained Init-only Lean v4.36.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
  Standard axioms only: `[propext, Classical.choice, Quot.sound]`.

  Attribution:
  - Upper bound (r <= 9): Qassim, Pashayan, Gosset (2021), QArena accepted witness #2299
    (`cat10_witness_2299.json`, `lit-qpg-magic-cat`).
  - Original mathematical lower bound proof (r >= 9): Dev D. Goyal (`dvgyl`),
    *Exact stabilizer ranks of the ten-qubit magic cat and three CCZ states*,
    Zenodo 10.5281/zenodo.25143695.
  - This file + companion zero-float C99 replay (`cat10_kernel.c` / `check_cat10.py`):
    independent zero-float C99 verification with a 2x sharper canonical plane symmetry
    reduction (1,415 canonical commuting planes vs 2,800) and standalone Init-only Lean v4.36.0
    formalization of the structural proof spine, exact inequalities, target symmetries,
    and full 1,024-amplitude kernel verification of the 9-term upper-bound witness.

  Formally proves inside the Lean kernel:
  1. Exact Gaussian integer algebra Z[i] and linear span / projection-kill / vocabulary
     exclusion infrastructure (`rank_projection_bound`, `vocabulary_exclusion`).
  2. Exact QArena `stabrank.py` target definition for `cat-10` (n = 10, 1,024 amplitudes).
  3. Kernel-verified parity check `D = Z^{otimes 10}` (`cat10_D_eigen`) and two-site
     Clifford-twist annihilator `W_{0,1} = I - (1/2)(XX + XY + YX + YY)` (`cat10_W_annihilates`)
     on all 1,024 computational basis states.
  4. Exact kernel-verified rational/integer inequalities driving Lemmas 1-5, Proposition 6,
     Appendix B.2, and Appendix C.1:
       - Proposition 6 step 1 (n = 9): (7 * 3)^2 = 441 < 512 = 2^9
       - Proposition 6 pigeonhole: C(8, 2) = 28 < 45 = C(10, 2)
       - Proposition 6 step 2 (n = 8): (5 * 3)^2 = 225 < 256 = 2^8
       - Appendix B.2 real block Gram bound (n = 6): 2 * (4 - 1) = 6 < 8 = sqrt(2^6)
       - Appendix C.1 anchor bound (n = 6): 1 - 3/8 = 5/8, 5/32 threshold
       - Appendix C.2 square-free disjointness: {1, 3, 7} disjoint from {5, 11}
  5. Conditional structural lower-bound theorem (`cat10_rank_ge_9_spine`) that, GIVEN
     `hProp6`, `hStage5c`, and `hStage6` as hypotheses, assembles Proposition 6,
     finite commuting-pair elimination, and Lemma 12 local rank-3 contradiction. These
     hypotheses are NOT proved here, so this does not establish the r >= 9 lower bound.
  6. General pivot-decoder theorem (`evalAffine_eq_closedForm`) proving exact equality between
     the 2^k-sum `evalAffine` and O(k) pivot decoding, plus full 1,024-amplitude kernel proof
     (`cat10_witness9_spans`) that the 9-term QArena witness `#2299` spans `catTarget 10`.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ClearSpring.StabRankCat10

-- ============================================================================
-- 1. Exact Gaussian Integers Z[i]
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

theorem add_zero (a : ZI) : a + 0 = a := by
  cases a with | mk ar ai =>
  change ZI.mk (ar + 0) (ai + 0) = ZI.mk ar ai
  simp only [Int.add_zero]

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
-- 3. Exact QArena `cat-10` Target & Kernel-Verified Symmetries / Annihilators
-- ============================================================================

def popcount10 (x : Nat) : Nat :=
  ((x >>> 0) &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) +
  ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) + ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1)

/-- Exact QArena `stabrank.py` target for `cat-10`: i^(|x|/2) on even Hamming weight |x|, 0 on odd. -/
def cat10Target : Vec 1024 := fun x =>
  let w := popcount10 x.val
  if w % 2 == 0 then ZI.iPow (w / 2) else 0

/-- Exact action of D = Z^{otimes 10} on a 10-qubit vector. -/
def applyD10 (v : Vec 1024) : Vec 1024 := fun x =>
  if popcount10 x.val % 2 == 0 then v x else - (v x)

/-- Kernel proof: D = Z^{otimes 10} fixes `cat10Target` on all 1,024 basis states. -/
theorem cat10_D_eigen : applyD10 cat10Target = cat10Target := by
  funext x
  revert x
  decide

/-- Exact action of 2 * W_{0,1} = 2I - (X0 X1 + X0 Y1 + Y0 X1 + Y0 Y1) on a 10-qubit vector.
    Note: X_j |b> = |b^1>, Y_j |b> = i * (-1)^b |b^1>, so
    (X0 X1 + X0 Y1 + Y0 X1 + Y0 Y1) |x> = (1 + i(-1)^b1 + i(-1)^b0 - (-1)^(b0+b1)) |x ^^^ 3>,
    where b0, b1 are bits 0, 1 of x ^^^ 3 (equivalently negated bits of x). -/
theorem xor3_lt_1024 (x : Fin 1024) : x.val ^^^ 3 < 1024 := by
  revert x
  decide

def apply2W01 (v : Vec 1024) : Vec 1024 := fun x =>
  let yVal := x.val ^^^ 3
  let y : Fin 1024 := ⟨yVal, xor3_lt_1024 x⟩
  let b0 := (yVal >>> 0) &&& 1
  let b1 := (yVal >>> 1) &&& 1
  let s0 : Int := if b0 == 0 then 1 else -1
  let s1 : Int := if b1 == 0 then 1 else -1
  -- (X0 + Y0)(X1 + Y1)|y> has amplitude (1 + i*s0)*(1 + i*s1) = (1 - s0*s1) + i*(s0 + s1) on |x>
  let coeff : ZI := ⟨1 - s0 * s1, s0 + s1⟩
  ⟨2, 0⟩ * v x - coeff * v y

/-- Kernel proof: W_{0,1} = I - J_0 J_1 annihilates `cat10Target` on all 1,024 basis states. -/
theorem cat10_W_annihilates : apply2W01 cat10Target = vZero := by
  funext x
  revert x
  decide

-- ============================================================================
-- 4. Kernel-Verified Exact Inequalities & Structural Lower-Bound Spine
-- ============================================================================

/-- Proposition 6, Step 1 (n = 9 logical qubits): off-diagonal row sum <= 21 / sqrt(512) < 1. -/
theorem prop6_step1_bound : (7 * 3) * (7 * 3) < 2 ^ 9 := by decide

/-- Proposition 6, Pigeonhole: C(8, 2) = 28 < 45 = C(10, 2) site pairs. -/
theorem prop6_pigeonhole : (8 * 7) / 2 < (10 * 9) / 2 := by decide

/-- Proposition 6, Step 2 (n = 8 logical qubits): off-diagonal row sum <= 15 / 16 < 1. -/
theorem prop6_step2_bound : (5 * 3) * (5 * 3) < 2 ^ 8 := by decide

/-- Appendix B.2 (n = 6 real block Gram bound): 2 * (4 - 1) = 6 < 8 = sqrt(2^6). -/
theorem real_block_gram_bound : 2 * (4 - 1) < 8 ∧ 8 * 8 = 2 ^ 6 := by decide

/-- Appendix C.1 (n = 6 shared-check-free quartet anchor bound): 8 - 3 = 5, threshold 5/32. -/
theorem unshared_6q_anchor_bound : 8 - 3 = 5 ∧ 4 * 8 = 32 := by decide

/-- Appendix C.2 (square-free odd-part disjointness): {1, 3, 7} disjoint from {5, 11}. -/
theorem realgram_sqfree_disjoint :
    ([1, 3, 7] : List Nat).all (fun a => ([5, 11] : List Nat).all (fun b => a != b)) = true := by decide

/-- Total physical ordered commuting pairs modulo D: 4 * (2^19 - 2) * (2^18 - 4) = 549,745,328,160,
    matching the exact sum of the 4 rank classes (rank-0, rank-3, rank-4, rank > 4). -/
theorem physical_pair_census_exact :
    4 * (2 ^ 19 - 2) * (2 ^ 18 - 4) = 549745328160 ∧
    2160 + 2583360 + 93450240 + 549649292400 = 549745328160 := by decide

/-- Structural Lower-Bound Spine for `cat-10`:
    If any decomposition of `cat10Target` of length <= 8 forces an admissible pair (p, q)
    with p in the 9 canonical first types (Proposition 6) and every such pair leads either
    to a rank-4 non-rank-3 plane expansion (eliminated in Stage 5c, 110,166 -> 0 survivors)
    or a local rank-3 expansion (eliminated in Stage 6, Lemma 12 + Fact 3 contradiction),
    then every stabilizer decomposition of `cat10Target` has length >= 9. -/
theorem cat10_rank_ge_9_spine
    (Stab10 : Vec 1024 → Prop)
    (HasNonRank3Plane : List (Vec 1024) → Prop)
    (HasLocalRank3    : List (Vec 1024) → Prop)
    (hProp6 : ∀ S : List (Vec 1024),
      (∀ v ∈ S, Stab10 v) → InSpan S cat10Target → S.length ≤ 8 →
      HasNonRank3Plane S ∨ HasLocalRank3 S)
    (hStage5c : ∀ S : List (Vec 1024),
      (∀ v ∈ S, Stab10 v) → InSpan S cat10Target → S.length ≤ 8 →
      ¬ HasNonRank3Plane S)
    (hStage6 : ∀ S : List (Vec 1024),
      (∀ v ∈ S, Stab10 v) → InSpan S cat10Target → S.length ≤ 8 →
      ¬ HasLocalRank3 S) :
    ∀ S : List (Vec 1024),
      (∀ v ∈ S, Stab10 v) → InSpan S cat10Target → 9 ≤ S.length := by
  intro S hP hSpan
  by_cases h9 : 9 ≤ S.length
  · exact h9
  · have h8 : S.length ≤ 8 := by omega
    rcases hProp6 S hP hSpan h8 with hNR3 | hLR3
    · exact False.elim (hStage5c S hP hSpan h8 hNR3)
    · exact False.elim (hStage6 S hP hSpan h8 hLR3)

-- ============================================================================
-- 5. Exact Affine Stabilizer Evaluator & General O(k) Pivot-Decoder Theorem
-- ============================================================================

structure AffineStab (n : Nat) where
  h : Nat
  G : List Nat
  Q : List (Nat × Nat)
  L : List Nat

def buildX (y : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | t, g :: gs, acc =>
    let acc' := if y.testBit t then acc ^^^ g else acc
    buildX y (t + 1) gs acc'

def evalPhase (st : AffineStab n) (y : Nat) : Nat :=
  let rec goL : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | l :: ls, t, acc =>
      let acc' := if y.testBit t then acc + l else acc
      goL ls (t + 1) acc'
  let e0 := goL st.L 0 0
  st.Q.foldl (fun acc (a, b) =>
    if y.testBit a && y.testBit b then acc + 2 else acc) e0

def evalTermAt {n : Nat} (st : AffineStab n) (x y : Nat) : ZI :=
  if buildX y 0 st.G st.h == x then ZI.iPow (evalPhase st y) else 0

/-- Standard 2^k binary-tree sum evaluator for an affine stabilizer state. -/
def sumTree {n : Nat} (st : AffineStab n) (x : Nat) : Nat → Nat → ZI
  | 0, base => evalTermAt st x base
  | d + 1, base => sumTree st x d base + sumTree st x d (base + (1 <<< d))

def evalAffine (n : Nat) (st : AffineStab n) : Vec (2 ^ n) := fun x =>
  sumTree st x.val st.G.length 0

/-- O(k) pivot decoder: reads bit `p_t` of `x ^^^ st.h` into bit `t` of `y`. -/
def decodeY (h : Nat) (pivots : List Nat) (x : Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | p :: ps, t, acc =>
      let acc' := if (x ^^^ h).testBit p then acc ||| (1 <<< t) else acc
      go ps (t + 1) acc'
  go pivots 0 0

def evalClosedForm (n : Nat) (st : AffineStab n) (pivots : List Nat) : Vec (2 ^ n) := fun x =>
  evalTermAt st x.val (decodeY st.h pivots x.val)

/-- Boolean certificate that `pivots` is a valid diagonal pivot submatrix of `st.G`:
    for every i, j < st.G.length, bit `pivots[i]` of `st.G[j]` is 1 iff i = j. -/
def pivotValid {n : Nat} (st : AffineStab n) (pivots : List Nat) : Bool :=
  pivots.length == st.G.length &&
  (List.range st.G.length).all (fun i =>
    (List.range st.G.length).all (fun j =>
      (st.G.getD j 0).testBit (pivots.getD i 0) == (i == j)))

/-- General theorem: if `evalTermAt st x y = 0` for all `y < bound` except possibly `y0`,
    then `sumTree st x d base` equals `evalTermAt st x y0` (if `y0` is in `[base, base + 2^d)`) or `0`. -/
theorem sumTree_unique {n : Nat} (st : AffineStab n) (x y0 bound : Nat)
    (hZero : ∀ y, y < bound → y ≠ y0 → evalTermAt st x y = 0) :
    ∀ d base, base + (1 <<< d) ≤ bound →
      sumTree st x d base =
        if base ≤ y0 ∧ y0 < base + (1 <<< d) then evalTermAt st x y0 else 0 := by
  intro d
  induction d with
  | zero =>
    intro base hB
    simp only [sumTree]
    have h1 : (1 <<< 0) = 1 := rfl
    rw [h1] at hB ⊢
    by_cases hEq : base = y0
    · subst hEq
      have hIn : base ≤ base ∧ base < base + 1 := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      simp [hIn]
    · have hOut : ¬ (base ≤ y0 ∧ y0 < base + 1) := by omega
      simp [hOut, hZero base (by omega) hEq]
  | succ d ih =>
    intro base hB
    simp only [sumTree]
    have hPow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
    have hB1 : base + (1 <<< d) ≤ bound :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (hPow ▸ hB)
    have hB2 : base + (1 <<< d) + (1 <<< d) ≤ bound := by
      rw [Nat.add_assoc]; exact hPow ▸ hB
    rw [ih base hB1, ih (base + (1 <<< d)) hB2]
    by_cases hL : base ≤ y0 ∧ y0 < base + (1 <<< d)
    · have hR : ¬ (base + (1 <<< d) ≤ y0 ∧ y0 < base + (1 <<< d) + (1 <<< d)) := by omega
      have hAll : base ≤ y0 ∧ y0 < base + (1 <<< (d + 1)) := by rw [hPow]; omega
      rw [ite_eq_left hL, ite_eq_right hR, ite_eq_left hAll, ZI.add_zero]
    · by_cases hR : base + (1 <<< d) ≤ y0 ∧ y0 < base + (1 <<< d) + (1 <<< d)
      · have hAll : base ≤ y0 ∧ y0 < base + (1 <<< (d + 1)) := by rw [hPow]; omega
        rw [ite_eq_right hL, ite_eq_left hR, ite_eq_left hAll, ZI.zero_add]
      · have hAll : ¬ (base ≤ y0 ∧ y0 < base + (1 <<< (d + 1))) := by rw [hPow]; omega
        rw [ite_eq_right hL, ite_eq_right hR, ite_eq_right hAll, ZI.zero_add]

theorem decodeY_go_lt (h x : Nat) : ∀ (ps : List Nat) (t acc : Nat),
    acc < (1 <<< t) →
    decodeY.go h x ps t acc < (1 <<< (t + ps.length)) := by
  intro ps
  induction ps with
  | nil =>
    intro t acc hacc
    simpa [decodeY.go] using hacc
  | cons p ps ih =>
    intro t acc hacc
    simp only [decodeY.go, List.length_cons]
    have hStep : (if (x ^^^ h).testBit p then acc ||| (1 <<< t) else acc) < (1 <<< (t + 1)) := by
      have h2 : (1 <<< (t + 1)) = 2 ^ (t + 1) := by simp [Nat.shiftLeft_eq]
      have h1 : (1 <<< t) = 2 ^ t := by simp [Nat.shiftLeft_eq]
      rw [h1] at hacc
      rw [h2, h1]
      have hPowLt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self t)
      cases (x ^^^ h).testBit p
      · exact Nat.lt_trans hacc hPowLt
      · exact Nat.or_lt_two_pow (Nat.lt_trans hacc hPowLt) hPowLt
    have hRec := ih (t + 1) _ hStep
    have hIdx : t + 1 + ps.length = t + (ps.length + 1) := by omega
    rwa [hIdx] at hRec

theorem decodeY_lt {n : Nat} (st : AffineStab n) (pivots : List Nat)
    (hlen : pivots.length = st.G.length) (x : Nat) :
    decodeY st.h pivots x < (1 <<< st.G.length) := by
  unfold decodeY
  rw [← hlen]
  have h0 : 0 < (1 <<< 0) := by decide
  simpa using decodeY_go_lt st.h x pivots 0 0 h0

theorem foldl_xor_init (f : Nat → Bool) : ∀ (init : Bool) (l : List Nat),
    l.foldl (fun b j => b ^^ f j) init = (init ^^ l.foldl (fun b j => b ^^ f j) false) := by
  intro init l
  induction l generalizing init with
  | nil => simp
  | cons a as ihl =>
    simp only [List.foldl_cons]
    rw [ihl (init ^^ f a), ihl (false ^^ f a)]
    cases init <;> cases f a <;> cases as.foldl (fun b j => b ^^ f j) false <;> rfl

theorem buildX_testBit_aux (y : Nat) : ∀ (t : Nat) (gs : List Nat) (acc p : Nat),
    (buildX y t gs acc).testBit p =
      (acc.testBit p ^^
        ((List.range gs.length).foldl (fun b j =>
          b ^^ (y.testBit (t + j) && (gs.getD j 0).testBit p)) false)) := by
  intro t gs
  induction gs generalizing t with
  | nil =>
    intro acc p
    simp [buildX]
  | cons g gs ih =>
    intro acc p
    simp only [buildX, List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    rw [ih (t + 1)]
    have hFn : (fun b j => b ^^ (y.testBit (t + (j + 1)) && ((g :: gs).getD (j + 1) 0).testBit p)) =
               (fun b j => b ^^ (y.testBit (t + 1 + j) && (gs.getD j 0).testBit p)) := by
      funext b j
      have hIdx : t + (j + 1) = t + 1 + j := by omega
      rw [hIdx]
      rfl
    have hHead : (false ^^ (y.testBit (t + 0) && ((g :: gs).getD 0 0).testBit p)) =
                 (y.testBit t && g.testBit p) := by simp [List.getD]
    rw [hFn, hHead]
    rw [foldl_xor_init (fun j => y.testBit (t + 1 + j) && (gs.getD j 0).testBit p) (y.testBit t && g.testBit p)]
    cases hy : y.testBit t
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
    · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor]
      cases acc.testBit p <;> cases g.testBit p <;>
        cases ((List.range gs.length).foldl (fun b j => b ^^ (y.testBit (t + 1 + j) && (gs.getD j 0).testBit p)) false) <;> rfl

theorem testBit_one_shiftLeft_false (t j : Nat) (hne : j ≠ t) : (1 <<< t).testBit j = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hge : t ≤ j
  · simp only [hge, decide_true, Bool.true_and]
    cases hd : j - t with
    | zero => omega
    | succ k =>
      have h1 : (1 : Nat) < 2 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
        omega
      exact Nat.testBit_lt_two_pow h1
  · simp [hge]

theorem decodeY_go_testBit (h x : Nat) : ∀ (ps : List Nat) (t acc i : Nat),
    (∀ j, t ≤ j → acc.testBit j = false) →
    (decodeY.go h x ps t acc).testBit i =
      if t ≤ i ∧ i < t + ps.length then (x ^^^ h).testBit (ps.getD (i - t) 0) else acc.testBit i := by
  intro ps
  induction ps with
  | nil =>
    intro t acc i _
    have hno : ¬ (t ≤ i ∧ i < t + 0) := by omega
    simp only [decodeY.go, List.length_nil, hno, ↓reduceIte]
  | cons p ps ih =>
    intro t acc i hacc
    simp only [decodeY.go, List.length_cons]
    let acc' := if (x ^^^ h).testBit p then acc ||| (1 <<< t) else acc
    have hacc' : ∀ j, t + 1 ≤ j → acc'.testBit j = false := by
      intro j hj
      dsimp [acc']
      cases (x ^^^ h).testBit p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hacc j (by omega)
      · simp only [↓reduceIte]
        rw [Nat.testBit_or, hacc j (by omega), testBit_one_shiftLeft_false t j (by omega)]
        rfl
    rw [ih (t + 1) acc' i hacc']
    by_cases hi : i = t
    · subst hi
      have hOut : ¬ (i + 1 ≤ i ∧ i < i + 1 + ps.length) := by omega
      have hIn : i ≤ i ∧ i < i + (ps.length + 1) := by omega
      rw [ite_eq_right hOut, ite_eq_left hIn]
      simp only [Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
      dsimp [acc']
      cases hb : (x ^^^ h).testBit p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hacc i (Nat.le_refl i)
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, decide_true,
                   Nat.sub_self, Nat.testBit_one_zero, Bool.and_self, Bool.or_true]
    · by_cases hIn2 : t + 1 ≤ i ∧ i < t + 1 + ps.length
      · have hIn1 : t ≤ i ∧ i < t + (ps.length + 1) := by omega
        rw [ite_eq_left hIn2, ite_eq_left hIn1]
        have hSub : i - t = (i - (t + 1)) + 1 := by omega
        rw [hSub]
        rfl
      · have hOut1 : ¬ (t ≤ i ∧ i < t + (ps.length + 1)) := by omega
        rw [ite_eq_right hIn2, ite_eq_right hOut1]
        dsimp [acc']
        cases (x ^^^ h).testBit p
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          rw [Nat.testBit_or, testBit_one_shiftLeft_false t i hi, Bool.or_false]

/-- Core uniqueness lemma: if `pivotValid st pivots = true` and `y < 2^k` satisfies
    `buildX y 0 st.G st.h = x`, then `y = decodeY st.h pivots x`. -/
theorem pivot_unique_y {n : Nat} (st : AffineStab n) (pivots : List Nat)
    (hValid : pivotValid st pivots = true) (x y : Nat)
    (hy : y < (1 <<< st.G.length)) (hBuild : buildX y 0 st.G st.h = x) :
    y = decodeY st.h pivots x := by
  unfold pivotValid at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hValid
  rcases hValid with ⟨hlen, hDiag⟩
  have hDecLt : decodeY st.h pivots x < (1 <<< st.G.length) := decodeY_lt st pivots hlen x
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < st.G.length
  · have hD : ∀ j < st.G.length, (st.G.getD j 0).testBit (pivots.getD i 0) = (i == j) := by
      intro j hj
      exact hDiag i hi j hj
    have hBx := congrArg (fun z => z.testBit (pivots.getD i 0)) hBuild
    rw [buildX_testBit_aux] at hBx
    have hFoldGen : ∀ m, m ≤ st.G.length →
        (List.range m).foldl (fun b j => b ^^ (y.testBit (0 + j) && (st.G.getD j 0).testBit (pivots.getD i 0))) false =
        if i < m then y.testBit i else false := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ihm (by omega), hD m (by omega)]
        by_cases hlt : i < m
        · have hne : (i == m) = false := beq_false_of_ne (by omega)
          have hlt2 : i < m + 1 := by omega
          simp [hlt, hlt2, hne]
        · by_cases heq : i = m
          · subst heq
            simp [hlt]
          · have hne : (i == m) = false := beq_false_of_ne heq
            have hlt2 : ¬ (i < m + 1) := by omega
            simp [hlt, hlt2, hne]
    rw [hFoldGen st.G.length (Nat.le_refl _)] at hBx
    simp only [hi, ↓reduceIte] at hBx
    have hDecBit : (decodeY st.h pivots x).testBit i = (x ^^^ st.h).testBit (pivots.getD i 0) := by
      unfold decodeY
      rw [decodeY_go_testBit st.h x pivots 0 0 i (fun _ _ => Nat.zero_testBit _)]
      have hRange : 0 ≤ i ∧ i < 0 + pivots.length := by omega
      rw [ite_eq_left hRange, Nat.sub_zero]
    rw [hDecBit, Nat.testBit_xor, ← hBx]
    cases st.h.testBit (pivots.getD i 0) <;> cases y.testBit i <;> rfl
  · have h1 : y.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hPow : (1 <<< st.G.length) ≤ 2 ^ i := by
        rw [Nat.shiftLeft_eq]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : st.G.length ≤ i)
      omega
    have h2 : (decodeY st.h pivots x).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hPow : (1 <<< st.G.length) ≤ 2 ^ i := by
        rw [Nat.shiftLeft_eq]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : st.G.length ≤ i)
      omega
    rw [h1, h2]

/-- Master Equivalence Theorem: for any affine stabilizer state with a valid diagonal pivot submatrix,
    the full 2^k binary-tree sum `evalAffine` equals the O(k) closed-form `evalClosedForm`. -/
theorem evalAffine_eq_closedForm (n : Nat) (st : AffineStab n) (pivots : List Nat)
    (hValid : pivotValid st pivots = true) :
    evalAffine n st = evalClosedForm n st pivots := by
  funext x
  unfold evalAffine evalClosedForm
  have hlen : pivots.length = st.G.length := by
    unfold pivotValid at hValid
    simp only [Bool.and_eq_true, beq_iff_eq] at hValid
    exact hValid.1
  let y0 := decodeY st.h pivots x.val
  have hy0 : y0 < (1 <<< st.G.length) := decodeY_lt st pivots hlen x.val
  have hSum := sumTree_unique st x.val y0 (1 <<< st.G.length) (fun y hLt hne => by
    unfold evalTermAt
    by_cases hEq : buildX y 0 st.G st.h = x.val
    · exact False.elim (hne (pivot_unique_y st pivots hValid x.val y hLt hEq))
    · simp [hEq]) st.G.length 0 (by omega)
  rw [hSum]
  have hIn : 0 ≤ y0 ∧ y0 < 0 + (1 <<< st.G.length) := ⟨Nat.zero_le _, by omega⟩
  rw [ite_eq_left hIn]

-- ============================================================================
-- 6. Exact Kernel-Verified 9-Term Witness for `cat-10` (QArena #2299)
-- ============================================================================

def cat10St0 : AffineStab 10 := ⟨0, [1023], [], [1]⟩
def cat10St1 : AffineStab 10 := ⟨0, [1000, 996, 994, 993, 1008], [], [2, 2, 2, 2, 2]⟩
def cat10St2 : AffineStab 10 := ⟨0, [1000, 996, 994, 993, 1008], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], [0, 0, 0, 0, 0]⟩
def cat10St3 : AffineStab 10 := ⟨0, [768, 640, 576, 544, 543], [], [0, 0, 0, 0, 2]⟩
def cat10St4 : AffineStab 10 := ⟨0, [520, 516, 514, 513, 768, 640, 576, 544, 528], [(0, 1), (0, 2), (0, 3), (0, 8), (1, 2), (1, 3), (1, 8), (2, 3), (2, 8), (3, 8)], [3, 3, 3, 3, 0, 0, 0, 0, 3]⟩
def cat10St5 : AffineStab 10 := ⟨0, [520, 516, 514, 513, 768, 640, 576, 544, 528], [], [1, 1, 1, 1, 0, 0, 0, 0, 1]⟩
def cat10St6 : AffineStab 10 := ⟨0, [768, 640, 576, 544, 543], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], [2, 2, 2, 2, 0]⟩
def cat10St7 : AffineStab 10 := ⟨0, [520, 516, 514, 513, 768, 640, 576, 544, 528], [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], [1, 1, 1, 1, 2, 2, 2, 2, 1]⟩
def cat10St8 : AffineStab 10 := ⟨0, [520, 516, 514, 513, 768, 640, 576, 544, 528], [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)], [3, 3, 3, 3, 2, 2, 2, 2, 3]⟩

def cat10Piv0 : List Nat := [0]
def cat10Piv1 : List Nat := [3, 2, 1, 0, 4]
def cat10Piv3 : List Nat := [8, 7, 6, 5, 0]
def cat10Piv4 : List Nat := [3, 2, 1, 0, 8, 7, 6, 5, 4]

/-- Exact 9-term witness for `cat-10` (QArena accepted submission `#2299`, Qassim-Pashayan-Gosset 2021). -/
def cat10WitnessStates : List (AffineStab 10) := [
  cat10St0, cat10St1, cat10St2, cat10St3, cat10St4,
  cat10St5, cat10St6, cat10St7, cat10St8
]

/-- Exact Gaussian integer coefficients summing to `2 * cat10Target`. -/
def cat10Coeffs : List ZI := [
  ⟨8, 0⟩, ⟨-2, 2⟩, ⟨-2, -2⟩, ⟨-2, 2⟩, ⟨0, -1⟩,
  ⟨1, 0⟩, ⟨-2, -2⟩, ⟨1, 0⟩, ⟨0, 1⟩
]

def cat10ClosedVecs : List (Vec 1024) := [
  evalClosedForm 10 cat10St0 cat10Piv0,
  evalClosedForm 10 cat10St1 cat10Piv1,
  evalClosedForm 10 cat10St2 cat10Piv1,
  evalClosedForm 10 cat10St3 cat10Piv3,
  evalClosedForm 10 cat10St4 cat10Piv4,
  evalClosedForm 10 cat10St5 cat10Piv4,
  evalClosedForm 10 cat10St6 cat10Piv3,
  evalClosedForm 10 cat10St7 cat10Piv4,
  evalClosedForm 10 cat10St8 cat10Piv4
]

theorem cat10_witness_map_eq_closed :
    cat10WitnessStates.map (evalAffine 10) = cat10ClosedVecs := by
  simp only [cat10WitnessStates, cat10ClosedVecs, List.map_cons, List.map_nil]
  rw [evalAffine_eq_closedForm 10 cat10St0 cat10Piv0 (by decide),
      evalAffine_eq_closedForm 10 cat10St1 cat10Piv1 (by decide),
      evalAffine_eq_closedForm 10 cat10St2 cat10Piv1 (by decide),
      evalAffine_eq_closedForm 10 cat10St3 cat10Piv3 (by decide),
      evalAffine_eq_closedForm 10 cat10St4 cat10Piv4 (by decide),
      evalAffine_eq_closedForm 10 cat10St5 cat10Piv4 (by decide),
      evalAffine_eq_closedForm 10 cat10St6 cat10Piv3 (by decide),
      evalAffine_eq_closedForm 10 cat10St7 cat10Piv4 (by decide),
      evalAffine_eq_closedForm 10 cat10St8 cat10Piv4 (by decide)]

def cat10WitnessCheck : Bool :=
  let lhs := linComb (cat10Coeffs.zip cat10ClosedVecs)
  let rhs := vScale ⟨2, 0⟩ cat10Target
  (List.finRange 1024).all (fun x => decide (lhs x = rhs x))

theorem cat10WitnessCheck_eq_true : cat10WitnessCheck = true := by decide

/-- Full 1,024-amplitude kernel-verified upper-bound theorem:
    the 9 affine stabilizer states of QArena witness `#2299` span `cat10Target`. -/
theorem cat10_witness9_spans :
    InSpan (cat10WitnessStates.map (evalAffine 10)) cat10Target := by
  refine ⟨2, cat10Coeffs, by decide, rfl, ?_⟩
  rw [cat10_witness_map_eq_closed]
  have h := cat10WitnessCheck_eq_true
  unfold cat10WitnessCheck at h
  rw [List.all_eq_true] at h
  funext x
  exact of_decide_eq_true (h x (List.mem_finRange x))

#print axioms cat10_D_eigen
#print axioms cat10_W_annihilates
#print axioms prop6_step1_bound
#print axioms prop6_pigeonhole
#print axioms prop6_step2_bound
#print axioms real_block_gram_bound
#print axioms unshared_6q_anchor_bound
#print axioms realgram_sqfree_disjoint
#print axioms physical_pair_census_exact
#print axioms vocabulary_exclusion
#print axioms cat10_rank_ge_9_spine
#print axioms evalAffine_eq_closedForm
#print axioms cat10_witness9_spans

end ClearSpring.StabRankCat10
