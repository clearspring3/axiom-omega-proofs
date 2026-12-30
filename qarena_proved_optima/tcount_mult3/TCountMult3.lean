/-
  ClearSpring Research Lab — AXIOM-OMEGA
  QArena Proved Optimum Proof: `tcount / mult-3` (GF(2^3) multiplication, modulus x^3 + x + 1)

  Main Theorem (`ClearSpring.TCountMult3.mult3_tcount_optimal`):
    Under the exact QArena `tcount` verifier model for `mult-3` (n = 9 qubits, GF(8) = F_2[x]/(x^3+x+1)):
      1. Upper bound: `Accepted witness29 ∧ score witness29 = 29`
      2. Lower bound: `∀ a : Artifact, Accepted a → 29 ≤ score a`

  Consequences:
    - Establishes T = 29 as the exact optimal T-count for GF(2^3) multiplication (QArena `tcount/mult-3`).
    - Formally refutes the unreproduced T = 23 entry in Vandaele (2024, Table 3) inside the Lean v4.36.0 kernel.
    - Completely self-contained, Init-only Lean v4.36.0 (zero Mathlib, zero sorry, zero native_decide).
    - Uses only standard axioms: `[propext, Classical.choice, Quot.sound]`.
-/

namespace ClearSpring.TCountMult3

-- ============================================================================
-- 1. Exact QArena `tcount / mult-3` Verifier Model
-- ============================================================================

structure Artifact where
  n : Int
  columns : List String

def score (a : Artifact) : Nat := a.columns.length

/-- Frozen `mult-3.json` triples for GF(8) = F_2[x]/(x^3 + x + 1). -/
def instanceTriples : List (Nat × Nat × Nat) :=
  [(0,0,0), (0,1,1), (0,2,2), (1,0,1), (1,1,2), (1,2,0),
   (1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)]

def orderedEntry (a b c : Fin 9) : Bool :=
  a.val < 3 && b.val / 3 == 1 && c.val / 3 == 2 &&
  instanceTriples.contains (a.val, b.val % 3, c.val % 3)

/-- Symmetric 3-tensor of GF(8) multiplication on 9 qubits `(a0..a2, b0..b2, c0..c2)`. -/
def target (p q r : Fin 9) : Bool :=
  orderedEntry p q r || orderedEntry p r q || orderedEntry q p r ||
  orderedEntry q r p || orderedEntry r p q || orderedEntry r q p

def wordOK (s : String) : Bool :=
  s.toList.length == 9 && s.toList.all (fun c => c == '0' || c == '1')

def decode (s : String) (i : Fin 9) : Bool :=
  match s.toList[i.val]? with
  | some '1' => true
  | _ => false

def signature (ys : List (Fin 9 → Bool)) (p q r : Fin 9) : Bool :=
  ys.foldl (fun acc y => xor acc (y p && y q && y r)) false

def Matches (ys : List (Fin 9 → Bool)) : Prop :=
  ∀ p q r : Fin 9, signature ys p q r = target p q r

def Valid (ys : List (Fin 9 → Bool)) : Prop :=
  1 ≤ ys.length ∧ ys.length ≤ 128 ∧ (∀ y ∈ ys, ∃ i : Fin 9, y i = true) ∧ Matches ys

def decoded (a : Artifact) : List (Fin 9 → Bool) := a.columns.map decode

def Accepted (a : Artifact) : Prop :=
  a.n = 9 ∧ a.columns.all wordOK = true ∧ Valid (decoded a)

-- ============================================================================
-- 2. Upper Bound: Verified 29-T Witness (QArena `tcount/mult-3`, s/31)
-- ============================================================================

def witness29 : Artifact where
  n := 9
  columns :=
    ["101111001", "110110100", "001011100", "111011111", "111010101",
     "010101001", "011111111", "010101010", "101110100", "000111011",
     "101111101", "101010001", "001010000", "001101000", "100011000",
     "100111001", "000101110", "111001101", "000001011", "001000101",
     "011011110", "000001001", "110111100", "111100110", "010010001",
     "010110011", "110001010", "110100011", "000110110"]

/-- Bitmask representation of `Fin 9 → Bool` as `Nat` in `[0, 512)`. -/
def packCol (y : Fin 9 → Bool) : Nat :=
  (if y 0 then 1 else 0) + (if y 1 then 2 else 0) + (if y 2 then 4 else 0) +
  (if y 3 then 8 else 0) + (if y 4 then 16 else 0) + (if y 5 then 32 else 0) +
  (if y 6 then 64 else 0) + (if y 7 then 128 else 0) + (if y 8 then 256 else 0)

def bit9 (v : Nat) (i : Fin 9) : Bool := v.testBit i.val

theorem packCol_lt (y : Fin 9 → Bool) : packCol y < 512 := by
  unfold packCol
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem bit9_packCol (y : Fin 9 → Bool) (i : Fin 9) : bit9 (packCol y) i = y i := by
  unfold bit9 packCol
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hb : ∀ j : Fin 9, (if y j then 1 else 0) ≤ 1 := fun j => by cases y j <;> decide
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7; have h8 := hb 8
  have hmul : ∀ (j : Fin 9) (c : Nat), (if y j then c else 0) = (if y j then 1 else 0) * c :=
    fun j c => by cases y j <;> simp
  rw [hmul 1 2, hmul 2 4, hmul 3 8, hmul 4 16, hmul 5 32, hmul 6 64, hmul 7 128, hmul 8 256]
  match i with
  | ⟨0, _⟩ => cases h : y 0 <;> simp [h] <;> omega
  | ⟨1, _⟩ => cases h : y 1 <;> simp [h] <;> omega
  | ⟨2, _⟩ => cases h : y 2 <;> simp [h] <;> omega
  | ⟨3, _⟩ => cases h : y 3 <;> simp [h] <;> omega
  | ⟨4, _⟩ => cases h : y 4 <;> simp [h] <;> omega
  | ⟨5, _⟩ => cases h : y 5 <;> simp [h] <;> omega
  | ⟨6, _⟩ => cases h : y 6 <;> simp [h] <;> omega
  | ⟨7, _⟩ => cases h : y 7 <;> simp [h] <;> omega
  | ⟨8, _⟩ => cases h : y 8 <;> simp [h] <;> omega

def witness29_masks : List Nat := (decoded witness29).map packCol

theorem witness29_matches_fast :
    (List.finRange 9).all (fun p => (List.finRange 9).all (fun q => (List.finRange 9).all (fun r =>
      witness29_masks.foldl (fun acc m => xor acc (bit9 m p && bit9 m q && bit9 m r)) false == target p q r))) = true := by
  decide

theorem foldl_xor_map_pack (ys : List (Fin 9 → Bool)) (p q r : Fin 9) (init : Bool) :
    (ys.map packCol).foldl (fun acc m => xor acc (bit9 m p && bit9 m q && bit9 m r)) init =
    ys.foldl (fun acc y => xor acc (y p && y q && y r)) init := by
  induction ys generalizing init with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons, bit9_packCol]
    exact ih _

theorem witness29_accepted : Accepted witness29 ∧ score witness29 = 29 := by
  refine ⟨⟨rfl, by decide, by decide, by decide, ?_, ?_⟩, rfl⟩
  · intro y hy
    have hmem : packCol y ∈ witness29_masks := List.mem_map.mpr ⟨y, hy, rfl⟩
    have hnz : ∀ m ∈ witness29_masks, m ≠ 0 := by decide
    have hne : packCol y ≠ 0 := hnz _ hmem
    by_cases h0 : y 0 = true; · exact ⟨0, h0⟩
    by_cases h1 : y 1 = true; · exact ⟨1, h1⟩
    by_cases h2 : y 2 = true; · exact ⟨2, h2⟩
    by_cases h3 : y 3 = true; · exact ⟨3, h3⟩
    by_cases h4 : y 4 = true; · exact ⟨4, h4⟩
    by_cases h5 : y 5 = true; · exact ⟨5, h5⟩
    by_cases h6 : y 6 = true; · exact ⟨6, h6⟩
    by_cases h7 : y 7 = true; · exact ⟨7, h7⟩
    by_cases h8 : y 8 = true; · exact ⟨8, h8⟩
    exfalso; apply hne
    have f0 : y 0 = false := Bool.eq_false_iff.mpr h0
    have f1 : y 1 = false := Bool.eq_false_iff.mpr h1
    have f2 : y 2 = false := Bool.eq_false_iff.mpr h2
    have f3 : y 3 = false := Bool.eq_false_iff.mpr h3
    have f4 : y 4 = false := Bool.eq_false_iff.mpr h4
    have f5 : y 5 = false := Bool.eq_false_iff.mpr h5
    have f6 : y 6 = false := Bool.eq_false_iff.mpr h6
    have f7 : y 7 = false := Bool.eq_false_iff.mpr h7
    have f8 : y 8 = false := Bool.eq_false_iff.mpr h8
    simp [packCol, f0, f1, f2, f3, f4, f5, f6, f7, f8]
  · intro p q r
    unfold signature
    rw [← foldl_xor_map_pack]
    have h := witness29_matches_fast
    rw [List.all_eq_true] at h
    have hp := h p (List.mem_finRange p)
    rw [List.all_eq_true] at hp
    have hq := hp q (List.mem_finRange q)
    rw [List.all_eq_true] at hq
    have hr := hq r (List.mem_finRange r)
    exact beq_iff_eq.mp hr

-- ============================================================================
-- 3. Binary-Tree Sums on [0, 2^k) (Depth 9 — Fast & Zero maxRecDepth)
-- ============================================================================

def sumTreeNat : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => sumTreeNat k f + sumTreeNat k (fun x => f (x + 2 ^ k))

def sumTreeInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | k + 1, f => sumTreeInt k f + sumTreeInt k (fun x => f (x + 2 ^ k))

def xorTree : Nat → (Nat → Bool) → Bool
  | 0, f => f 0
  | k + 1, f => xor (xorTree k f) (xorTree k (fun x => f (x + 2 ^ k)))

def allTree : Nat → (Nat → Bool) → Bool
  | 0, P => P 0
  | k + 1, P => allTree k P && allTree k (fun x => P (x + 2 ^ k))

def filterTree : Nat → (Nat → Bool) → List Nat
  | 0, P => if P 0 then [0] else []
  | k + 1, P => filterTree k P ++ (filterTree k (fun x => P (x + 2 ^ k))).map (· + 2 ^ k)

-- Clean Bool-foldl shift helper
theorem foldl_bool_xor_shift {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f x)), ih (f x), Bool.xor_assoc]

theorem foldl_bool_xor_cons {α : Type} (x : α) (xs : List α) (f : α → Bool) :
    (x :: xs).foldl (fun acc y => xor acc (f y)) false =
    xor (f x) (xs.foldl (fun acc y => xor acc (f y)) false) := by
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_bool_xor_shift xs f (f x)

theorem foldl_bool_xor_ext {α : Type} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => xor acc (f x)) false = l.foldl (fun acc x => xor acc (g x)) false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [foldl_bool_xor_cons, foldl_bool_xor_cons, h x (List.Mem.head _),
        ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem foldl_bool_xor_xor {α : Type} (l : List α) (f g : α → Bool) :
    l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
    xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [foldl_bool_xor_cons, foldl_bool_xor_cons, foldl_bool_xor_cons, ih]
    cases f x <;> cases g x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;>
      cases xs.foldl (fun acc y => xor acc (g y)) false <;> rfl

theorem foldl_nat_xor_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc ^^^ f x) init = init ^^^ l.foldl (fun acc x => acc ^^^ f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_xor]
    rw [ih (init ^^^ f x), ih (f x), Nat.xor_assoc]

theorem foldl_nat_xor_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    (x :: xs).foldl (fun acc y => acc ^^^ f y) 0 =
    f x ^^^ xs.foldl (fun acc y => acc ^^^ f y) 0 := by
  simp only [List.foldl_cons, Nat.zero_xor]
  exact foldl_nat_xor_shift xs f (f x)

theorem foldl_nat_xor_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    (l1 ++ l2).foldl (fun acc x => acc ^^^ f x) 0 =
    l1.foldl (fun acc x => acc ^^^ f x) 0 ^^^ l2.foldl (fun acc x => acc ^^^ f x) 0 := by
  rw [List.foldl_append, foldl_nat_xor_shift]

-- Basic properties of binary-tree combinators
theorem allTree_iff (k : Nat) (P : Nat → Bool) :
    allTree k P = true ↔ ∀ x < 2 ^ k, P x = true := by
  induction k generalizing P with
  | zero =>
    constructor
    · intro h x hx; have : x = 0 := by omega
      subst this; exact h
    · intro h; exact h 0 (by decide)
  | succ k ih =>
    simp only [allTree, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hlt : x < 2 ^ k
      · exact h1 x hlt
      · have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have := h2 (x - 2 ^ k) (by omega)
        have heq : x - 2 ^ k + 2 ^ k = x := by omega
        rwa [heq] at this
    · intro h
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      exact ⟨fun x hx => h x (by omega), fun x hx => h (x + 2 ^ k) (by omega)⟩

theorem sumTreeNat_ext (k : Nat) (f g : Nat → Nat) (h : ∀ x < 2 ^ k, f x = g x) :
    sumTreeNat k f = sumTreeNat k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [sumTreeNat]
    rw [ih f g (fun x hx => h x (by omega)),
        ih (fun x => f (x + 2 ^ k)) (fun x => g (x + 2 ^ k)) (fun x hx => h (x + 2 ^ k) (by omega))]

theorem sumTreeNat_add (k : Nat) (f g : Nat → Nat) :
    sumTreeNat k (fun x => f x + g x) = sumTreeNat k f + sumTreeNat k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [sumTreeNat, ih]; omega

theorem sumTreeNat_zero (k : Nat) : sumTreeNat k (fun _ => 0) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [sumTreeNat, ih]

theorem sumTreeInt_ext (k : Nat) (f g : Nat → Int) (h : ∀ x < 2 ^ k, f x = g x) :
    sumTreeInt k f = sumTreeInt k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [sumTreeInt]
    rw [ih f g (fun x hx => h x (by omega)),
        ih (fun x => f (x + 2 ^ k)) (fun x => g (x + 2 ^ k)) (fun x hx => h (x + 2 ^ k) (by omega))]

theorem sumTreeInt_add (k : Nat) (f g : Nat → Int) :
    sumTreeInt k (fun x => f x + g x) = sumTreeInt k f + sumTreeInt k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [sumTreeInt, ih]; omega

theorem sumTreeInt_le (k : Nat) (f g : Nat → Int) (h : ∀ x < 2 ^ k, f x ≤ g x) :
    sumTreeInt k f ≤ sumTreeInt k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [sumTreeInt]
    exact Int.add_le_add (ih f g (fun x hx => h x (by omega)))
      (ih (fun x => f (x + 2 ^ k)) (fun x => g (x + 2 ^ k)) (fun x hx => h (x + 2 ^ k) (by omega)))

theorem sumTreeInt_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumTreeInt k (fun x => c * f x) = c * sumTreeInt k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [sumTreeInt, ih, Int.mul_add]

theorem sumTreeInt_comm (k1 k2 : Nat) (f : Nat → Nat → Int) :
    sumTreeInt k1 (fun x => sumTreeInt k2 (fun y => f x y)) =
    sumTreeInt k2 (fun y => sumTreeInt k1 (fun x => f x y)) := by
  induction k1 generalizing f with
  | zero => rfl
  | succ k1 ih =>
    simp only [sumTreeInt]
    rw [ih f, ih (fun x y => f (x + 2 ^ k1) y), ← sumTreeInt_add]

theorem sumTreeInt_const (k : Nat) (c : Int) : sumTreeInt k (fun _ => c) = (2 ^ k : Nat) * c := by
  induction k with
  | zero => simp [sumTreeInt]
  | succ k ih =>
    simp only [sumTreeInt, ih]
    have hp : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    rw [hp, Int.add_mul]

theorem sumTreeInt_zero_rest (k : Nat) (c0 c1 : Int) :
    sumTreeInt k (fun x => if x = 0 then c0 else c1) = c0 + (((2 ^ k - 1 : Nat) : Int)) * c1 := by
  induction k with
  | zero => simp [sumTreeInt]
  | succ k ih =>
    simp only [sumTreeInt, ih]
    have h2 : sumTreeInt k (fun x => if x + 2 ^ k = 0 then c0 else c1) = ((2 ^ k : Nat) : Int) * c1 := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [sumTreeInt_ext k _ (fun _ => c1) (fun x _ => ite_eq_right (fun h => by omega))]
      exact sumTreeInt_const k c1
    rw [h2]
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hcast : ((2 ^ (k + 1) - 1 : Nat) : Int) = ((2 ^ k - 1 : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
      omega
    rw [hcast, Int.add_mul, Int.add_assoc]

theorem sumTreeInt_singleton (k : Nat) (v : Nat) (hv : v < 2 ^ k) (c : Int) :
    sumTreeInt k (fun x => if x = v then c else 0) = c := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by omega
    subst this; simp [sumTreeInt]
  | succ k ih =>
    simp only [sumTreeInt]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : v < 2 ^ k
    · rw [ih v hlt]
      have hzero : sumTreeInt k (fun x => if x + 2 ^ k = v then c else 0) = 0 := by
        rw [sumTreeInt_ext k _ (fun _ => 0) (fun x _ => ite_eq_right (fun h => by omega))]
        rw [sumTreeInt_const]; simp
      rw [hzero]; omega
    · have hzero : sumTreeInt k (fun x => if x = v then c else 0) = 0 := by
        rw [sumTreeInt_ext k _ (fun _ => 0) (fun x hx => ite_eq_right (fun h => by omega))]
        rw [sumTreeInt_const]; simp
      rw [hzero]
      have hsub : sumTreeInt k (fun x => if x + 2 ^ k = v then c else 0) =
          sumTreeInt k (fun x => if x = v - 2 ^ k then c else 0) := by
        apply sumTreeInt_ext; intro x _
        by_cases h : x = v - 2 ^ k
        · subst h
          have h1 : v - 2 ^ k + 2 ^ k = v := by omega
          simp only [h1, ↓reduceIte]
        · have h1 : x + 2 ^ k ≠ v := by omega
          simp only [h, h1, ↓reduceIte]
      rw [hsub, ih (v - 2 ^ k) (by omega)]; omega

theorem xorTree_ext (k : Nat) (f g : Nat → Bool) (h : ∀ x < 2 ^ k, f x = g x) :
    xorTree k f = xorTree k g := by
  induction k generalizing f g with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [xorTree]
    rw [ih f g (fun x hx => h x (by omega)),
        ih (fun x => f (x + 2 ^ k)) (fun x => g (x + 2 ^ k)) (fun x hx => h (x + 2 ^ k) (by omega))]

theorem xorTree_xor (k : Nat) (f g : Nat → Bool) :
    xorTree k (fun x => xor (f x) (g x)) = xor (xorTree k f) (xorTree k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [xorTree, ih]
    cases xorTree k f <;> cases xorTree k g <;>
      cases xorTree k (fun x => f (x + 2 ^ k)) <;> cases xorTree k (fun x => g (x + 2 ^ k)) <;> rfl

theorem xorTree_false (k : Nat) : xorTree k (fun _ => false) = false := by
  induction k with | zero => rfl | succ k ih => simp [xorTree, ih]

theorem xorTree_and_const (k : Nat) (c : Bool) (f : Nat → Bool) :
    xorTree k (fun x => c && f x) = (c && xorTree k f) := by
  cases c
  · simp [xorTree_false]
  · simp

theorem xorTree_mod2 (k : Nat) (f : Nat → Bool) :
    (sumTreeNat k (fun x => if f x then 1 else 0) % 2 == 1) = xorTree k f := by
  induction k generalizing f with
  | zero => unfold sumTreeNat xorTree; dsimp only; cases f 0 <;> rfl
  | succ k ih =>
    simp only [sumTreeNat, xorTree, ← ih]
    generalize sumTreeNat k (fun x => if f x then 1 else 0) = a
    generalize sumTreeNat k (fun x => if f (x + 2 ^ k) then 1 else 0) = b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
      simp [ha, hb, hab]

theorem foldl_xor_comm_tree {α : Type} (l : List α) (k : Nat) (f : α → Nat → Bool) :
    l.foldl (fun acc a => xor acc (xorTree k (f a))) false =
    xorTree k (fun x => l.foldl (fun acc a => xor acc (f a x)) false) := by
  induction l with
  | nil => simp [xorTree_false]
  | cons a as ih =>
    rw [foldl_bool_xor_cons, ih, ← xorTree_xor]
    apply xorTree_ext; intro x _
    rw [foldl_bool_xor_cons]

-- Properties of `filterTree`
theorem filterTree_length (k : Nat) (P : Nat → Bool) :
    (filterTree k P).length = sumTreeNat k (fun x => if P x then 1 else 0) := by
  induction k generalizing P with
  | zero => unfold filterTree sumTreeNat; dsimp only; cases P 0 <;> rfl
  | succ k ih =>
    simp only [filterTree, List.length_append, List.length_map, sumTreeNat, ih]

theorem filterTree_mem (k : Nat) (P : Nat → Bool) (v : Nat) :
    v ∈ filterTree k P ↔ v < 2 ^ k ∧ P v = true := by
  induction k generalizing P v with
  | zero =>
    unfold filterTree
    cases hP : P 0
    · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro hv; have : v = 0 := by omega
      subst this; simp [hP]
    · simp only [↓reduceIte, List.mem_singleton]
      constructor
      · intro hv; subst hv; exact ⟨by decide, hP⟩
      · rintro ⟨hv, _⟩; omega
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [filterTree, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, hy2⟩
    · rintro ⟨hv, hPv⟩
      by_cases hlt : v < 2 ^ k
      · exact Or.inl ⟨hlt, hPv⟩
      · right
        refine ⟨v - 2 ^ k, ⟨by omega, ?_⟩, by omega⟩
        have heq : v - 2 ^ k + 2 ^ k = v := by omega
        rwa [heq]

theorem nodup_map_add (l : List Nat) (c : Nat) (hnd : l.Nodup) : (l.map (· + c)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    have : y = x := by omega
    subst this; exact h.1 hy

theorem filterTree_nodup (k : Nat) (P : Nat → Bool) : (filterTree k P).Nodup := by
  induction k generalizing P with
  | zero => unfold filterTree; cases P 0 <;> simp
  | succ k ih =>
    simp only [filterTree]
    rw [List.nodup_append]
    refine ⟨ih P, nodup_map_add _ _ (ih _), ?_⟩
    intro a ha b hb heq
    have ha' := (filterTree_mem k P a).mp ha
    rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
    omega

theorem bit9_xor (a b : Nat) (r : Fin 9) : bit9 (a ^^^ b) r = xor (bit9 a r) (bit9 b r) := by
  unfold bit9; exact Nat.testBit_xor a b r.val

theorem bit9_foldl_xor {α : Type} (l : List α) (f : α → Nat) (r : Fin 9) :
    bit9 (l.foldl (fun acc x => acc ^^^ f x) 0) r =
    l.foldl (fun acc x => xor acc (bit9 (f x) r)) false := by
  induction l with
  | nil => simp [bit9]
  | cons x xs ih =>
    rw [foldl_nat_xor_cons, foldl_bool_xor_cons, bit9_xor, ih]

theorem bit9_filterTree_xor (k : Nat) (P : Nat → Bool) (f : Nat → Nat) (r : Fin 9) :
    bit9 ((filterTree k P).foldl (fun acc v => acc ^^^ f v) 0) r =
    xorTree k (fun v => P v && bit9 (f v) r) := by
  induction k generalizing P f with
  | zero =>
    unfold filterTree xorTree
    cases hP : P 0
    · simp only [hP, Bool.false_eq_true, ↓reduceIte, List.foldl_nil, bit9, Nat.zero_testBit, Bool.false_and]
    · simp only [hP, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_xor, Bool.true_and]
  | succ k ih =>
    simp only [filterTree, xorTree]
    rw [foldl_nat_xor_append, bit9_xor, ih P f, List.foldl_map]
    exact congrArg (xor _) (ih (fun x => P (x + 2 ^ k)) (fun x => f (x + 2 ^ k)))

theorem nat_eq_of_bit9_eq (a b : Nat) (ha : a < 512) (hb : b < 512)
    (h : ∀ r : Fin 9, bit9 a r = bit9 b r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · exact h ⟨i, hi⟩
  · have hpow : 512 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 9 ≤ i)
    have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)
    rw [ha0, hb0]

theorem eq_of_xor_eq_zero (a b : Nat) (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi : (a ^^^ b).testBit i = (0 : Nat).testBit i := congrArg (fun x => x.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢

-- ============================================================================
-- 4. Even Completion & Walsh-Parseval on [0, 512)
-- ============================================================================

def dot9 (u v : Nat) : Bool :=
  xor (xor (xor (xor (u.testBit 0 && v.testBit 0) (u.testBit 1 && v.testBit 1))
                (xor (u.testBit 2 && v.testBit 2) (u.testBit 3 && v.testBit 3)))
           (xor (xor (u.testBit 4 && v.testBit 4) (u.testBit 5 && v.testBit 5))
                (xor (u.testBit 6 && v.testBit 6) (u.testBit 7 && v.testBit 7))))
      (u.testBit 8 && v.testBit 8)

def wt512 (A : Nat → Bool) : Nat := sumTreeNat 9 (fun x => if A x then 1 else 0)

def sigA (A : Nat → Bool) (p q r : Fin 9) : Bool :=
  xorTree 9 (fun v => A v && bit9 v p && bit9 v q && bit9 v r)

def toggleAt (A : Nat → Bool) (v : Nat) : Nat → Bool :=
  fun x => if x = v then !A x else A x

theorem sumTreeNat_toggle_le (k : Nat) (A : Nat → Bool) (v : Nat) (hv : v < 2 ^ k) :
    sumTreeNat k (fun x => if toggleAt A v x then 1 else 0) ≤
    sumTreeNat k (fun x => if A x then 1 else 0) + 1 := by
  induction k generalizing A v with
  | zero =>
    have : v = 0 := by omega
    subst this; unfold sumTreeNat toggleAt; simp; cases A 0 <;> decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [sumTreeNat]
    by_cases hlt : v < 2 ^ k
    · have h1 := ih A v hlt
      have h2 : sumTreeNat k (fun x => if toggleAt A v (x + 2 ^ k) then 1 else 0) =
          sumTreeNat k (fun x => if A (x + 2 ^ k) then 1 else 0) := by
        apply sumTreeNat_ext; intro x _
        have hne : x + 2 ^ k ≠ v := by omega
        simp [toggleAt, hne]
      omega
    · have h1 : sumTreeNat k (fun x => if toggleAt A v x then 1 else 0) =
          sumTreeNat k (fun x => if A x then 1 else 0) := by
        apply sumTreeNat_ext; intro x hx
        have hne : x ≠ v := by omega
        simp [toggleAt, hne]
      have h2 : sumTreeNat k (fun x => if toggleAt A v (x + 2 ^ k) then 1 else 0) =
          sumTreeNat k (fun x => if toggleAt (fun y => A (y + 2 ^ k)) (v - 2 ^ k) x then 1 else 0) := by
        apply sumTreeNat_ext; intro x _
        by_cases h : x = v - 2 ^ k
        · subst h
          have h1 : v - 2 ^ k + 2 ^ k = v := by omega
          simp [toggleAt, h1]
        · have h1 : x + 2 ^ k ≠ v := by omega
          simp [toggleAt, h, h1]
      have h3 := ih (fun y => A (y + 2 ^ k)) (v - 2 ^ k) (by omega)
      omega

theorem xorTree_toggle (k : Nat) (A : Nat → Bool) (v : Nat) (hv : v < 2 ^ k) (P : Nat → Bool) :
    xorTree k (fun x => toggleAt A v x && P x) =
    xor (xorTree k (fun x => A x && P x)) (P v) := by
  induction k generalizing A v P with
  | zero =>
    have : v = 0 := by omega
    subst this; unfold xorTree toggleAt; simp; cases A 0 <;> cases P 0 <;> decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [xorTree]
    by_cases hlt : v < 2 ^ k
    · rw [ih A v hlt P]
      have h2 : xorTree k (fun x => toggleAt A v (x + 2 ^ k) && P (x + 2 ^ k)) =
          xorTree k (fun x => A (x + 2 ^ k) && P (x + 2 ^ k)) := by
        apply xorTree_ext; intro x _
        have hne : x + 2 ^ k ≠ v := by omega
        simp [toggleAt, hne]
      rw [h2]
      cases xorTree k (fun x => A x && P x) <;> cases P v <;>
        cases xorTree k (fun x => A (x + 2 ^ k) && P (x + 2 ^ k)) <;> rfl
    · have h1 : xorTree k (fun x => toggleAt A v x && P x) = xorTree k (fun x => A x && P x) := by
        apply xorTree_ext; intro x hx
        have hne : x ≠ v := by omega
        simp [toggleAt, hne]
      have h2 : xorTree k (fun x => toggleAt A v (x + 2 ^ k) && P (x + 2 ^ k)) =
          xorTree k (fun x => toggleAt (fun y => A (y + 2 ^ k)) (v - 2 ^ k) x && P (x + 2 ^ k)) := by
        apply xorTree_ext; intro x _
        by_cases h : x = v - 2 ^ k
        · subst h
          have h1 : v - 2 ^ k + 2 ^ k = v := by omega
          simp [toggleAt, h1]
        · have h1 : x + 2 ^ k ≠ v := by omega
          simp [toggleAt, h, h1]
      rw [h1, h2, ih (fun y => A (y + 2 ^ k)) (v - 2 ^ k) (by omega) (fun y => P (y + 2 ^ k))]
      have heq : v - 2 ^ k + 2 ^ k = v := by omega
      rw [heq, Bool.xor_assoc]

def buildSupport : List (Fin 9 → Bool) → (Nat → Bool)
  | [] => fun _ => false
  | y :: ys => toggleAt (buildSupport ys) (packCol y)

theorem buildSupport_wt_le (ys : List (Fin 9 → Bool)) :
    wt512 (buildSupport ys) ≤ ys.length := by
  induction ys with
  | nil => unfold buildSupport wt512; simp [sumTreeNat_zero]
  | cons y ys ih =>
    unfold buildSupport wt512
    have h := sumTreeNat_toggle_le 9 (buildSupport ys) (packCol y) (packCol_lt y)
    simp only [List.length_cons]; unfold wt512 at ih; omega

theorem buildSupport_sig (ys : List (Fin 9 → Bool)) (p q r : Fin 9) :
    sigA (buildSupport ys) p q r = signature ys p q r := by
  induction ys with
  | nil => unfold buildSupport sigA signature; simp [xorTree_false]
  | cons y ys ih =>
    unfold buildSupport sigA signature
    rw [foldl_bool_xor_cons]
    have h := xorTree_toggle 9 (buildSupport ys) (packCol y) (packCol_lt y)
      (fun x => bit9 x p && bit9 x q && bit9 x r)
    have h1 : xorTree 9 (fun x => toggleAt (buildSupport ys) (packCol y) x &&
        bit9 x p && bit9 x q && bit9 x r) =
      xorTree 9 (fun x => toggleAt (buildSupport ys) (packCol y) x &&
        (bit9 x p && bit9 x q && bit9 x r)) := by
      apply xorTree_ext; intro x _; simp [Bool.and_assoc]
    have h2 : xorTree 9 (fun x => buildSupport ys x && (bit9 x p && bit9 x q && bit9 x r)) =
      sigA (buildSupport ys) p q r := by
      unfold sigA; apply xorTree_ext; intro x _; simp [Bool.and_assoc]
    rw [h1, h, h2, ih, bit9_packCol, bit9_packCol, bit9_packCol]
    unfold signature
    exact Bool.xor_comm _ _

theorem even_completion (ys : List (Fin 9 → Bool)) (hy : Matches ys) (hlen : ys.length ≤ 28) :
    ∃ A : Nat → Bool, wt512 A % 2 = 0 ∧ wt512 A ≤ 28 ∧
      ∀ p q r : Fin 9, sigA A p q r = target p q r := by
  let A0 := buildSupport ys
  have hwt0 : wt512 A0 ≤ 28 := Nat.le_trans (buildSupport_wt_le ys) hlen
  have hsig0 : ∀ p q r, sigA A0 p q r = target p q r := fun p q r => by
    rw [buildSupport_sig ys p q r]; exact hy p q r
  by_cases hev : wt512 A0 % 2 = 0
  · exact ⟨A0, hev, hwt0, hsig0⟩
  · let A := toggleAt A0 0
    have hodd : wt512 A0 ≤ 27 := by omega
    have hwt_le : wt512 A ≤ 28 :=
      Nat.le_trans (sumTreeNat_toggle_le 9 A0 0 (by decide)) (by unfold wt512 at hodd; omega)
    have hpar : wt512 A % 2 = 0 := by
      have hxor := xorTree_toggle 9 A0 0 (by decide) (fun _ => true)
      have h1 : (wt512 A % 2 == 1) = xorTree 9 A := xorTree_mod2 9 A
      have h2 : (wt512 A0 % 2 == 1) = xorTree 9 A0 := xorTree_mod2 9 A0
      have ha : xorTree 9 (fun x => toggleAt A0 0 x && true) = xorTree 9 A := by
        apply xorTree_ext; intro x _; simp [A]
      have ha0 : xorTree 9 (fun x => A0 x && true) = xorTree 9 A0 := by
        apply xorTree_ext; intro x _; simp
      rw [ha, ha0] at hxor
      have hodd2 : (wt512 A0 % 2 == 1) = true := by simp; omega
      rw [h2] at hodd2; rw [hodd2] at hxor
      simp only [Bool.true_xor] at hxor
      rw [hxor] at h1
      have : ¬ (wt512 A % 2 = 1) := fun h => by simp [h] at h1
      omega
    have hsig : ∀ p q r, sigA A p q r = target p q r := by
      intro p q r
      unfold sigA
      have h := xorTree_toggle 9 A0 0 (by decide) (fun x => bit9 x p && bit9 x q && bit9 x r)
      have h0bit : bit9 0 p = false := by simp [bit9]
      have h1 : xorTree 9 (fun x => A x && bit9 x p && bit9 x q && bit9 x r) =
        xorTree 9 (fun x => toggleAt A0 0 x && (bit9 x p && bit9 x q && bit9 x r)) := by
        apply xorTree_ext; intro x _; simp [A, Bool.and_assoc]
      have h2 : xorTree 9 (fun x => A0 x && (bit9 x p && bit9 x q && bit9 x r)) =
        sigA A0 p q r := by
        unfold sigA; apply xorTree_ext; intro x _; simp [Bool.and_assoc]
      rw [h1, h, h2, h0bit]; simp [hsig0 p q r]
    exact ⟨A, hpar, hwt_le, hsig⟩

-- Clean `dot9` algebra via `Nat.testBit`!
theorem dot9_eq_foldl (u v : Nat) :
    dot9 u v = (List.finRange 9).foldl (fun acc p => xor acc (bit9 u p && bit9 v p)) false := by
  have hlist : List.finRange 9 =
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩,
       ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩, ⟨8,by decide⟩] := by decide
  rw [hlist]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, dot9, bit9]
  simp only [Bool.xor_assoc]

theorem dot9_comm (u v : Nat) : dot9 u v = dot9 v u := by
  rw [dot9_eq_foldl, dot9_eq_foldl]
  apply foldl_bool_xor_ext; intro p _; exact Bool.and_comm _ _

theorem dot9_zero_right (u : Nat) : dot9 u 0 = false := by
  simp [dot9]

theorem dot9_zero_left (v : Nat) : dot9 0 v = false := by
  simp [dot9]

theorem dot9_xor_right (u v w : Nat) : dot9 u (v ^^^ w) = xor (dot9 u v) (dot9 u w) := by
  rw [dot9_eq_foldl, dot9_eq_foldl, dot9_eq_foldl, ← foldl_bool_xor_xor]
  apply foldl_bool_xor_ext; intro p _
  rw [bit9_xor]
  cases bit9 u p <;> cases bit9 v p <;> cases bit9 w p <;> rfl

theorem dot9_xor_left (u v w : Nat) : dot9 (u ^^^ v) w = xor (dot9 u w) (dot9 v w) := by
  rw [dot9_comm, dot9_xor_right, dot9_comm w u, dot9_comm w v]

-- Walsh-Parseval via depth-9 binary trees!
def signB (b : Bool) : Int := if b then -1 else 1

def walsh (A : Nat → Bool) (u : Nat) : Int :=
  sumTreeInt 9 (fun v => if A v then signB (dot9 u v) else 0)

theorem signB_xor (a b : Bool) : signB (xor a b) = signB a * signB b := by
  cases a <;> cases b <;> decide

def dotK : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, u, d => xor (dotK k u d) (u.testBit k && d.testBit k)

theorem dot9_eq_dotK (u d : Nat) : dot9 u d = dotK 9 u d := by
  rw [dot9_eq_foldl]
  have hlist : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  rw [hlist]
  simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, dotK, bit9]
  rfl

theorem testBit_eq_mod2 (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have h : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize (n / 2 ^ i) % 2 = x at h ⊢
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl

theorem testBit_add_pow_lt (k j u : Nat) (hj : j < k) :
    (u + 2 ^ k).testBit j = u.testBit j := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ^ (k - j) % 2 = 0 := by
    have : k - j = (k - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have hmod : (u / 2 ^ j + 2 ^ (k - j)) % 2 = (u / 2 ^ j) % 2 := by omega
  rw [hmod]

theorem testBit_add_pow_eq (k u : Nat) (hu : u < 2 ^ k) :
    (u + 2 ^ k).testBit k = true := by
  rw [testBit_eq_mod2]
  have hdiv : (u + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hu]
  rw [hdiv]; rfl

theorem testBit_mod_pow_lt (k j d : Nat) (hj : j < k) :
    (d % 2 ^ k).testBit j = d.testBit j := by
  rw [testBit_eq_mod2, testBit_eq_mod2]
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ^ (k - j) % 2 = 0 := by
    have : k - j = (k - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  have hsplit : d = d % 2 ^ k + (d / 2 ^ k) * 2 ^ k := by
    have hdm := Nat.div_add_mod d (2 ^ k)
    rw [Nat.mul_comm] at hdm; omega
  have hdiv : d / 2 ^ j = (d % 2 ^ k) / 2 ^ j + (d / 2 ^ k) * 2 ^ (k - j) := by
    have h1 : d = d % 2 ^ k + ((d / 2 ^ k) * 2 ^ (k - j)) * 2 ^ j := by
      rw [Nat.mul_assoc, ← hpow]; exact hsplit
    calc d / 2 ^ j
        = (d % 2 ^ k + ((d / 2 ^ k) * 2 ^ (k - j)) * 2 ^ j) / 2 ^ j := congrArg (· / 2 ^ j) h1
      _ = (d % 2 ^ k) / 2 ^ j + (d / 2 ^ k) * 2 ^ (k - j) := Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)
  rw [hdiv]
  have hm : ((d % 2 ^ k) / 2 ^ j + d / 2 ^ k * 2 ^ (k - j)) % 2 = ((d % 2 ^ k) / 2 ^ j) % 2 := by
    have hmul : (d / 2 ^ k * 2 ^ (k - j)) % 2 = 0 := by rw [Nat.mul_mod, heven]; simp
    omega
  rw [hm]

theorem dotK_add_pow (k u d : Nat) (hu : u < 2 ^ k) :
    dotK (k + 1) (u + 2 ^ k) d = xor (dotK k u d) (d.testBit k) := by
  have hlow : ∀ j ≤ k, dotK j (u + 2 ^ k) d = dotK j u d := by
    intro j hj; induction j with
    | zero => rfl
    | succ j ih =>
      simp only [dotK, ih (by omega), testBit_add_pow_lt k j u (by omega)]
  simp only [dotK, hlow k (Nat.le_refl k), testBit_add_pow_eq k u hu, Bool.true_and]

theorem dotK_lt_pow (k u d : Nat) (hu : u < 2 ^ k) :
    dotK (k + 1) u d = dotK k u d := by
  simp only [dotK, Nat.testBit_lt_two_pow hu, Bool.false_and, Bool.xor_false]

theorem char_orthog_k (k d : Nat) (hd : d < 2 ^ k) :
    sumTreeInt k (fun u => signB (dotK k u d)) = if d = 0 then ((2 ^ k : Nat) : Int) else 0 := by
  induction k generalizing d with
  | zero =>
    have : d = 0 := by omega
    subst this; simp [sumTreeInt, dotK, signB]
  | succ k ih =>
    simp only [sumTreeInt]
    have h1 : sumTreeInt k (fun u => signB (dotK (k + 1) u d)) =
        sumTreeInt k (fun u => signB (dotK k u d)) :=
      sumTreeInt_ext k _ _ (fun u hu => by rw [dotK_lt_pow k u d hu])
    have h2 : sumTreeInt k (fun u => signB (dotK (k + 1) (u + 2 ^ k) d)) =
        signB (d.testBit k) * sumTreeInt k (fun u => signB (dotK k u d)) := by
      rw [← sumTreeInt_mul_left]
      apply sumTreeInt_ext; intro u hu
      rw [dotK_add_pow k u d hu, signB_xor, Int.mul_comm]
    rw [h1, h2]
    have hmod : ∀ u < 2 ^ k, dotK k u d = dotK k u (d % 2 ^ k) := by
      intro u _
      have hgen : ∀ j ≤ k, dotK j u d = dotK j u (d % 2 ^ k) := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ihj => simp only [dotK, ihj (by omega), testBit_mod_pow_lt k j d (by omega)]
      exact hgen k (Nat.le_refl k)
    rw [sumTreeInt_ext k _ (fun u => signB (dotK k u (d % 2 ^ k))) (fun u hu => by rw [hmod u hu])]
    rw [ih (d % 2 ^ k) (Nat.mod_lt d (Nat.two_pow_pos k))]
    have htop : d.testBit k = (d / 2 ^ k == 1) := by
      rw [testBit_eq_mod2]
      have hdiv : d / 2 ^ k < 2 := by
        have hp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
        rw [hp] at hd; exact Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt hdiv]
    rw [htop]
    by_cases hd0 : d = 0
    · subst hd0; simp [signB]
      have hp : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      omega
    · simp only [hd0, ↓reduceIte]
      by_cases hm0 : d % 2 ^ k = 0
      · have hdiv1 : d / 2 ^ k = 1 := by
          have hdiv_lt : d / 2 ^ k < 2 := by
            have hp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
            rw [hp] at hd; exact Nat.div_lt_of_lt_mul (by omega)
          have hdiv_ne : d / 2 ^ k ≠ 0 := by
            intro h0; have hdm := Nat.div_add_mod d (2 ^ k); rw [h0, hm0] at hdm; simp at hdm; exact hd0 hdm.symm
          cases hq : d / 2 ^ k with
          | zero => exact False.elim (hdiv_ne hq)
          | succ m =>
            cases m with
            | zero => rfl
            | succ m' => omega
        simp only [hm0, ↓reduceIte, hdiv1, beq_self_eq_true, signB]; omega
      · simp [hm0]

theorem char_orthog (d : Nat) (hd : d < 512) :
    sumTreeInt 9 (fun u => signB (dot9 u d)) = if d = 0 then 512 else 0 := by
  rw [sumTreeInt_ext 9 _ (fun u => signB (dotK 9 u d)) (fun u _ => by rw [dot9_eq_dotK])]
  exact char_orthog_k 9 d hd

theorem sumTreeInt_mul_prod (k m : Nat) (f g : Nat → Int) :
    sumTreeInt k f * sumTreeInt m g =
    sumTreeInt k (fun v => sumTreeInt m (fun w => f v * g w)) := by
  induction k generalizing f with
  | zero =>
    change f 0 * sumTreeInt m g = sumTreeInt m (fun w => f 0 * g w)
    rw [← sumTreeInt_mul_left]
  | succ k ih =>
    simp only [sumTreeInt, Int.add_mul, ih]

theorem walsh_parseval (A : Nat → Bool) :
    sumTreeInt 9 (fun u => walsh A u * walsh A u) = 512 * (wt512 A : Int) := by
  have hexp : ∀ u : Nat, walsh A u * walsh A u =
      sumTreeInt 9 (fun v => sumTreeInt 9 (fun w =>
        if A v && A w then signB (dot9 u (v ^^^ w)) else 0)) := by
    intro u; unfold walsh
    rw [sumTreeInt_mul_prod 9 9]
    apply sumTreeInt_ext; intro v _; apply sumTreeInt_ext; intro w _
    cases A v <;> cases A w <;> simp [dot9_xor_right, signB_xor]
  rw [sumTreeInt_ext 9 _ _ (fun u _ => hexp u)]
  rw [sumTreeInt_comm 9 9]
  have hswap : ∀ v < 512,
      sumTreeInt 9 (fun u => sumTreeInt 9 (fun w =>
        if A v && A w then signB (dot9 u (v ^^^ w)) else 0)) =
      if A v then 512 else 0 := by
    intro v hv
    rw [sumTreeInt_comm 9 9]
    have hinner : ∀ w < 512,
        sumTreeInt 9 (fun u => if A v && A w then signB (dot9 u (v ^^^ w)) else 0) =
        if w = v then (if A v then 512 else 0) else 0 := by
      intro w hw
      by_cases havw : (A v && A w) = true
      · simp only [havw, ↓reduceIte]
        have hxlt : v ^^^ w < 512 := Nat.xor_lt_two_pow (n := 9) hv hw
        rw [char_orthog (v ^^^ w) hxlt]
        have hav : A v = true := (Bool.and_eq_true _ _).mp havw |>.1
        by_cases hwv : w = v
        · subst hwv; simp [Nat.xor_self, hav]
        · have hne : v ^^^ w ≠ 0 := fun h => hwv (eq_of_xor_eq_zero v w h).symm
          simp [hne, hwv]
      · have hf : (A v && A w) = false := Bool.eq_false_iff.mpr havw
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [sumTreeInt_const]; simp
        by_cases hwv : w = v
        · subst hwv; simp at hf; simp [hf]
        · simp [hwv]
    rw [sumTreeInt_ext 9 _ _ hinner]
    exact sumTreeInt_singleton 9 v hv (if A v then 512 else 0)
  rw [sumTreeInt_ext 9 _ _ hswap]
  unfold wt512
  have hcast : ∀ k : Nat, ∀ (f : Nat → Bool),
      sumTreeInt k (fun v => if f v then (512 : Int) else 0) =
      512 * (sumTreeNat k (fun v => if f v then 1 else 0) : Int) := by
    intro k f; induction k generalizing f with
    | zero => unfold sumTreeInt sumTreeNat; dsimp only; cases f 0 <;> rfl
    | succ k ih => simp only [sumTreeInt, sumTreeNat, ih]; omega
  exact hcast 9 A

def countHalf (A : Nat → Bool) (u : Nat) (b : Bool) : Nat :=
  sumTreeNat 9 (fun v => if A v && (dot9 u v == b) then 1 else 0)

theorem countHalf_sum (A : Nat → Bool) (u : Nat) :
    countHalf A u false + countHalf A u true = wt512 A := by
  unfold countHalf wt512
  rw [← sumTreeNat_add]
  apply sumTreeNat_ext; intro v _
  cases A v <;> cases dot9 u v <;> rfl

theorem walsh_eq_diff (A : Nat → Bool) (u : Nat) :
    walsh A u = (countHalf A u false : Int) - (countHalf A u true : Int) := by
  unfold walsh countHalf
  have hgen : ∀ k : Nat, ∀ (f g : Nat → Bool),
      sumTreeInt k (fun v => if f v then signB (g v) else 0) =
      (sumTreeNat k (fun v => if f v && (g v == false) then 1 else 0) : Int) -
      (sumTreeNat k (fun v => if f v && (g v == true) then 1 else 0) : Int) := by
    intro k f g; induction k generalizing f g with
    | zero => unfold sumTreeInt sumTreeNat signB; dsimp only; cases f 0 <;> cases g 0 <;> rfl
    | succ k ih => simp only [sumTreeInt, sumTreeNat, ih]; omega
  exact hgen 9 A (dot9 u)

theorem walsh_zero (A : Nat → Bool) : walsh A 0 = (wt512 A : Int) := by
  rw [walsh_eq_diff]
  have hf : countHalf A 0 false = wt512 A := by
    unfold countHalf wt512; apply sumTreeNat_ext; intro v _; simp [dot9_zero_left]
  have ht : countHalf A 0 true = 0 := by
    unfold countHalf
    rw [sumTreeNat_ext 9 _ (fun _ => 0) (fun v _ => by simp [dot9_zero_left]), sumTreeNat_zero]
  rw [hf, ht]; omega

theorem exists_small_half (A : Nat → Bool)
    (hev : wt512 A % 2 = 0) (hwt : wt512 A ≤ 28)
    (hhalves_even : ∀ u < 512, countHalf A u true % 2 = 0) :
    ∃ u < 512, u ≠ 0 ∧ ∃ b : Bool, countHalf A u b ≤ 10 := by
  by_cases h22 : wt512 A ≤ 22
  · refine ⟨1, by decide, by decide, ?_⟩
    have hsum := countHalf_sum A 1
    have ht := hhalves_even 1 (by decide)
    by_cases hle : countHalf A 1 false ≤ 10
    · exact ⟨false, hle⟩
    · exact ⟨true, by omega⟩
  · by_cases hex : ∃ u < 512, u ≠ 0 ∧ ∃ b : Bool, countHalf A u b ≤ 10
    · exact hex
    · exfalso
      have hall : ∀ u < 512, u ≠ 0 → walsh A u * walsh A u ≤ 16 := by
        intro u hult hu
        have hf_gt : ¬ (countHalf A u false ≤ 10) := fun h => hex ⟨u, hult, hu, false, h⟩
        have ht_gt : ¬ (countHalf A u true ≤ 10) := fun h => hex ⟨u, hult, hu, true, h⟩
        have hsum := countHalf_sum A u
        have hte := hhalves_even u hult
        have hfe : countHalf A u false % 2 = 0 := by omega
        have hf12 : 12 ≤ countHalf A u false := by omega
        have ht12 : 12 ≤ countHalf A u true := by omega
        have hw := walsh_eq_diff A u
        have hcases : walsh A u = -4 ∨ walsh A u = -3 ∨ walsh A u = -2 ∨ walsh A u = -1 ∨
               walsh A u = 0 ∨ walsh A u = 1 ∨ walsh A u = 2 ∨ walsh A u = 3 ∨ walsh A u = 4 := by omega
        rcases hcases with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
      have hpars := walsh_parseval A
      have hupper : sumTreeInt 9 (fun u => walsh A u * walsh A u) ≤
          (wt512 A : Int) * (wt512 A : Int) + 511 * 16 := by
        have hle : sumTreeInt 9 (fun u => walsh A u * walsh A u) ≤
            sumTreeInt 9 (fun u => if u = 0 then (wt512 A : Int) * (wt512 A : Int) else 16) := by
          apply sumTreeInt_le; intro u hu
          by_cases h0 : u = 0
          · subst h0; simp [walsh_zero]
          · simp only [h0, ↓reduceIte]; exact hall u hu h0
        have hval := sumTreeInt_zero_rest 9 ((wt512 A : Int) * (wt512 A : Int)) 16
        exact Int.le_trans hle (by rw [hval]; omega)
      rw [hpars] at hupper
      have hcase : wt512 A = 24 ∨ wt512 A = 26 ∨ wt512 A = 28 := by omega
      rcases hcase with h|h|h <;> rw [h] at hupper <;> omega

-- ============================================================================
-- 5. Target Contractions, Universal Total Isotropy & Rank-6 Dual Witnesses
-- ============================================================================

def contract1 (u : Nat) (q r : Fin 9) : Bool :=
  (List.finRange 9).foldl (fun acc p => xor acc (bit9 u p && target p q r)) false

def contract2 (u w : Nat) (r : Fin 9) : Bool :=
  (List.finRange 9).foldl (fun acc q => xor acc (bit9 w q && contract1 u q r)) false

def matVec (u x : Nat) : Nat :=
  packCol (fun q => (List.finRange 9).foldl (fun acc r => xor acc (contract1 u q r && bit9 x r)) false)

-- Precomputed 9×9 target row masks (verified against `target` by `decide` on 9×9×9!)
def targetRowMask (p q : Fin 9) : Nat := packCol (fun r => target p q r)

def targetMatLit : List (List Nat) :=
[
  [0, 0, 0, 64, 128, 256, 8, 16, 32],
  [0, 0, 0, 128, 256, 192, 32, 40, 16],
  [0, 0, 0, 256, 192, 384, 16, 48, 40],
  [64, 128, 256, 0, 0, 0, 1, 2, 4],
  [128, 256, 192, 0, 0, 0, 4, 5, 2],
  [256, 192, 384, 0, 0, 0, 2, 6, 5],
  [8, 32, 16, 1, 4, 2, 0, 0, 0],
  [16, 40, 48, 2, 5, 6, 0, 0, 0],
  [32, 16, 40, 4, 2, 5, 0, 0, 0]
]

def targetMatTable : List (List Nat) :=
  (List.finRange 9).map (fun p => (List.finRange 9).map (fun q => targetRowMask p q))

theorem targetMatTable_eq_lit : targetMatTable = targetMatLit := by decide

def contract1Rows (u : Nat) : List Nat :=
  let rec go (p : Nat) (tbl : List (List Nat)) (acc : List Nat) : List Nat :=
    match tbl with
    | [] => acc
    | rowsP :: rest =>
      let acc' := if u.testBit p then List.zipWith (· ^^^ ·) acc rowsP else acc
      go (p + 1) rest acc'
  go 0 targetMatLit [0, 0, 0, 0, 0, 0, 0, 0, 0]

def matVecFast (rows : List Nat) (x : Nat) : Nat :=
  packCol (fun q => dot9 (rows.getD q.val 0) x)

-- Packed binary tree of precomputed Rank-6 dual witnesses and totally isotropic kernel bases
-- (verified completely inside Lean's kernel via checkWTree 9 0 witnessTree = true := by decide)
inductive WTree where
  | L (code : Nat)
  | N (l r : WTree)

open WTree in
def wTreeBlk0 : WTree :=
  N (N (N (N (N (N (L 0) (L 619593390484314403337889091)) (N (L 155960884776980609459774787) (L 619295927603670772565370179))) (N (N (L 155351736430768674646222147) (L 309801445305779982428497219)) (N (L 155380079781828056651883843) (L 309815603218730324066788675)))) (N (N (N (L 4956598223912442860646392336) (L 5576189250904294019633209872)) (N (L 3107251041912037405482246672) (L 6823503233865102717102809616))) (N (N (L 6516417167788325752946516496) (L 5266397305726320896188572176)) (N (L 7744714143867000655136121360) (L 4033307127631504507088101904))))) (N (N (N (N (L 4954179190536835256262550032) (L 5269726555631142200574173712)) (N (L 1403572330619277917756547600) (L 8823973233871567020676833808))) (N (N (L 1559821307367502813380174352) (L 4039035367361725303297106448)) (N (L 7595714036598654286082564624) (L 3886724872002387396383957520)))) (N (N (N (L 4954180968345735463159947792) (L 9299680775318196857782886928)) (N (L 8056593347415174226783986192) (L 5573473936384421130511278608))) (N (N (L 5266387870307644166354985488) (L 8989888830140223734338249232)) (N (L 1559849650719402777393979920) (L 6516440761120797811989242384)))))) (N (N (N (N (N (L 2478298526287015270794355216) (L 8054487181114001809490797072)) (N (L 2639094518265990239287206416) (L 3097896089267437239661978128))) (N (N (L 1398127478994607466244170256) (L 9299676071415345462011978256)) (N (L 8833049612974788551375282704) (L 6826228002395919539662971408)))) (N (N (N (L 2478299705714176205355704848) (L 1553488586136054143333655056)) (N (L 1874146705904554349817192976) (L 9292129757517614194388066832))) (N (N (L 8989879394719295746930598416) (L 2788099375515769790576157200)) (N (L 8056617005327013684745560592) (L 4337956434173829761649304080))))) (N (N (N (N (L 2478302069206639449697903120) (L 6826218548386386289306853904)) (N (L 9292115535061045966306501136) (L 4343089683471353010926871056))) (N (N (L 5114365448490825270608486928) (L 8833030705044946321892925968)) (N (L 1398155822345666848249831952) (L 6347493377829374107796857360)))) (N (N (N (L 2478301475454034349031645712) (L 1869622687966124645057782288)) (N (L 6823489011407691163602739728) (L 8056607569872308150376817168))) (N (N (L 7744685800517072669521699344) (L 1559830742788151521613144592)) (N (L 5266416213657294522062168592) (L 2788113533428720132214448656))))))

open WTree in
def wTreeBlk1 : WTree :=
  N (N (N (N (N (N (L 39652768068565466109776769552) (L 39963462004206425807676256784)) (N (L 40272644782572867219107361296) (L 40583338718213826917006848528))) (N (N (L 40118808972026905656626000400) (L 39808115036385945958726513168)) (N (L 40737476760214692136781885968) (L 40426782824573732438882398736)))) (N (N (N (L 42138319553693143692972667408) (L 42449013489334103390872154640)) (N (L 42758196267700544802303259152) (L 43068890203341504500202746384))) (N (N (L 42604360457154583239821898256) (L 42293666521513623541922411024)) (N (L 43223028245342369719977783824) (L 42912334309701410022078296592))))) (N (N (N (N (L 44611781780624674984421503504) (L 44922475716265634682320990736)) (N (L 45231658494632076093752095248) (L 45542352430273035791651582480))) (N (N (L 45077822684086114531270734352) (L 44767128748445154833371247120)) (N (L 45696490472273901011426619920) (L 45385796536632941313527132688)))) (N (N (N (L 47097333265752352567617401360) (L 47408027201393312265516888592)) (N (L 47717209979759753676947993104) (L 48027903915400713374847480336))) (N (N (L 47563374169213792114466632208) (L 47252680233572832416567144976)) (N (L 48182041957401578594622517776) (L 47871348021760618896723030544)))))) (N (N (N (N (N (L 43381095296256982484570616336) (L 43691789231897942182470103568)) (N (L 44000972010264383593901208080) (L 44311665945905343291800695312))) (N (N (L 43847136199718422031419847184) (L 43536442264077462333520359952)) (N (L 44465803987906208511575732752) (L 44155110052265248813676245520)))) (N (N (N (L 40895543811129304901374718480) (L 41206237746770264599274205712)) (N (L 41515420525136706010705310224) (L 41826114460777665708604797456))) (N (N (L 41361584714590744448223949328) (L 41050890778949784750324462096)) (N (L 41980252502778530928379834896) (L 41669558567137571230480347664))))) (N (N (N (N (L 48330437601759274325817700880) (L 48641131537400234023717188112)) (N (L 48950314315766675435148292624) (L 49261008251407635133047779856))) (N (N (L 48796478505220713872666931728) (L 48485784569579754174767444496)) (N (L 49415146293408500352822817296) (L 49104452357767540654923330064)))) (N (N (N (L 45844886116631596742621803024) (L 46155580052272556440521290256)) (N (L 46464762830638997851952394768) (L 46775456766279957549851882000))) (N (N (L 46310927020093036289471033872) (L 46000233084452076591571546640)) (N (L 46929594808280822769626919440) (L 46618900872639863071727432208))))))

open WTree in
def wTreeBlk2 : WTree :=
  N (N (N (N (N (N (L 39633427022893914751923139088) (L 40409255167631603024790827536)) (N (L 39789680685079105572753912336) (L 40253001505446412203960054288))) (N (N (L 39943214264170163477941596688) (L 40718437945998044436221932048)) (N (L 40098863463445546984185016848) (L 40562788746722660929978511888)))) (N (N (N (L 45840052180795420934864646672) (L 46615880325533109207732335120)) (N (L 45996305842980611755695419920) (L 46459626663347918386901561872))) (N (N (L 46149839422071669660883104272) (L 46925063103899550619163439632)) (N (L 46305488621347053167126524432) (L 46769413904624167112920019472))))) (N (N (N (N (L 40883456320375441318569325072) (L 41659284465113129591437013520)) (N (L 41039709982560632139400098320) (L 41503030802927938770606240272))) (N (N (L 41193243561651690044587782672) (L 41968467243479571002868118032)) (N (L 41348892760927073550831202832) (L 41812818044204187496624697872)))) (N (N (N (L 44590022883313894368218460688) (L 45365851028051582641086149136)) (N (L 44746276545499085189049233936) (L 45209597365866391820255375888))) (N (N (L 44899810124590143094236918288) (L 45675033806418024052517253648)) (N (L 45055459323865526600480338448) (L 45519384607142640546273833488)))))) (N (N (N (N (N (L 42111724953103904560070799888) (L 42887553097841592832938488336)) (N (L 42267978615289095380901573136) (L 42731299435656402012107715088))) (N (N (L 42421512194380153286089257488) (L 43196735876208034244369592848)) (N (L 42577161393655536792332677648) (L 43041086676932650738126172688)))) (N (N (N (L 48313514407726952226313482768) (L 49089342552464640499181171216)) (N (L 48469768069912143047144256016) (L 48933088890279449678350397968))) (N (N (L 48623301649003200952331940368) (L 49398525330831081910612275728)) (N (L 48778950848278584458575360528) (L 49242876131555698404368855568))))) (N (N (N (N (L 43356918547306972610018161168) (L 44132746692044660882885849616)) (N (L 43513172209492163430848934416) (L 43976493029859470062055076368))) (N (N (L 43666705788583221336036618768) (L 44441929470411102294316954128)) (N (L 43822354987858604842280038928) (L 44286280271135718788073533968)))) (N (N (N (L 47068320813523884176366121488) (L 47844148958261572449233809936)) (N (L 47224574475709074997196894736) (L 47687895296076381628403036688))) (N (N (L 47378108054800132902384579088) (L 48153331736628013860664914448)) (N (L 47533757254075516408627999248) (L 47997682537352630354421494288))))))

open WTree in
def wTreeBlk3 : WTree :=
  N (N (N (N (N (N (L 39633426434892653355758531088) (L 40253000917445150807795446288)) (N (L 40098862875444285588020408848) (L 40718437357996783040057324048))) (N (N (L 40562788158721399533813903888) (L 39943213676168902081776988688)) (N (L 40409254579630341628626219536) (L 39789680097077844176589304336)))) (N (N (N (L 44590022295312632972053852688) (L 45209596777865130424090767888)) (N (L 45055458735864265204315730448) (L 45675033218416762656352645648))) (N (N (L 45519384019141379150109225488) (L 44899809536588881698072310288)) (N (L 45365850440050321244921541136) (L 44746275957497823792884625936))))) (N (N (N (N (L 43356917959305711213853553168) (L 43976492441858208665890468368)) (N (L 43822354399857343446115430928) (L 44441928882409840898152346128))) (N (N (L 44286279683134457391908925968) (L 43666705200581959939872010768)) (N (L 44132746104043399486721241616) (L 43513171621490902034684326416)))) (N (N (N (L 48313513819725690830148874768) (L 48933088302278188282185789968)) (N (L 48778950260277323062410752528) (L 49398524742829820514447667728))) (N (N (L 49242875543554437008204247568) (L 48623301061001939556167332368)) (N (L 49089341964463379103016563216) (L 48469767481910881650979648016)))))) (N (N (N (N (N (L 47068320225522622780201513488) (L 47687894708075120232238428688)) (N (L 47533756666074255012463391248) (L 48153331148626752464500306448))) (N (N (L 47997681949351368958256886288) (L 47378107466798871506219971088)) (N (L 47844148370260311053069201936) (L 47224573887707813601032286736)))) (N (N (N (L 42111724365102643163906191888) (L 42731298847655140615943107088)) (N (L 42577160805654275396168069648) (L 43196735288206772848204984848))) (N (N (L 43041086088931389341961564688) (L 42421511606378891889924649488)) (N (L 42887552509840331436773880336) (L 42267978027287833984736965136))))) (N (N (N (N (L 45840051592794159538700038672) (L 46459626075346656990736953872)) (N (L 46305488033345791770961916432) (L 46925062515898289222998831632))) (N (N (L 46769413316622905716755411472) (L 46149838834070408264718496272)) (N (L 46615879737531847811567727120) (L 45996305254979350359530811920)))) (N (N (N (L 40883455732374179922404717072) (L 41503030214926677374441632272)) (N (L 41348892172925812154666594832) (L 41968466655478309606703510032))) (N (N (L 41812817456202926100460089872) (L 41193242973650428648423174672)) (N (L 41659283877111868195272405520) (L 41039709394559370743235490320))))))

open WTree in
def wTreeBlk4 : WTree :=
  N (N (N (N (N (N (L 19826384034292866154656707088) (L 20137380201388729509849870864)) (N (L 20445656285390459949399945744) (L 20756047989576515990005756432))) (N (N (L 20291216011934691072331231760) (L 19983242159387864290074833424)) (N (L 20910488263032284867074470416) (L 20601909947575650770230718992)))) (N (N (N (L 22314353371059772996202017296) (L 22625349538155636351395181072)) (N (L 22933625622157366790945255952) (L 23244017326343422831551066640))) (N (N (L 22779185348701597913876541968) (L 22471211496154771131620143632)) (N (L 23398457599799191708619780624) (L 23089879284342557611776029200))))) (N (N (N (N (L 24780562043073616512602616336) (L 25091558210169479867795780112)) (N (L 25399834294171210307345854992) (L 25710225998357266347951665680))) (N (N (L 25245394020715441430277141008) (L 24937420168168614648020742672)) (N (L 25864666271813035225020379664) (L 25556087956356401128176628240)))) (N (N (N (L 27263695676562064837449101840) (L 27574691843657928192642265616)) (N (L 27882967927659658632192340496) (L 28193359631845714672798151184))) (N (N (L 27728527654203889755123626512) (L 27420553801657062972867228176)) (N (L 28347799905301483549866865168) (L 28039221589844849453023113744)))))) (N (N (N (N (N (L 23545039855427465496052904464) (L 23856036022523328851246068240)) (N (L 24164312106525059290796143120) (L 24474703810711115331401953808))) (N (N (L 24009871833069290413727429136) (L 23701897980522463631471030800)) (N (L 24629144084166884208470667792) (L 24320565768710250111626916368)))) (N (N (N (L 21081249035052851238001717776) (L 21392245202148714593194881552)) (N (L 21700521286150445032744956432) (L 22010912990336501073350767120))) (N (N (L 21546081012694676155676242448) (L 21238107160147849373419844112)) (N (L 22165353263792269950419481104) (L 21856774948335635853575729680))))) (N (N (N (N (L 28499217864208215853998813712) (L 28810214031304079209191977488)) (N (L 29118490115305809648742052368) (L 29428881819491865689347863056))) (N (N (L 28964049841850040771673338384) (L 28656075989303213989416940048)) (N (L 29583322092947634566416577040) (L 29274743777491000469572825616)))) (N (N (N (L 26030591340555143079248802320) (L 26341587507651006434441966096)) (N (L 26649863591652736873992040976) (L 26960255295838792914597851664))) (N (N (L 26495423318196967996923326992) (L 26187449465650141214666928656)) (N (L 27114695569294561791666565648) (L 26806117253837927694822814224))))))

open WTree in
def wTreeBlk5 : WTree :=
  N (N (N (N (N (N (L 19826387579528955933050024464) (L 20601913492811740548624036368)) (N (L 19983245704623954068468150800) (L 20445659830626549727793263120))) (N (N (L 20137383746624819288243188240) (L 20910491808268374645467787792)) (N (L 20291219557170780850724549136) (L 20756051534812605768399073808)))) (N (N (N (L 26030594885791232857642119696) (L 26806120799074017473216131600)) (N (L 26187453010886230993060246032) (L 26649867136888826652385358352))) (N (N (L 26341591052887096212835283472) (L 27114699114530651570059883024)) (N (L 26495426863433057775316644368) (L 26960258841074882692991169040))))) (N (N (N (N (L 21081252580288941016395035152) (L 21856778493571725631969047056)) (N (L 21238110705383939151813161488) (L 21700524831386534811138273808))) (N (N (L 21392248747384804371588198928) (L 22165356809028359728812798480)) (N (L 21546084557930765934069559824) (L 22010916535572590851744084496)))) (N (N (N (L 24780565588309706290995933712) (L 25556091501592490906569945616)) (N (L 24937423713404704426414060048) (L 25399837839407300085739172368))) (N (N (L 25091561755405569646189097488) (L 25864669817049125003413697040)) (N (L 25245397565951531208670458384) (L 25710229543593356126344983056)))))) (N (N (N (N (N (L 22314356916295862774595334672) (L 23089882829578647390169346576)) (N (L 22471215041390860910013461008) (L 22933629167393456569338573328))) (N (N (L 22625353083391726129788498448) (L 23398461145035281487013098000)) (N (L 22779188893937687692269859344) (L 23244020871579512609944384016)))) (N (N (N (L 28499221409444305632392131088) (L 29274747322727090247966142992)) (N (L 28656079534539303767810257424) (L 29118493660541899427135369744))) (N (N (L 28810217576540168987585294864) (L 29583325638183724344809894416)) (N (L 28964053387086130550066655760) (L 29428885364727955467741180432))))) (N (N (N (N (L 23545043400663555274446221840) (L 24320569313946339890020233744)) (N (L 23701901525758553409864348176) (L 24164315651761149069189460496))) (N (N (L 23856039567759418629639385616) (L 24629147629402973986863985168)) (N (L 24009875378305380192120746512) (L 24474707355947205109795271184)))) (N (N (N (L 27263699221798154615842419216) (L 28039225135080939231416431120)) (N (L 27420557346893152751260545552) (L 27882971472895748410585657872))) (N (N (L 27574695388894017971035582992) (L 28347803450537573328260182544)) (N (L 27728531199439979533516943888) (L 28193363177081804451191468560))))))

open WTree in
def wTreeBlk6 : WTree :=
  N (N (N (N (N (N (L 19826386991532198136781222416) (L 20910491220271616849198985744)) (N (L 20601912904814982752355234320) (L 20137383158628061491974386192))) (N (N (L 19983245116627196272199348752) (L 20756050946815847972130271760)) (N (L 20445659242629791931524461072) (L 20291218969174023054455747088)))) (N (N (N (L 28499220821447547836123329040) (L 29583325050186966548541092368)) (N (L 29274746734730332451697340944) (L 28810216988543411191316492816))) (N (N (L 28656078946542545971541455376) (L 29428884776731197671472378384)) (N (L 29118493072545141630866567696) (L 28964052799089372753797853712))))) (N (N (N (N (L 26030594297794475061373317648) (L 27114698526533893773791080976)) (N (L 26806120211077259676947329552) (L 26341590464890338416566481424))) (N (N (L 26187452422889473196791443984) (L 26960258253078124896722366992)) (N (L 26649866548892068856116556304) (L 26495426275436299979047842320)))) (N (N (N (L 22314356328299104978326532624) (L 23398460557038523690744295952)) (N (L 23089882241581889593900544528) (L 22625352495394968333519696400))) (N (N (L 22471214453394103113744658960) (L 23244020283582754813675581968)) (N (L 22933628579396698773069771280) (L 22779188305940929896001057296)))))) (N (N (N (N (N (L 21081251992292183220126233104) (L 22165356221031601932543996432)) (N (L 21856777905574967835700245008) (L 21392248159388046575319396880))) (N (N (L 21238110117387181355544359440) (L 22010915947575833055475282448)) (N (L 21700524243389777014869471760) (L 21546083969934008137800757776)))) (N (N (N (L 27263698633801396819573617168) (L 28347802862540815531991380496)) (N (L 28039224547084181435147629072) (L 27574694800897260174766780944))) (N (N (L 27420556758896394954991743504) (L 28193362589085046654922666512)) (N (L 27882970884898990614316855824) (L 27728530611443221737248141840))))) (N (N (N (N (L 24780565000312948494727131664) (L 25864669229052367207144894992)) (N (L 25556090913595733110301143568) (L 25091561167408811849920295440))) (N (N (L 24937423125407946630145258000) (L 25710228955596598330076181008)) (N (L 25399837251410542289470370320) (L 25245396977954773412401656336)))) (N (N (N (L 23545042812666797478177419792) (L 24629147041406216190595183120)) (N (L 24320568725949582093751431696) (L 23856038979762660833370583568))) (N (N (L 23701900937761795613595546128) (L 24474706767950447313526469136)) (N (L 24164315063764391272920658448) (L 24009874790308622395851944464))))))

open WTree in
def wTreeBlk7 : WTree :=
  N (N (N (N (N (N (L 19826385219493991734169580048) (L 20756049174777641569518629392)) (N (L 20910489448233410446587343376) (L 19983243344588989869587706384))) (N (N (L 20601911132776776349743591952) (L 20291217197135816651844104720)) (N (L 20137381386589855089362743824) (L 20445657470591585528912818704)))) (N (N (N (L 27263696861763190416961974800) (L 28193360817046840252311024144)) (N (L 28347801090502609129379738128) (L 27420554986858188552380101136))) (N (N (L 28039222775045975032535986704) (L 27728528839405015334636499472)) (N (L 27574693028859053772155138576) (L 27882969112860784211705213456))))) (N (N (N (N (L 28499219049409341433511686672) (L 29428883004692991268860736016)) (N (L 29583323278148760145929450000) (L 28656077174504339568929813008))) (N (N (L 29274744962692126049085698576) (L 28964051027051166351186211344)) (N (L 28810215216505204788704850448) (L 29118491300506935228254925328)))) (N (N (N (L 21081250220253976817514590736) (L 22010914175537626652863640080)) (N (L 22165354448993395529932354064) (L 21238108345348974952932717072))) (N (N (L 21856776133536761433088602640) (L 21546082197895801735189115408)) (N (L 21392246387349840172707754512) (L 21700522471351570612257829392)))))) (N (N (N (N (N (L 26030592525756268658761675280) (L 26960256481039918494110724624)) (N (L 27114696754495687371179438608) (L 26187450650851266794179801616))) (N (N (L 26806118439039053274335687184) (L 26495424503398093576436199952)) (N (L 26341588692852132013954839056) (L 26649864776853862453504913936)))) (N (N (N (L 23545041040628591075565777424) (L 24474704995912240910914826768)) (N (L 24629145269368009787983540752) (L 23701899165723589210983903760))) (N (N (L 24320566953911375691139789328) (L 24009873018270415993240302096)) (N (L 23856037207724454430758941200) (L 24164313291726184870309016080))))) (N (N (N (N (L 22314354556260898575714890256) (L 23244018511544548411063939600)) (N (L 23398458785000317288132653584) (L 22471212681355896711133016592))) (N (N (L 23089880469543683191288902160) (L 22779186533902723493389414928)) (N (L 22625350723356761930908054032) (L 22933626807358492370458128912)))) (N (N (N (L 24780563228274742092115489296) (L 25710227183558391927464538640)) (N (L 25864667457014160804533252624) (L 24937421353369740227533615632))) (N (N (L 25556089141557526707689501200) (L 25245395205916567009790013968)) (N (L 25091559395370605447308653072) (L 25399835479372335886858727952))))))

def witnessTree : WTree :=
  WTree.N (WTree.N (WTree.N wTreeBlk0 wTreeBlk1) (WTree.N wTreeBlk2 wTreeBlk3))
          (WTree.N (WTree.N wTreeBlk4 wTreeBlk5) (WTree.N wTreeBlk6 wTreeBlk7))

def wLookup : Nat → WTree → Nat → Nat
  | 0, WTree.L c, _ => c
  | k + 1, WTree.N l r, u => if u < 2 ^ k then wLookup k l u else wLookup k r (u - 2 ^ k)
  | _, _, _ => 0

def codeXs (code : Nat) (j : Fin 6) : Nat := 1 <<< ((code >>> (4 * j.val)) &&& 15)
def codeYs (code : Nat) (i : Fin 6) : Nat := (code >>> (24 + 9 * i.val)) &&& 511
def codeW1 (code : Nat) : Nat := (code >>> 78) &&& 511
def codeW2 (code : Nat) : Nat := (code >>> 87) &&& 511

def dualWitness6 (u : Nat) : (Fin 6 → Nat) × (Fin 6 → Nat) :=
  let c := wLookup 9 witnessTree u
  (codeXs c, codeYs c)

def isoBasis (u : Nat) : Nat × Nat :=
  let c := wLookup 9 witnessTree u
  (codeW1 c, codeW2 c)

def checkCode (u code : Nat) : Bool :=
  if u == 0 then true
  else
    let rows := contract1Rows u
    let c0 := matVecFast rows (codeXs code 0)
    let c1 := matVecFast rows (codeXs code 1)
    let c2 := matVecFast rows (codeXs code 2)
    let c3 := matVecFast rows (codeXs code 3)
    let c4 := matVecFast rows (codeXs code 4)
    let c5 := matVecFast rows (codeXs code 5)
    let cols := [c0, c1, c2, c3, c4, c5]
    let dualOK := (List.finRange 6).all (fun i =>
      let yi := codeYs code i
      (List.finRange 6).all (fun j => dot9 yi (cols.getD j.val 0) == (i == j)))
    let w1 := codeW1 code
    let w2 := codeW2 code
    let combosOK := w1 < 512 && w2 < 512 &&
      w1 != 0 && w2 != 0 && (u ^^^ w1) != 0 && (u ^^^ w2) != 0 &&
      (w1 ^^^ w2) != 0 && (u ^^^ w1 ^^^ w2) != 0
    let rw1 := contract1Rows w1
    let rw2 := contract1Rows w2
    let isoOK :=
      matVecFast rows u == 0 && matVecFast rows w1 == 0 && matVecFast rows w2 == 0 &&
      matVecFast rw1 u == 0 && matVecFast rw1 w1 == 0 && matVecFast rw1 w2 == 0 &&
      matVecFast rw2 u == 0 && matVecFast rw2 w1 == 0 && matVecFast rw2 w2 == 0
    dualOK && combosOK && isoOK

def checkWTree : Nat → Nat → WTree → Bool
  | 0, base, WTree.L c => checkCode base c
  | k + 1, base, WTree.N l r => checkWTree k base l && checkWTree k (base + 2 ^ k) r
  | _, _, _ => false

theorem checkWTree_spec (k base : Nat) (t : WTree) (h : checkWTree k base t = true) :
    ∀ x < 2 ^ k, checkCode (base + x) (wLookup k t x) = true := by
  induction k generalizing base t with
  | zero =>
    cases t with
    | L c =>
      intro x hx; have : x = 0 := by omega
      subst this; simpa [checkWTree, wLookup] using h
    | N _ _ => simp [checkWTree] at h
  | succ k ih =>
    cases t with
    | L _ => simp [checkWTree] at h
    | N l r =>
      simp only [checkWTree, Bool.and_eq_true] at h
      intro x hx
      unfold wLookup
      by_cases hlt : x < 2 ^ k
      · simp only [hlt, ↓reduceIte]; exact ih base l h.1 x hlt
      · simp only [hlt, ↓reduceIte]
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        have hr := ih (base + 2 ^ k) r h.2 (x - 2 ^ k) (by omega)
        have heq : base + 2 ^ k + (x - 2 ^ k) = base + x := by omega
        rwa [heq] at hr

/-- Fast bit-parallel 9-bit parity for kernel evaluation (10x fewer reductions than 18 testBits!). -/
def fastDot9 (u v : Nat) : Bool :=
  let x := (u &&& v) &&& 511
  let x0 := x ^^^ (x >>> 8)
  let x1 := x0 ^^^ (x0 >>> 4)
  let x2 := x1 ^^^ (x1 >>> 2)
  let x3 := x2 ^^^ (x2 >>> 1)
  (x3 &&& 1) == 1

def parity9Test (x : Nat) : Bool :=
  xor (xor (xor (xor (x.testBit 0) (x.testBit 1)) (xor (x.testBit 2) (x.testBit 3)))
           (xor (xor (x.testBit 4) (x.testBit 5)) (xor (x.testBit 6) (x.testBit 7))))
      (x.testBit 8)

theorem fastParity9_eq : allTree 9 (fun x =>
    let x0 := x ^^^ (x >>> 8)
    let x1 := x0 ^^^ (x0 >>> 4)
    let x2 := x1 ^^^ (x1 >>> 2)
    let x3 := x2 ^^^ (x2 >>> 1)
    (((x3 &&& 1) == 1) == parity9Test x)) = true := by decide

theorem fastDot9_eq_dot9 (u v : Nat) : fastDot9 u v = dot9 u v := by
  have hlt : (u &&& v) &&& 511 < 512 := by
    have : (u &&& v) &&& 511 = (u &&& v) % 512 := Nat.and_two_pow_sub_one_eq_mod (u &&& v) 9
    rw [this]; exact Nat.mod_lt _ (by decide)
  have heq := beq_iff_eq.mp ((allTree_iff 9 _).mp fastParity9_eq ((u &&& v) &&& 511) hlt)
  change _ = dot9 u v
  rw [show fastDot9 u v = parity9Test ((u &&& v) &&& 511) from heq]
  unfold parity9Test dot9
  have htb : ∀ i < 9, ((u &&& v) &&& 511).testBit i = (u.testBit i && v.testBit i) := by
    intro i hi
    rw [Nat.testBit_and, Nat.testBit_and]
    have h511 : (511 : Nat).testBit i = true := by
      match i, hi with
      | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ => rfl
    rw [h511, Bool.and_true]
  rw [htb 0 (by decide), htb 1 (by decide), htb 2 (by decide), htb 3 (by decide),
      htb 4 (by decide), htb 5 (by decide), htb 6 (by decide), htb 7 (by decide), htb 8 (by decide)]

def matVecFast2 (rows : List Nat) (x : Nat) : Nat :=
  match rows with
  | [r0, r1, r2, r3, r4, r5, r6, r7, r8] =>
    (if fastDot9 r0 x then 1 else 0) + (if fastDot9 r1 x then 2 else 0) +
    (if fastDot9 r2 x then 4 else 0) + (if fastDot9 r3 x then 8 else 0) +
    (if fastDot9 r4 x then 16 else 0) + (if fastDot9 r5 x then 32 else 0) +
    (if fastDot9 r6 x then 64 else 0) + (if fastDot9 r7 x then 128 else 0) +
    (if fastDot9 r8 x then 256 else 0)
  | _ => 0

def checkCodeFast (u code : Nat) : Bool :=
  if u == 0 then true
  else
    let rows := contract1Rows u
    let c0 := matVecFast2 rows (codeXs code 0)
    let c1 := matVecFast2 rows (codeXs code 1)
    let c2 := matVecFast2 rows (codeXs code 2)
    let c3 := matVecFast2 rows (codeXs code 3)
    let c4 := matVecFast2 rows (codeXs code 4)
    let c5 := matVecFast2 rows (codeXs code 5)
    let checkRow (yi : Nat) (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
      fastDot9 yi c0 == b0 && fastDot9 yi c1 == b1 && fastDot9 yi c2 == b2 &&
      fastDot9 yi c3 == b3 && fastDot9 yi c4 == b4 && fastDot9 yi c5 == b5
    let dualOK :=
      checkRow (codeYs code 0) true false false false false false &&
      checkRow (codeYs code 1) false true false false false false &&
      checkRow (codeYs code 2) false false true false false false &&
      checkRow (codeYs code 3) false false false true false false &&
      checkRow (codeYs code 4) false false false false true false &&
      checkRow (codeYs code 5) false false false false false true
    let w1 := codeW1 code
    let w2 := codeW2 code
    let combosOK := w1 < 512 && w2 < 512 &&
      w1 != 0 && w2 != 0 && (u ^^^ w1) != 0 && (u ^^^ w2) != 0 &&
      (w1 ^^^ w2) != 0 && (u ^^^ w1 ^^^ w2) != 0
    let rw1 := contract1Rows w1
    let rw2 := contract1Rows w2
    let isoOK :=
      matVecFast2 rows u == 0 && matVecFast2 rows w1 == 0 && matVecFast2 rows w2 == 0 &&
      matVecFast2 rw1 u == 0 && matVecFast2 rw1 w1 == 0 && matVecFast2 rw1 w2 == 0 &&
      matVecFast2 rw2 u == 0 && matVecFast2 rw2 w1 == 0 && matVecFast2 rw2 w2 == 0
    dualOK && combosOK && isoOK

def checkWTreeFast : Nat → Nat → WTree → Bool
  | 0, base, WTree.L c => checkCodeFast base c
  | k + 1, base, WTree.N l r => checkWTreeFast k base l && checkWTreeFast k (base + 2 ^ k) r
  | _, _, _ => false

theorem checkCodeFast_eq (u code : Nat) : checkCodeFast u code = checkCode u code := by
  have htbl : ∀ row ∈ targetMatLit, row.length = 9 := by decide
  have hlen_rows : ∀ v : Nat, (contract1Rows v).length = 9 := by
    intro v
    have hgo : ∀ (p : Nat) (tbl : List (List Nat)) (acc : List Nat),
        (∀ r ∈ tbl, r.length = 9) → acc.length = 9 → (contract1Rows.go v p tbl acc).length = 9 := by
      intro p tbl; induction tbl generalizing p with
      | nil => intro acc _ ha; exact ha
      | cons r rs ih =>
        intro acc hr ha; unfold contract1Rows.go
        apply ih (p + 1) _ (fun x hx => hr x (List.Mem.tail _ hx))
        split
        · rw [List.length_zipWith, ha, hr r (List.Mem.head _)]; rfl
        · exact ha
    exact hgo 0 targetMatLit [0,0,0,0,0,0,0,0,0] htbl rfl
  have hmv : ∀ (v x : Nat), matVecFast2 (contract1Rows v) x = matVecFast (contract1Rows v) x := by
    intro v x
    have hl := hlen_rows v
    generalize contract1Rows v = rs at hl
    match rs, hl with
    | [r0, r1, r2, r3, r4, r5, r6, r7, r8], _ =>
      unfold matVecFast2 matVecFast packCol
      simp only [fastDot9_eq_dot9]
      rfl
  unfold checkCodeFast checkCode
  split
  · rfl
  · simp only [hmv, fastDot9_eq_dot9]
    have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [hfr6]
    simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD, Bool.and_assoc]
    rfl

theorem checkWTreeFast_eq (k base : Nat) (t : WTree) :
    checkWTreeFast k base t = checkWTree k base t := by
  induction k generalizing base t with
  | zero => cases t with | L c => exact checkCodeFast_eq base c | N _ _ => rfl
  | succ k ih =>
    cases t with
    | L _ => rfl
    | N l r => simp only [checkWTreeFast, checkWTree, ih]

theorem all_dir_blk0 : checkWTreeFast 6 0 wTreeBlk0 = true := by decide
theorem all_dir_blk1 : checkWTreeFast 6 64 wTreeBlk1 = true := by decide
theorem all_dir_blk2 : checkWTreeFast 6 128 wTreeBlk2 = true := by decide
theorem all_dir_blk3 : checkWTreeFast 6 192 wTreeBlk3 = true := by decide
theorem all_dir_blk4 : checkWTreeFast 6 256 wTreeBlk4 = true := by decide
theorem all_dir_blk5 : checkWTreeFast 6 320 wTreeBlk5 = true := by decide
theorem all_dir_blk6 : checkWTreeFast 6 384 wTreeBlk6 = true := by decide
theorem all_dir_blk7 : checkWTreeFast 6 448 wTreeBlk7 = true := by decide

/-- Kernel-checked verification on ALL 511 nonzero directions (8 blocks of 64, pure decide!). -/
theorem all_directions_verified : checkWTree 9 0 witnessTree = true := by
  rw [← checkWTreeFast_eq]
  change (checkWTreeFast 6 0 wTreeBlk0 && checkWTreeFast 6 64 wTreeBlk1 &&
          (checkWTreeFast 6 128 wTreeBlk2 && checkWTreeFast 6 192 wTreeBlk3) &&
          (checkWTreeFast 6 256 wTreeBlk4 && checkWTreeFast 6 320 wTreeBlk5 &&
           (checkWTreeFast 6 384 wTreeBlk6 && checkWTreeFast 6 448 wTreeBlk7))) = true
  rw [all_dir_blk0, all_dir_blk1, all_dir_blk2, all_dir_blk3,
      all_dir_blk4, all_dir_blk5, all_dir_blk6, all_dir_blk7]
  rfl

-- Zero-split algebraic link: `contract1Rows u` has bit `r` of row `q` equal to `contract1 u q r` (0.01s!)
theorem zipWith_xor_getD (a b : List Nat) (q : Nat) (ha : q < a.length) (hb : q < b.length) :
    (List.zipWith (· ^^^ ·) a b).getD q 0 = a.getD q 0 ^^^ b.getD q 0 := by
  induction a generalizing b q with
  | nil => simp at ha
  | cons x xs ih =>
    cases b with
    | nil => simp at hb
    | cons y ys =>
      cases q with
      | zero => rfl
      | succ q' =>
        simp only [List.zipWith_cons_cons, List.getD, List.getElem?_cons_succ]
        exact ih ys q' (by simp at ha; omega) (by simp at hb; omega)

theorem zipWith_xor_length (a b : List Nat) (ha : a.length = 9) (hb : b.length = 9) :
    (List.zipWith (· ^^^ ·) a b).length = 9 := by
  rw [List.length_zipWith, ha, hb]; rfl

theorem contract1Rows_go_spec (u : Nat) (p : Nat) (tbl : List (List Nat)) (acc : List Nat)
    (htbl : ∀ row ∈ tbl, row.length = 9) (hacc : acc.length = 9) :
    (contract1Rows.go u p tbl acc).length = 9 ∧
    ∀ q : Fin 9, (contract1Rows.go u p tbl acc).getD q.val 0 =
      acc.getD q.val 0 ^^^
      (tbl.zipIdx p).foldl (fun a (row, idx) => a ^^^ (if u.testBit idx then row.getD q.val 0 else 0)) 0 := by
  induction tbl generalizing p acc with
  | nil =>
    refine ⟨hacc, fun q => by simp [contract1Rows.go]⟩
  | cons rowsP rest ih =>
    have hrlen : rowsP.length = 9 := htbl rowsP (List.Mem.head _)
    have hrest : ∀ row ∈ rest, row.length = 9 := fun r hr => htbl r (List.Mem.tail _ hr)
    let acc' := if u.testBit p then List.zipWith (· ^^^ ·) acc rowsP else acc
    have hacc' : acc'.length = 9 := by
      dsimp only [acc']; split
      · exact zipWith_xor_length acc rowsP hacc hrlen
      · exact hacc
    have hstep := ih (p + 1) acc' hrest hacc'
    refine ⟨hstep.1, fun q => ?_⟩
    unfold contract1Rows.go
    rw [hstep.2 q]
    have hzip : ((rowsP :: rest).zipIdx p) = (rowsP, p) :: rest.zipIdx (p + 1) := rfl
    rw [hzip, foldl_nat_xor_cons]
    have hget : acc'.getD q.val 0 = acc.getD q.val 0 ^^^ (if u.testBit p then rowsP.getD q.val 0 else 0) := by
      dsimp only [acc']; split
      · exact zipWith_xor_getD acc rowsP q.val (by omega) (by omega)
      · simp
    rw [hget, Nat.xor_assoc]

theorem bit9_contract1Rows (u : Nat) (q r : Fin 9) :
    bit9 ((contract1Rows u).getD q.val 0) r = contract1 u q r := by
  have htbl : ∀ row ∈ targetMatTable, row.length = 9 := by decide
  have hspec := (contract1Rows_go_spec u 0 targetMatTable [0,0,0,0,0,0,0,0,0] htbl rfl).2 q
  have h0 : ([0,0,0,0,0,0,0,0,0] : List Nat).getD q.val 0 = 0 := by
    match q with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ => rfl
  unfold contract1Rows
  rw [← targetMatTable_eq_lit, hspec, h0, Nat.zero_xor, bit9_foldl_xor]
  have hlist : targetMatTable.zipIdx 0 =
      (List.finRange 9).map (fun p => ((List.finRange 9).map (fun q' => targetRowMask p q'), p.val)) := by
    decide
  rw [hlist, List.foldl_map]
  unfold contract1
  apply foldl_bool_xor_ext; intro p _
  have hget : ((List.finRange 9).map (fun q' => targetRowMask p q')).getD q.val 0 = targetRowMask p q := by
    have hfr : List.finRange 9 = [0,1,2,3,4,5,6,7,8] := by decide
    rw [hfr]
    match q with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ => rfl
  rw [hget]
  cases hup : u.testBit p.val
  · simp [bit9, hup]
  · simp only [bit9, hup, Bool.true_and, ↓reduceIte, targetRowMask]
    exact bit9_packCol (fun r => target p q r) r

theorem matVecFast_eq_matVec (u x : Nat) :
    matVecFast (contract1Rows u) x = matVec u x := by
  unfold matVecFast matVec
  congr 1; funext q
  rw [dot9_eq_foldl]
  apply foldl_bool_xor_ext; intro r _
  rw [bit9_contract1Rows]


-- ============================================================================
-- 6. Moment Identities, Pigeonhole Rank Bound & Spanning Formulas
-- ============================================================================

theorem target_diag (p q : Fin 9) : target p q q = false := by revert p q; decide
theorem target_symm23 (p q r : Fin 9) : target p q r = target p r q := by revert p q r; decide

theorem contract1_symm (u : Nat) (q r : Fin 9) : contract1 u q r = contract1 u r q := by
  unfold contract1
  apply foldl_bool_xor_ext; intro p _; rw [target_symm23]

theorem contract1_diag (u : Nat) (q : Fin 9) : contract1 u q q = false := by
  unfold contract1
  have hz : ∀ l : List (Fin 9), l.foldl (fun acc _ => xor acc false) false = false := by
    intro l; induction l with | nil => rfl | cons _ xs ih => rw [foldl_bool_xor_cons, Bool.false_xor, ih]
  rw [foldl_bool_xor_ext _ _ (fun _ => false) (fun p _ => by rw [target_diag, Bool.and_false]), hz]

theorem foldl_bool_xor_false {α : Type} (l : List α) :
    l.foldl (fun acc _ => xor acc false) false = false := by
  induction l with | nil => rfl | cons _ xs ih => rw [foldl_bool_xor_cons, Bool.false_xor, ih]

theorem foldl_bool_xor_and_left {α : Type} (l : List α) (c : Bool) (f : α → Bool) :
    l.foldl (fun acc x => xor acc (c && f x)) false =
    (c && l.foldl (fun acc x => xor acc (f x)) false) := by
  cases c
  · simp only [Bool.false_and, foldl_bool_xor_false]
  · simp only [Bool.true_and]

section Moments
variable (A : Nat → Bool) (hmatch : ∀ p q r : Fin 9, sigA A p q r = target p q r)

include hmatch in
theorem A_linear_zero (p : Fin 9) : xorTree 9 (fun v => A v && bit9 v p) = false := by
  have h := hmatch p p p
  rw [target_diag] at h
  unfold sigA at h
  rw [← h]; apply xorTree_ext; intro v _
  cases A v <;> cases bit9 v p <;> rfl

include hmatch in
theorem A_quad_zero (p q : Fin 9) : xorTree 9 (fun v => A v && bit9 v p && bit9 v q) = false := by
  have h := hmatch p q q
  rw [target_diag] at h
  unfold sigA at h
  rw [← h]; apply xorTree_ext; intro v _
  cases A v <;> cases bit9 v p <;> cases bit9 v q <;> rfl

include hmatch in
theorem A_dot1_zero (u : Nat) : xorTree 9 (fun v => A v && dot9 u v) = false := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc p => xor acc (bit9 u p && (A v && bit9 v p))) false) := by
    apply xorTree_ext; intro v _
    rw [dot9_eq_foldl, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro p _
    cases A v <;> cases bit9 u p <;> cases bit9 v p <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  rw [foldl_bool_xor_ext _ _ (fun _ => false) (fun p _ => by
    rw [xorTree_and_const, A_linear_zero A hmatch p, Bool.and_false]), foldl_bool_xor_false]

include hmatch in
theorem A_halves_even (u : Nat) : countHalf A u true % 2 = 0 := by
  have hm := xorTree_mod2 9 (fun v => A v && dot9 u v)
  have hcount : countHalf A u true = sumTreeNat 9 (fun v => if A v && dot9 u v then 1 else 0) := by
    unfold countHalf; apply sumTreeNat_ext; intro v _; cases A v <;> cases dot9 u v <;> rfl
  rw [← hcount, A_dot1_zero A hmatch u] at hm
  have : ¬ (countHalf A u true % 2 = 1) := fun h => by simp [h] at hm
  omega

include hmatch in
theorem A_dot1_bit_zero (u : Nat) (q : Fin 9) :
    xorTree 9 (fun v => A v && dot9 u v && bit9 v q) = false := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v && bit9 v q) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc p => xor acc (bit9 u p && (A v && bit9 v p && bit9 v q))) false) := by
    apply xorTree_ext; intro v _
    have hpull : (A v && dot9 u v && bit9 v q) = ((A v && bit9 v q) && dot9 u v) := by
      cases A v <;> cases dot9 u v <;> cases bit9 v q <;> rfl
    rw [hpull, dot9_eq_foldl, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro p _
    cases A v <;> cases bit9 u p <;> cases bit9 v p <;> cases bit9 v q <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  rw [foldl_bool_xor_ext _ _ (fun _ => false) (fun p _ => by
    rw [xorTree_and_const, A_quad_zero A hmatch p q, Bool.and_false]), foldl_bool_xor_false]

include hmatch in
theorem A_dot2_zero (u w : Nat) :
    xorTree 9 (fun v => A v && dot9 u v && dot9 w v) = false := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v && dot9 w v) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc q => xor acc (bit9 w q && (A v && dot9 u v && bit9 v q))) false) := by
    apply xorTree_ext; intro v _
    rw [dot9_eq_foldl w v, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro q _
    cases A v <;> cases dot9 u v <;> cases bit9 w q <;> cases bit9 v q <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  rw [foldl_bool_xor_ext _ _ (fun _ => false) (fun q _ => by
    rw [xorTree_and_const, A_dot1_bit_zero A hmatch u q, Bool.and_false]), foldl_bool_xor_false]

include hmatch in
theorem A_dot1_bit2 (u : Nat) (q r : Fin 9) :
    xorTree 9 (fun v => A v && dot9 u v && bit9 v q && bit9 v r) = contract1 u q r := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v && bit9 v q && bit9 v r) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc p => xor acc (bit9 u p && (A v && bit9 v p && bit9 v q && bit9 v r))) false) := by
    apply xorTree_ext; intro v _
    have hpull : (A v && dot9 u v && bit9 v q && bit9 v r) = ((A v && bit9 v q && bit9 v r) && dot9 u v) := by
      cases A v <;> cases dot9 u v <;> cases bit9 v q <;> cases bit9 v r <;> rfl
    rw [hpull, dot9_eq_foldl, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro p _
    cases A v <;> cases bit9 u p <;> cases bit9 v p <;> cases bit9 v q <;> cases bit9 v r <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  unfold contract1
  apply foldl_bool_xor_ext; intro p _
  rw [xorTree_and_const]
  exact congrArg (bit9 u p && ·) (hmatch p q r)

include hmatch in
theorem A_dot2_bit (u w : Nat) (r : Fin 9) :
    xorTree 9 (fun v => A v && dot9 u v && dot9 w v && bit9 v r) = contract2 u w r := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v && dot9 w v && bit9 v r) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc q => xor acc (bit9 w q && (A v && dot9 u v && bit9 v q && bit9 v r))) false) := by
    apply xorTree_ext; intro v _
    have hpull : (A v && dot9 u v && dot9 w v && bit9 v r) = ((A v && dot9 u v && bit9 v r) && dot9 w v) := by
      cases A v <;> cases dot9 u v <;> cases dot9 w v <;> cases bit9 v r <;> rfl
    rw [hpull, dot9_eq_foldl w v, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro q _
    cases A v <;> cases dot9 u v <;> cases bit9 w q <;> cases bit9 v q <;> cases bit9 v r <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  unfold contract2
  apply foldl_bool_xor_ext; intro q _
  rw [xorTree_and_const, A_dot1_bit2 A hmatch u q r]

include hmatch in
theorem A_dot3 (u w x : Nat) :
    xorTree 9 (fun v => A v && dot9 u v && dot9 w v && dot9 x v) =
    (List.finRange 9).foldl (fun acc r => xor acc (bit9 x r && contract2 u w r)) false := by
  have h1 : xorTree 9 (fun v => A v && dot9 u v && dot9 w v && dot9 x v) =
      xorTree 9 (fun v => (List.finRange 9).foldl (fun acc r => xor acc (bit9 x r && (A v && dot9 u v && dot9 w v && bit9 v r))) false) := by
    apply xorTree_ext; intro v _
    rw [dot9_eq_foldl x v, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro r _
    cases A v <;> cases dot9 u v <;> cases dot9 w v <;> cases bit9 x r <;> cases bit9 v r <;> rfl
  rw [h1, ← foldl_xor_comm_tree]
  apply foldl_bool_xor_ext; intro r _
  rw [xorTree_and_const, A_dot2_bit A hmatch u w r]

end Moments

theorem contract2_of_matVec_zero (u w : Nat) (h : matVec u w = 0) (r : Fin 9) :
    contract2 u w r = false := by
  have hb : bit9 (matVec u w) r = false := by rw [h]; simp [bit9]
  unfold matVec at hb
  rw [bit9_packCol] at hb
  rw [← hb]
  unfold contract2
  apply foldl_bool_xor_ext; intro q _
  rw [contract1_symm u q r, Bool.and_comm]

theorem dot9_matVec_symm (u x y : Nat) : dot9 y (matVec u x) = dot9 x (matVec u y) := by
  rw [dot9_eq_foldl, dot9_eq_foldl]
  have h1 : ∀ a b : Nat,
      (List.finRange 9).foldl (fun acc q => xor acc (bit9 a q && bit9 (matVec u b) q)) false =
      (List.finRange 9).foldl (fun acc q => xor acc ((List.finRange 9).foldl (fun acc2 r =>
        xor acc2 (bit9 a q && contract1 u q r && bit9 b r)) false)) false := by
    intro a b; apply foldl_bool_xor_ext; intro q _
    unfold matVec; rw [bit9_packCol, ← foldl_bool_xor_and_left]
    apply foldl_bool_xor_ext; intro r _; simp [Bool.and_assoc]
  rw [h1 y x, h1 x y]
  have hcomm : ∀ (l1 l2 : List (Fin 9)) (f : Fin 9 → Fin 9 → Bool),
      l1.foldl (fun acc q => xor acc (l2.foldl (fun acc2 r => xor acc2 (f q r)) false)) false =
      l2.foldl (fun acc r => xor acc (l1.foldl (fun acc2 q => xor acc2 (f q r)) false)) false := by
    intro l1 l2 f
    induction l1 with
    | nil => exact (foldl_bool_xor_false l2).symm
    | cons q qs ih =>
      rw [foldl_bool_xor_cons, ih, ← foldl_bool_xor_xor]
      apply foldl_bool_xor_ext; intro r _; rw [foldl_bool_xor_cons]
  rw [hcomm]
  apply foldl_bool_xor_ext; intro r _
  apply foldl_bool_xor_ext; intro q _
  rw [contract1_symm u q r]
  cases bit9 y q <;> cases contract1 u r q <;> cases bit9 x r <;> rfl

-- Gram action of a list `S` of vectors `< 512`
def gramList (S : List Nat) (x : Nat) : Nat :=
  S.foldl (fun acc v => acc ^^^ (if dot9 v x then v else 0)) 0

theorem foldl_nat_xor_lt_512 {α : Type} (l : List α) (f : α → Nat) (h : ∀ x ∈ l, f x < 512) :
    l.foldl (fun acc x => acc ^^^ f x) 0 < 512 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_nat_xor_cons]
    exact Nat.xor_lt_two_pow (n := 9) (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem gramList_lt_512 (S : List Nat) (hS : ∀ v ∈ S, v < 512) (x : Nat) : gramList S x < 512 := by
  unfold gramList
  apply foldl_nat_xor_lt_512; intro v hv
  cases dot9 v x <;> simp [hS v hv]

theorem gramList_append (S1 S2 : List Nat) (x : Nat) :
    gramList (S1 ++ S2) x = gramList S1 x ^^^ gramList S2 x := by
  unfold gramList; exact foldl_nat_xor_append S1 S2 _

theorem gramList_half_eq_matVec (A : Nat → Bool) (hmatch : ∀ p q r : Fin 9, sigA A p q r = target p q r)
    (u : Nat) (b : Bool) (x : Nat) :
    gramList (filterTree 9 (fun v => A v && (dot9 u v == b))) x = matVec u x := by
  let H := filterTree 9 (fun v => A v && (dot9 u v == b))
  have hlt1 : gramList H x < 512 := gramList_lt_512 H (fun v hv => ((filterTree_mem 9 _ v).mp hv).1) x
  have hlt2 : matVec u x < 512 := packCol_lt _
  apply nat_eq_of_bit9_eq _ _ hlt1 hlt2
  intro q
  unfold gramList H
  rw [bit9_filterTree_xor]
  have h1 : xorTree 9 (fun v => (A v && (dot9 u v == b)) && bit9 (if dot9 v x then v else 0) q) =
      xorTree 9 (fun v => xor (A v && dot9 u v && dot9 x v && bit9 v q)
                              (!b && (A v && dot9 x v && bit9 v q))) := by
    apply xorTree_ext; intro v _
    rw [dot9_comm v x]
    cases A v <;> cases dot9 u v <;> cases b <;> cases dot9 x v <;> simp [bit9]
  rw [h1, xorTree_xor, xorTree_and_const, A_dot1_bit_zero A hmatch x q, Bool.and_false, Bool.xor_false]
  -- Expand dot9 x v to match matVec u x!
  have h2 : xorTree 9 (fun v => A v && dot9 u v && dot9 x v && bit9 v q) =
      (List.finRange 9).foldl (fun acc r => xor acc (bit9 x r && contract1 u q r)) false := by
    rw [A_dot2_bit A hmatch u x q]
    unfold contract2
    apply foldl_bool_xor_ext; intro r _
    rw [contract1_symm u r q]
  rw [h2]
  unfold matVec; rw [bit9_packCol]
  apply foldl_bool_xor_ext; intro r _; exact Bool.and_comm _ _

theorem half_xorSum_zero (A : Nat → Bool) (hmatch : ∀ p q r : Fin 9, sigA A p q r = target p q r)
    (u : Nat) (b : Bool) :
    (filterTree 9 (fun v => A v && (dot9 u v == b))).foldl (· ^^^ ·) 0 = 0 := by
  let H := filterTree 9 (fun v => A v && (dot9 u v == b))
  have hlt : H.foldl (· ^^^ ·) 0 < 512 :=
    foldl_nat_xor_lt_512 H id (fun v hv => ((filterTree_mem 9 _ v).mp hv).1)
  apply nat_eq_of_bit9_eq _ _ hlt (by decide)
  intro r
  have hr := bit9_filterTree_xor 9 (fun v => A v && (dot9 u v == b)) (fun v => v) r
  change bit9 (H.foldl (fun acc v => acc ^^^ v) 0) r = bit9 0 r
  rw [hr]
  have h1 : xorTree 9 (fun v => (A v && (dot9 u v == b)) && bit9 v r) =
      xorTree 9 (fun v => xor (A v && dot9 u v && bit9 v r) (!b && (A v && bit9 v r))) := by
    apply xorTree_ext; intro v _
    cases A v <;> cases dot9 u v <;> cases b <;> cases bit9 v r <;> rfl
  rw [h1, xorTree_xor, A_dot1_bit_zero A hmatch u r, xorTree_and_const, A_linear_zero A hmatch r]
  simp [bit9]

-- Pigeonhole Principle on Nat (15 lines!)
theorem pigeonhole_nat (k : Nat) :
    ∀ (n : Nat) (f : Nat → Nat), k < n → (∀ i < n, f i < k) →
    ∃ i < n, ∃ j < n, i ≠ j ∧ f i = f j := by
  induction k with
  | zero =>
    intro n f hn hf
    have := hf 0 (by omega); omega
  | succ k ih =>
    intro n f hn hf
    by_cases hex : ∃ i < n, f i = k
    · rcases hex with ⟨i0, hi0, hfi0⟩
      by_cases hex2 : ∃ j < n, j ≠ i0 ∧ f j = k
      · rcases hex2 with ⟨j0, hj0, hne, hfj0⟩
        exact ⟨i0, hi0, j0, hj0, hne.symm, by omega⟩
      · -- Shift indices around i0 to get g : {0..n-2} → {0..k-1}
        let g : Nat → Nat := fun t => if t < i0 then f t else f (t + 1)
        have hg : ∀ t < n - 1, g t < k := by
          intro t ht
          dsimp only [g]
          by_cases hlt : t < i0
          · simp only [hlt, ↓reduceIte]
            have h1 := hf t (by omega)
            have hne : f t ≠ k := fun heq => hex2 ⟨t, by omega, by omega, heq⟩
            omega
          · simp only [hlt, ↓reduceIte]
            have h1 := hf (t + 1) (by omega)
            have hne : f (t + 1) ≠ k := fun heq => hex2 ⟨t + 1, by omega, by omega, heq⟩
            omega
        rcases ih (n - 1) g (by omega) hg with ⟨t1, ht1, t2, ht2, hne, heq⟩
        let idx1 := if t1 < i0 then t1 else t1 + 1
        let idx2 := if t2 < i0 then t2 else t2 + 1
        refine ⟨idx1, ?_, idx2, ?_, ?_, ?_⟩
        · dsimp only [idx1]; split <;> omega
        · dsimp only [idx2]; split <;> omega
        · dsimp only [idx1, idx2]; split <;> split <;> omega
        · dsimp only [idx1, idx2, g] at heq ⊢
          by_cases h1 : t1 < i0 <;> by_cases h2 : t2 < i0 <;> simp only [h1, h2, ↓reduceIte] at heq ⊢ <;> exact heq
    · -- No element hits k, so f maps directly into {0..k-1}
      have hf' : ∀ i < n, f i < k := by
        intro i hi
        have h1 := hf i hi
        have hne : f i ≠ k := fun heq => hex ⟨i, hi, heq⟩
        omega
      exact ih n f (by omega) hf'

-- Linear combinations over F_2^9 (`linComb`)
def linComb : List Nat → Nat → Nat
  | [], _ => 0
  | v :: vs, c => (if c.testBit 0 then v else 0) ^^^ linComb vs (c >>> 1)

theorem linComb_zero (L : List Nat) : linComb L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [linComb, ih]

theorem linComb_xor (L : List Nat) (a b : Nat) :
    linComb L (a ^^^ b) = linComb L a ^^^ linComb L b := by
  induction L generalizing a b with
  | nil => simp [linComb]
  | cons v vs ih =>
    simp only [linComb, Nat.testBit_xor, Nat.shiftRight_xor_distrib, ih]
    apply Nat.eq_of_testBit_eq; intro i
    have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
      intro p n; cases p <;> simp
    simp only [Nat.testBit_xor, hif]
    have hb : ∀ p q x y z : Bool, ((xor p q && x) ^^ (y ^^ z)) = (((p && x) ^^ y) ^^ ((q && x) ^^ z)) := by decide
    exact hb (a.testBit 0) (b.testBit 0) (v.testBit i) ((linComb vs (a >>> 1)).testBit i) ((linComb vs (b >>> 1)).testBit i)

theorem linComb_append (L1 L2 : List Nat) (c1 c2 : Nat) (hc1 : c1 < 2 ^ L1.length) :
    linComb (L1 ++ L2) (c1 + c2 * 2 ^ L1.length) = linComb L1 c1 ^^^ linComb L2 c2 := by
  induction L1 generalizing c1 with
  | nil =>
    have hc0 : c1 = 0 := by simp at hc1; omega
    subst hc0; simp [linComb]
  | cons v vs ih =>
    simp only [List.cons_append, List.length_cons, linComb]
    have hpow : 2 ^ (vs.length + 1) = 2 ^ vs.length * 2 := by rw [Nat.pow_succ]
    have hbit : (c1 + c2 * 2 ^ (vs.length + 1)).testBit 0 = c1.testBit 0 := by
      rw [testBit_eq_mod2, testBit_eq_mod2, hpow]
      have h1 : c2 * (2 ^ vs.length * 2) = (c2 * 2 ^ vs.length) * 2 := by rw [Nat.mul_assoc]
      have h2 : (c1 + c2 * (2 ^ vs.length * 2)) % 2 = c1 % 2 := by
        rw [h1]; exact Nat.add_mul_mod_self_right c1 (c2 * 2 ^ vs.length) 2
      simp [h2]
    have hdiv : (c1 + c2 * 2 ^ (vs.length + 1)) >>> 1 = (c1 >>> 1) + c2 * 2 ^ vs.length := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, hpow]
      have h1 : c2 * (2 ^ vs.length * 2) = (c2 * 2 ^ vs.length) * 2 := by rw [Nat.mul_assoc]
      rw [h1, Nat.add_mul_div_right _ _ (by decide)]
    have hc1' : c1 >>> 1 < 2 ^ vs.length := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      simp only [List.length_cons] at hc1
      rw [hpow] at hc1; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hbit, hdiv, ih (c1 >>> 1) hc1', Nat.xor_assoc]

/-- Master 15-line Pigeonhole Rank Lemma: 6 dual-independent vectors cannot lie in a `≤ 5`-element span! -/
theorem span_lt6_contradiction (L : List Nat) (hL : L.length ≤ 5) (z y : Fin 6 → Nat)
    (hdual : ∀ i j : Fin 6, dot9 (y i) (z j) = (i == j))
    (hspan : ∀ j : Fin 6, ∃ c < 2 ^ L.length, z j = linComb L c) : False := by
  rcases hspan 0 with ⟨c0, hc0, hz0⟩
  rcases hspan 1 with ⟨c1, hc1, hz1⟩
  rcases hspan 2 with ⟨c2, hc2, hz2⟩
  rcases hspan 3 with ⟨c3, hc3, hz3⟩
  rcases hspan 4 with ⟨c4, hc4, hz4⟩
  rcases hspan 5 with ⟨c5, hc5, hz5⟩
  let phi : Nat → Nat := fun m =>
    (if m.testBit 0 then c0 else 0) ^^^ (if m.testBit 1 then c1 else 0) ^^^
    (if m.testBit 2 then c2 else 0) ^^^ (if m.testBit 3 then c3 else 0) ^^^
    (if m.testBit 4 then c4 else 0) ^^^ (if m.testBit 5 then c5 else 0)
  have hpow32 : 2 ^ L.length ≤ 32 := Nat.pow_le_pow_right (by omega : 0 < 2) hL
  have hphi_lt : ∀ m < 64, phi m < 32 := by
    intro m _
    have hle : ∀ a : Nat, a < 2 ^ L.length → a < 32 := fun a ha => Nat.lt_of_lt_of_le ha hpow32
    have hif : ∀ (b : Bool) (c : Nat), c < 32 → (if b then c else 0) < 32 := by
      intro b c hc; cases b <;> simp [hc]
    exact Nat.xor_lt_two_pow (n := 5)
      (Nat.xor_lt_two_pow (n := 5)
        (Nat.xor_lt_two_pow (n := 5)
          (Nat.xor_lt_two_pow (n := 5)
            (Nat.xor_lt_two_pow (n := 5) (hif _ _ (hle _ hc0)) (hif _ _ (hle _ hc1)))
            (hif _ _ (hle _ hc2)))
          (hif _ _ (hle _ hc3)))
        (hif _ _ (hle _ hc4)))
      (hif _ _ (hle _ hc5))
  rcases pigeonhole_nat 32 64 phi (by decide) hphi_lt with ⟨m1, hm1, m2, hm2, hne, hpeq⟩
  let d := m1 ^^^ m2
  have hd_lt : d < 64 := Nat.xor_lt_two_pow (n := 6) hm1 hm2
  have hd_ne : d ≠ 0 := fun h => hne (eq_of_xor_eq_zero m1 m2 h)
  have hphi_xor : ∀ a b : Nat, phi (a ^^^ b) = phi a ^^^ phi b := by
    intro a b; dsimp only [phi]
    simp only [Nat.testBit_xor]
    have hstep : ∀ (x y : Bool) (c : Nat), (if xor x y then c else 0) = (if x then c else 0) ^^^ (if y then c else 0) := by
      intro x y c; cases x <;> cases y <;> simp
    rw [hstep, hstep, hstep, hstep, hstep, hstep]
    generalize (if a.testBit 0 = true then c0 else 0) = a0
    generalize (if b.testBit 0 = true then c0 else 0) = b0
    generalize (if a.testBit 1 = true then c1 else 0) = a1
    generalize (if b.testBit 1 = true then c1 else 0) = b1
    generalize (if a.testBit 2 = true then c2 else 0) = a2
    generalize (if b.testBit 2 = true then c2 else 0) = b2
    generalize (if a.testBit 3 = true then c3 else 0) = a3
    generalize (if b.testBit 3 = true then c3 else 0) = b3
    generalize (if a.testBit 4 = true then c4 else 0) = a4
    generalize (if b.testBit 4 = true then c4 else 0) = b4
    generalize (if a.testBit 5 = true then c5 else 0) = a5
    generalize (if b.testBit 5 = true then c5 else 0) = b5
    simp only [Nat.xor_assoc]
    ac_rfl
  have hphi_d : phi d = 0 := by rw [hphi_xor, hpeq, Nat.xor_self]
  have hlin_zero :
      (if d.testBit 0 then z 0 else 0) ^^^ (if d.testBit 1 then z 1 else 0) ^^^
      (if d.testBit 2 then z 2 else 0) ^^^ (if d.testBit 3 then z 3 else 0) ^^^
      (if d.testBit 4 then z 4 else 0) ^^^ (if d.testBit 5 then z 5 else 0) = 0 := by
    have hlc : linComb L (phi d) = 0 := by rw [hphi_d, linComb_zero]
    dsimp only [phi] at hlc
    simp only [linComb_xor] at hlc
    have hif : ∀ (b : Bool) (c : Nat), linComb L (if b then c else 0) = if b then linComb L c else 0 := by
      intro b c; cases b <;> simp [linComb_zero]
    rw [hif, hif, hif, hif, hif, hif, ← hz0, ← hz1, ← hz2, ← hz3, ← hz4, ← hz5] at hlc
    exact hlc
  -- Since 0 < d < 64, some bit i0 : Fin 6 of d is true!
  have hex_bit : ∃ i0 : Fin 6, d.testBit i0.val = true := by
    by_cases h0 : d.testBit 0 = true; · exact ⟨0, h0⟩
    by_cases h1 : d.testBit 1 = true; · exact ⟨1, h1⟩
    by_cases h2 : d.testBit 2 = true; · exact ⟨2, h2⟩
    by_cases h3 : d.testBit 3 = true; · exact ⟨3, h3⟩
    by_cases h4 : d.testBit 4 = true; · exact ⟨4, h4⟩
    by_cases h5 : d.testBit 5 = true; · exact ⟨5, h5⟩
    exfalso; apply hd_ne
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 6
    · match k, hk with
      | 0, _ => exact Bool.eq_false_iff.mpr h0
      | 1, _ => exact Bool.eq_false_iff.mpr h1
      | 2, _ => exact Bool.eq_false_iff.mpr h2
      | 3, _ => exact Bool.eq_false_iff.mpr h3
      | 4, _ => exact Bool.eq_false_iff.mpr h4
      | 5, _ => exact Bool.eq_false_iff.mpr h5
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ k)))
  rcases hex_bit with ⟨i0, hi0⟩
  have hdot : dot9 (y i0) 0 = false := dot9_zero_right _
  rw [← hlin_zero] at hdot
  simp only [dot9_xor_right] at hdot
  have hterm : ∀ (k : Nat) (hk : k < 6), dot9 (y i0) (if d.testBit k then z ⟨k, hk⟩ else 0) =
      if i0 == ⟨k, hk⟩ then d.testBit k else false := by
    intro k hk
    cases hdj : d.testBit k
    · simp [dot9_zero_right]
    · simp only [↓reduceIte, hdual i0 ⟨k, hk⟩]
      cases i0 == ⟨k, hk⟩ <;> rfl
  change (dot9 (y i0) (if d.testBit 0 = true then z ⟨0, by decide⟩ else 0) ^^
          dot9 (y i0) (if d.testBit 1 = true then z ⟨1, by decide⟩ else 0) ^^
          dot9 (y i0) (if d.testBit 2 = true then z ⟨2, by decide⟩ else 0) ^^
          dot9 (y i0) (if d.testBit 3 = true then z ⟨3, by decide⟩ else 0) ^^
          dot9 (y i0) (if d.testBit 4 = true then z ⟨4, by decide⟩ else 0) ^^
          dot9 (y i0) (if d.testBit 5 = true then z ⟨5, by decide⟩ else 0)) = false at hdot
  rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide),
      hterm 3 (by decide), hterm 4 (by decide), hterm 5 (by decide)] at hdot
  match i0, hi0, hdot with
  | ⟨0, _⟩, h, hd => simp [h] at hd
  | ⟨1, _⟩, h, hd => simp [h] at hd
  | ⟨2, _⟩, h, hd => simp [h] at hd
  | ⟨3, _⟩, h, hd => simp [h] at hd
  | ⟨4, _⟩, h, hd => simp [h] at hd
  | ⟨5, _⟩, h, hd => simp [h] at hd

-- Helper: any subset XOR-sum of a list `L` is `linComb L c` for some `c < 2 ^ L.length`!
def packBools (L : List Nat) (f : Nat → Bool) : Nat :=
  match L with
  | [] => 0
  | v :: vs => (if f v then 1 else 0) + 2 * packBools vs f

theorem packBools_lt (L : List Nat) (f : Nat → Bool) : packBools L f < 2 ^ L.length := by
  induction L with
  | nil => simp [packBools]
  | cons v vs ih =>
    simp only [packBools, List.length_cons]
    have hp : 2 ^ (vs.length + 1) = 2 * 2 ^ vs.length := by rw [Nat.pow_succ]; omega
    cases f v <;> simp <;> omega

theorem linComb_packBools (L : List Nat) (f : Nat → Bool) :
    linComb L (packBools L f) = L.foldl (fun acc v => acc ^^^ (if f v then v else 0)) 0 := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    rw [foldl_nat_xor_cons]
    simp only [packBools, linComb]
    have hbit : ((if f v then 1 else 0) + 2 * packBools vs f).testBit 0 = f v := by
      rw [testBit_eq_mod2]; cases f v <;> simp <;> omega
    have hshr : ((if f v then 1 else 0) + 2 * packBools vs f) >>> 1 = packBools vs f := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      cases f v <;> simp <;> omega
    simp only [hbit, hshr, ih]

theorem linComb_map_packBools (L : List Nat) (g : Nat → Nat) (f : Nat → Bool) :
    ∃ c < 2 ^ (L.map g).length,
      L.foldl (fun acc v => acc ^^^ (if f v then g v else 0)) 0 = linComb (L.map g) c := by
  induction L with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons v vs ih =>
    rcases ih with ⟨c, hc, heq⟩
    refine ⟨(if f v then 1 else 0) + 2 * c, ?_, ?_⟩
    · simp only [List.map_cons, List.length_cons, List.length_map] at hc ⊢
      have hp : 2 ^ (vs.length + 1) = 2 * 2 ^ vs.length := by rw [Nat.pow_succ]; omega
      cases f v <;> simp <;> omega
    · rw [foldl_nat_xor_cons]
      simp only [List.map_cons, linComb]
      have hbit : ((if f v then 1 else 0) + 2 * c).testBit 0 = f v := by
        rw [testBit_eq_mod2]; cases f v <;> simp <;> omega
      have hshr : ((if f v then 1 else 0) + 2 * c) >>> 1 = c := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        cases f v <;> simp <;> omega
      simp only [hbit, hshr, heq]

-- Zero-Sum Even Fiber Spanning Formula (NO alternating matrix theory needed!)
def spanFiber : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: v2 :: rest => rest.map (fun v => v ^^^ v2)

theorem spanFiber_length (S : List Nat) (hev : S.length % 2 = 0) :
    (spanFiber S).length = if S.length = 0 then 0 else S.length - 2 := by
  match S with
  | [] => rfl
  | [v1] => simp at hev
  | _ :: _ :: rest => simp [spanFiber]

theorem fiber_ne_two (S : List Nat) (hnd : S.Nodup) (hsum : S.foldl (· ^^^ ·) 0 = 0) : S.length ≠ 2 := by
  intro hlen
  match S, hlen with
  | [v1, v2], _ =>
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor] at hsum
    have heq : v1 = v2 := eq_of_xor_eq_zero v1 v2 hsum
    subst heq
    have := (List.nodup_cons.mp hnd).1
    exact this (List.Mem.head _)

theorem gramList_zero_sum_even_span (S : List Nat) (hev : S.length % 2 = 0)
    (hsum : S.foldl (· ^^^ ·) 0 = 0) (x : Nat) :
    ∃ c < 2 ^ (spanFiber S).length, gramList S x = linComb (spanFiber S) c := by
  match S, hev, hsum with
  | [], _, _ => exact ⟨0, by decide, rfl⟩
  | [_], hev, _ => simp at hev
  | v1 :: v2 :: rest, hev, hsum =>
    have hrest_ev : rest.length % 2 = 0 := by simp at hev; omega
    have hrest_sum : rest.foldl (· ^^^ ·) 0 = v1 ^^^ v2 := by
      rw [foldl_nat_xor_cons, foldl_nat_xor_cons] at hsum
      have h1 := congrArg (· ^^^ (v1 ^^^ v2)) hsum
      simp only [Nat.zero_xor] at h1
      rw [← h1]
      have hcancel : ∀ a b r : Nat, r = a ^^^ (b ^^^ r) ^^^ (a ^^^ b) := by
        intro a b r; apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases a.testBit i <;> cases b.testBit i <;> cases r.testBit i <;> rfl
      exact hcancel v1 v2 (rest.foldl (· ^^^ ·) 0)
    -- Expand `rest.foldl (fun acc v => acc ^^^ (if xor (dot9 v x) (dot9 v1 x) then v ^^^ v2 else 0)) 0`
    have hexpand : ∀ (l : List Nat) (b1 : Bool),
        l.foldl (fun acc v => acc ^^^ (if xor (dot9 v x) b1 then v ^^^ v2 else 0)) 0 =
        gramList l x ^^^
        (if dot9 (l.foldl (· ^^^ ·) 0) x then v2 else 0) ^^^
        (if b1 then l.foldl (· ^^^ ·) 0 else 0) ^^^
        (if b1 && (l.length % 2 == 1) then v2 else 0) := by
      intro l b1
      induction l with
      | nil => simp [gramList, dot9_zero_left]
      | cons v vs ih =>
        rw [foldl_nat_xor_cons, ih]
        unfold gramList; rw [foldl_nat_xor_cons, foldl_nat_xor_cons]
        rw [dot9_xor_left]
        have hlen : ((v :: vs).length % 2 == 1) = !(vs.length % 2 == 1) := by
          simp only [List.length_cons]
          have : vs.length % 2 = 0 ∨ vs.length % 2 = 1 := by omega
          rcases this with h | h <;> (have : (vs.length + 1) % 2 = (vs.length % 2 + 1) % 2 := by omega) <;> simp [h, this]
        rw [hlen]
        have hstep : ∀ (a b c d : Bool) (v v2 G R : Nat),
            (if xor a b then v ^^^ v2 else 0) ^^^ (((G ^^^ if c then v2 else 0) ^^^ if b then R else 0) ^^^ if b && d then v2 else 0) =
            ((((if a then v else 0) ^^^ G) ^^^ if xor a c then v2 else 0) ^^^ if b then v ^^^ R else 0) ^^^ if b && !d then v2 else 0 := by
          intro a b c d v v2 G R
          apply Nat.eq_of_testBit_eq; intro i
          have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
            intro p n; cases p <;> simp
          simp only [Nat.testBit_xor, hif]
          have h1 : ∀ a b x1 : Bool, (xor a b && x1) = ((a && x1) ^^ (b && x1)) := by decide
          have h2 : ∀ a b c d x2 : Bool,
              ((xor a b && x2) ^^ ((c && x2) ^^ (b && d && x2))) = ((xor a c && x2) ^^ (b && !d && x2)) := by decide
          have h3 : ∀ b x1 x4 : Bool, (b && xor x1 x4) = ((b && x1) ^^ (b && x4)) := by decide
          rw [h3, h3]
          generalize v.testBit i = x1; generalize v2.testBit i = x2
          generalize G.testBit i = x3; generalize R.testBit i = x4
          have h1' := h1 a b x1; have h2' := h2 a b c d x2
          rw [h1']; clear h1 h2 h3 h1'
          have hcomm_l : ∀ p q r s t u : Bool, (((p ^^ q) ^^ (((r ^^ s) ^^ t) ^^ u)) = ((p ^^ (r ^^ t)) ^^ (q ^^ (s ^^ u)))) := by decide
          rw [hcomm_l, h2']
          have hlast : ∀ A B C D E F : Bool, ((((A ^^ B) ^^ (C ^^ D)) ^^ (E ^^ F)) = ((((A ^^ C) ^^ E) ^^ (B ^^ D)) ^^ F)) := by decide
          exact hlast _ _ _ _ _ _
        exact hstep (dot9 v x) b1 (dot9 (vs.foldl (· ^^^ ·) 0) x) (vs.length % 2 == 1) v v2 _ _
    have hid : rest.foldl (fun acc v => acc ^^^ (if xor (dot9 v x) (dot9 v1 x) then v ^^^ v2 else 0)) 0 =
        gramList (v1 :: v2 :: rest) x := by
      rw [hexpand rest (dot9 v1 x), hrest_sum, dot9_xor_left]
      have hev0 : (rest.length % 2 == 1) = false := by simp; omega
      rw [hev0, Bool.and_false]
      unfold gramList; rw [foldl_nat_xor_cons, foldl_nat_xor_cons]
      have hfin : ∀ (b1 b2 : Bool) (v1 v2 G : Nat),
          (((G ^^^ (if xor b1 b2 then v2 else 0)) ^^^ (if b1 then v1 ^^^ v2 else 0)) ^^^ (if false then v2 else 0)) =
          (if b1 then v1 else 0) ^^^ ((if b2 then v2 else 0) ^^^ G) := by
        intro b1 b2 v1 v2 G
        apply Nat.eq_of_testBit_eq; intro i
        have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
          intro p n; cases p <;> simp
        simp only [Nat.testBit_xor, hif]
        generalize v1.testBit i = x1; generalize v2.testBit i = x2; generalize G.testBit i = x3
        revert b1 b2 x1 x2 x3; decide
      exact hfin (dot9 v1 x) (dot9 v2 x) v1 v2 _
    rcases linComb_map_packBools rest (fun v => v ^^^ v2) (fun v => xor (dot9 v x) (dot9 v1 x)) with ⟨c, hc, heq⟩
    exact ⟨c, hc, by rw [← hid, heq]; rfl⟩

-- Slot-Space Spanning Formula on Small Half `H` (`|H| ≤ 10`)
theorem nodup_extract_one (l : List Nat) (hnd : l.Nodup) (a : Nat) (ha : a ∈ l) :
    (l.filter (· != a)).length + 1 = l.length ∧
    (l.filter (· != a)).Nodup ∧
    (∀ g : Nat → Nat, l.foldl (fun acc v => acc ^^^ g v) 0 =
      g a ^^^ (l.filter (· != a)).foldl (fun acc v => acc ^^^ g v) 0) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hnot : x ∉ xs := hnd'.1
      have hfilt : xs.filter (· != x) = xs := by
        apply List.filter_eq_self.mpr; intro y hy
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        simp [hne]
      refine ⟨?_, ?_, ?_⟩
      · simp [hfilt]
      · simp [hfilt, hnd'.2]
      · intro g; simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfilt]
        rw [foldl_nat_xor_cons]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rcases ih hnd'.2 ha' with ⟨hlen, hndf, hfold⟩
      have hbne : (x != a) = true := bne_iff_ne.mpr hxa
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.filter_cons, hbne, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, hbne, ↓reduceIte, List.nodup_cons]
        refine ⟨fun hm => hnd'.1 (List.mem_filter.mp hm).1, hndf⟩
      · intro g
        simp only [List.filter_cons, hbne, ↓reduceIte]
        rw [foldl_nat_xor_cons, foldl_nat_xor_cons, hfold g]
        ac_rfl

theorem exists_two_of_length_ge_two (l : List Nat) (hnd : l.Nodup) (h : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  match l, hnd, h with
  | a :: b :: _, hnd, _ =>
    have h1 := List.nodup_cons.mp hnd
    have hne : a ≠ b := fun he => h1.1 (he ▸ List.Mem.head _)
    exact ⟨a, List.Mem.head _, b, List.Mem.tail _ (List.Mem.head _), hne⟩

theorem exists_one_of_length_ge_one (l : List Nat) (h : 1 ≤ l.length) : ∃ a ∈ l, True := by
  match l, h with
  | a :: _, _ => exact ⟨a, List.Mem.head _, trivial⟩

theorem dot9_foldl_xor {α : Type} (l : List α) (w : Nat) (f : α → Nat) :
    dot9 w (l.foldl (fun acc x => acc ^^^ f x) 0) =
    l.foldl (fun acc x => xor acc (dot9 w (f x))) false := by
  induction l with
  | nil => simp [dot9_zero_right]
  | cons x xs ih =>
    rw [foldl_nat_xor_cons, foldl_bool_xor_cons, dot9_xor_right, ih]

theorem comb4_xor_step (b0 b1 b2 b3 w1s w2s : Bool) (s T0 T1 T2 T3 : Nat) :
    (((if b0 then (if xor w1s w2s then 0 else s) else 0) ^^^ T0) ^^^
     ((if b1 then (if w1s then s else 0) else 0) ^^^ T1) ^^^
     ((if b2 then (if w2s then s else 0) else 0) ^^^ T2) ^^^
     ((if b3 then s else 0) ^^^ T3)) =
    (if xor (xor b3 (b1 && w1s)) (xor (b2 && w2s) (b0 && !(xor w1s w2s))) then s else 0) ^^^
      (T0 ^^^ T1 ^^^ T2 ^^^ T3) := by
  have hpart : ∀ X0 X1 X2 X3 : Nat,
      (X0 ^^^ T0) ^^^ (X1 ^^^ T1) ^^^ (X2 ^^^ T2) ^^^ (X3 ^^^ T3) =
      (X0 ^^^ X1 ^^^ X2 ^^^ X3) ^^^ (T0 ^^^ T1 ^^^ T2 ^^^ T3) := fun X0 X1 X2 X3 => by ac_rfl
  rw [hpart]; congr 1
  apply Nat.eq_of_testBit_eq; intro i
  have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
    intro p n; cases p <;> simp
  have hif0 : ∀ (p : Bool) (n : Nat), (if p then 0 else n).testBit i = (!p && n.testBit i) := by
    intro p n; cases p <;> simp
  simp only [Nat.testBit_xor, hif, hif0]
  have hcoef : ∀ b0 b1 b2 b3 w1s w2s : Bool,
      ((b0 && !(xor w1s w2s)) ^^ (b1 && w1s) ^^ (b2 && w2s) ^^ b3) =
      xor (xor b3 (b1 && w1s)) (xor (b2 && w2s) (b0 && !(xor w1s w2s))) := by decide
  have hdist : ∀ p0 p1 p2 p3 sx : Bool,
      ((p0 && sx) ^^ (p1 && sx) ^^ (p2 && sx) ^^ (p3 && sx)) = ((p0 ^^ p1 ^^ p2 ^^ p3) && sx) := by decide
  rw [← Bool.and_assoc, ← Bool.and_assoc, ← Bool.and_assoc, hdist, hcoef]

theorem adj_xor_step (as w1s w2s p1 p2 : Bool) (s u10 u01 B : Nat) :
    (if xor (as && w1s) p1 then u10 else 0) ^^^ (if xor (as && w2s) p2 then u01 else 0) ^^^
    ((if as then s else 0) ^^^ B) =
    (if as then (s ^^^ (if w1s then u10 else 0) ^^^ (if w2s then u01 else 0)) else 0) ^^^
    ((if p1 then u10 else 0) ^^^ (if p2 then u01 else 0) ^^^ B) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
    intro p n; cases p <;> simp
  simp only [Nat.testBit_xor, hif]
  have h1 : ∀ a b x : Bool, (xor a b && x) = ((a && x) ^^ (b && x)) := by decide
  have h2 : ∀ a x y z : Bool, (a && (x ^^ y ^^ z)) = ((a && x) ^^ (a && y) ^^ (a && z)) := by decide
  rw [h1, h1, h2, ← Bool.and_assoc, ← Bool.and_assoc]
  have hre : ∀ a b c d e f : Bool, ((((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) = (((e ^^ a) ^^ c) ^^ ((b ^^ d) ^^ f))) := by decide
  exact hre _ _ _ _ _ _

theorem slot_space_has_empty (H : List Nat) (hnd : H.Nodup) (hlen : H.length ≤ 10)
    (w1 w2 : Nat)
    (hsum : H.foldl (· ^^^ ·) 0 = 0)
    (hw1 : gramList H w1 = 0)
    (hw2 : gramList H w2 = 0)
    (hw1_im : ∀ x, dot9 w1 (gramList H x) = false)
    (hw2_im : ∀ x, dot9 w2 (gramList H x) = false)
    (xs ys : Fin 6 → Nat)
    (hdual : ∀ i j : Fin 6, dot9 (ys i) (gramList H (xs j)) = (i == j)) :
    ¬ (∀ d1 d2 : Bool, 2 ≤ (H.filter (fun v => (dot9 w1 v == d1) && (dot9 w2 v == d2))).length) := by
  intro hall
  -- Pick v00 ∈ C_{00}, distinct v10, u10 ∈ C_{10}, distinct v01, u01 ∈ C_{01}
  rcases exists_one_of_length_ge_one _ (Nat.le_trans (by decide) (hall false false)) with ⟨v00, hv00m, _⟩
  have hv00 := List.mem_filter.mp hv00m
  have hv00_H : v00 ∈ H := hv00.1
  have hv00_1 : dot9 w1 v00 = false := by simp at hv00; exact hv00.2.1
  have hv00_2 : dot9 w2 v00 = false := by simp at hv00; exact hv00.2.2

  rcases exists_two_of_length_ge_two _ (hnd.filter _) (hall true false) with ⟨v10, hv10m, u10, hu10m, hne10⟩
  have hv10 := List.mem_filter.mp hv10m; have hu10 := List.mem_filter.mp hu10m
  have hv10_H : v10 ∈ H := hv10.1; have hu10_H : u10 ∈ H := hu10.1
  have hv10_1 : dot9 w1 v10 = true := by simp at hv10; exact hv10.2.1
  have hv10_2 : dot9 w2 v10 = false := by simp at hv10; exact hv10.2.2
  have hu10_1 : dot9 w1 u10 = true := by simp at hu10; exact hu10.2.1
  have hu10_2 : dot9 w2 u10 = false := by simp at hu10; exact hu10.2.2

  rcases exists_two_of_length_ge_two _ (hnd.filter _) (hall false true) with ⟨v01, hv01m, u01, hu01m, hne01⟩
  have hv01 := List.mem_filter.mp hv01m; have hu01 := List.mem_filter.mp hu01m
  have hv01_H : v01 ∈ H := hv01.1; have hu01_H : u01 ∈ H := hu01.1
  have hv01_1 : dot9 w1 v01 = false := by simp at hv01; exact hv01.2.1
  have hv01_2 : dot9 w2 v01 = true := by simp at hv01; exact hv01.2.2
  have hu01_1 : dot9 w1 u01 = false := by simp at hu01; exact hu01.2.1
  have hu01_2 : dot9 w2 u01 = true := by simp at hu01; exact hu01.2.2

  -- Sequentially peel off the 5 pairwise distinct elements using `nodup_extract_one`!
  let H1 := H.filter (· != v00)
  rcases nodup_extract_one H hnd v00 hv00_H with ⟨hl1, hnd1, hf1⟩
  have hv10_1m : v10 ∈ H1 := List.mem_filter.mpr ⟨hv10_H, bne_iff_ne.mpr (fun h => by rw [h, hv00_1] at hv10_1; cases hv10_1)⟩
  let H2 := H1.filter (· != v10)
  rcases nodup_extract_one H1 hnd1 v10 hv10_1m with ⟨hl2, hnd2, hf2⟩
  have hu10_2m : u10 ∈ H2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu10_H, bne_iff_ne.mpr (fun h => by rw [h, hv00_1] at hu10_1; cases hu10_1)⟩, bne_iff_ne.mpr hne10.symm⟩
  let H3 := H2.filter (· != u10)
  rcases nodup_extract_one H2 hnd2 u10 hu10_2m with ⟨hl3, hnd3, hf3⟩
  have hv01_3m : v01 ∈ H3 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hv01_H,
    bne_iff_ne.mpr (fun h => by rw [h, hv00_2] at hv01_2; cases hv01_2)⟩,
    bne_iff_ne.mpr (fun h => by rw [h, hv10_1] at hv01_1; cases hv01_1)⟩,
    bne_iff_ne.mpr (fun h => by rw [h, hu10_1] at hv01_1; cases hv01_1)⟩
  let H4 := H3.filter (· != v01)
  rcases nodup_extract_one H3 hnd3 v01 hv01_3m with ⟨hl4, hnd4, hf4⟩
  have hu01_4m : u01 ∈ H4 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu01_H,
    bne_iff_ne.mpr (fun h => by rw [h, hv00_2] at hu01_2; cases hu01_2)⟩,
    bne_iff_ne.mpr (fun h => by rw [h, hv10_1] at hu01_1; cases hu01_1)⟩,
    bne_iff_ne.mpr (fun h => by rw [h, hu10_1] at hu01_1; cases hu01_1)⟩,
    bne_iff_ne.mpr hne01.symm⟩
  let S' := H4.filter (· != u01)
  rcases nodup_extract_one H4 hnd4 u01 hu01_4m with ⟨hl5, _, hf5⟩

  have hS'_len : S'.length ≤ 5 := by
    have h1 : H1.length + 1 = H.length := hl1
    have h2 : H2.length + 1 = H1.length := hl2
    have h3 : H3.length + 1 = H2.length := hl3
    have h4 : H4.length + 1 = H3.length := hl4
    have h5 : S'.length + 1 = H4.length := hl5
    omega
  have hpeel : ∀ g : Nat → Nat, H.foldl (fun acc v => acc ^^^ g v) 0 =
      g v00 ^^^ g v10 ^^^ g u10 ^^^ g v01 ^^^ g u01 ^^^ S'.foldl (fun acc v => acc ^^^ g v) 0 := by
    intro g; rw [hf1 g, hf2 g, hf3 g, hf4 g, hf5 g]; ac_rfl

  -- Eliminate v10, v01, v00 from `hw1`, `hw2`, `hsum`:
  have heq_v10 : v10 = u10 ^^^ S'.foldl (fun acc s => acc ^^^ if dot9 w1 s then s else 0) 0 := by
    have h := hpeel (fun v => if dot9 v w1 then v else 0)
    have h0 : H.foldl (fun acc v => acc ^^^ if dot9 v w1 then v else 0) 0 = 0 := hw1
    rw [h0] at h
    have hcomm : ∀ s, dot9 s w1 = dot9 w1 s := fun s => dot9_comm s w1
    simp only [hcomm, hv00_1, hv10_1, hu10_1, hv01_1, hu01_1, ↓reduceIte, Bool.false_eq_true, Nat.zero_xor, Nat.xor_zero] at h
    rw [Nat.xor_assoc] at h
    exact eq_of_xor_eq_zero _ _ h.symm
  have heq_v01 : v01 = u01 ^^^ S'.foldl (fun acc s => acc ^^^ if dot9 w2 s then s else 0) 0 := by
    have h := hpeel (fun v => if dot9 v w2 then v else 0)
    have h0 : H.foldl (fun acc v => acc ^^^ if dot9 v w2 then v else 0) 0 = 0 := hw2
    rw [h0] at h
    have hcomm : ∀ s, dot9 s w2 = dot9 w2 s := fun s => dot9_comm s w2
    simp only [hcomm, hv00_2, hv10_2, hu10_2, hv01_2, hu01_2, ↓reduceIte, Bool.false_eq_true, Nat.zero_xor, Nat.xor_zero] at h
    rw [Nat.xor_assoc] at h
    exact eq_of_xor_eq_zero _ _ h.symm
  have heq_v00 : v00 = S'.foldl (fun acc s => acc ^^^ if xor (dot9 w1 s) (dot9 w2 s) then 0 else s) 0 := by
    have h := hpeel (fun v => v)
    have h0 : H.foldl (fun acc v => acc ^^^ v) 0 = 0 := hsum
    rw [h0] at h
    rw [heq_v10, heq_v01] at h
    have hcomb : ∀ l : List Nat,
        l.foldl (fun acc s => acc ^^^ if dot9 w1 s then s else 0) 0 ^^^
        l.foldl (fun acc s => acc ^^^ if dot9 w2 s then s else 0) 0 ^^^
        l.foldl (fun acc s => acc ^^^ s) 0 =
        l.foldl (fun acc s => acc ^^^ if xor (dot9 w1 s) (dot9 w2 s) then 0 else s) 0 := by
      intro l; induction l with
      | nil => simp
      | cons s ss ih =>
        rw [foldl_nat_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, ← ih]
        have hstep_c : ∀ (b1 b2 : Bool) (s A1 A2 A3 : Nat),
            ((if b1 then s else 0) ^^^ A1) ^^^ ((if b2 then s else 0) ^^^ A2) ^^^ (s ^^^ A3) =
            (if xor b1 b2 then 0 else s) ^^^ (A1 ^^^ A2 ^^^ A3) := by
          intro b1 b2 s A1 A2 A3
          apply Nat.eq_of_testBit_eq; intro i
          have hif : ∀ (p : Bool) (n : Nat), (if p then n else 0).testBit i = (p && n.testBit i) := by
            intro p n; cases p <;> simp
          have hif0 : ∀ (p : Bool) (n : Nat), (if p then 0 else n).testBit i = (!p && n.testBit i) := by
            intro p n; cases p <;> simp
          simp only [Nat.testBit_xor, hif, hif0]
          generalize s.testBit i = xs; generalize A1.testBit i = x1
          generalize A2.testBit i = x2; generalize A3.testBit i = x3
          revert b1 b2 xs x1 x2 x3; decide
        exact hstep_c (dot9 w1 s) (dot9 w2 s) s _ _ _
    have hsimp : v00 ^^^ (S'.foldl (fun acc s => acc ^^^ if dot9 w1 s then s else 0) 0 ^^^
        S'.foldl (fun acc s => acc ^^^ if dot9 w2 s then s else 0) 0 ^^^
        S'.foldl (fun acc s => acc ^^^ s) 0) = 0 := by
      have hcancel : ∀ v0 u1 u2 A1 A2 A3 : Nat,
          0 = v0 ^^^ (u1 ^^^ A1) ^^^ u1 ^^^ (u2 ^^^ A2) ^^^ u2 ^^^ A3 → v0 ^^^ (A1 ^^^ A2 ^^^ A3) = 0 := by
        intro v0 u1 u2 A1 A2 A3 heq
        apply Nat.eq_of_testBit_eq; intro i
        have hi := congrArg (fun n => n.testBit i) heq
        simp only [Nat.zero_testBit, Nat.testBit_xor] at hi ⊢
        have hbool : ∀ a b c d e f : Bool, (false = (((((a ^^ (b ^^ d)) ^^ b) ^^ (c ^^ e)) ^^ c) ^^ f)) → ((a ^^ ((d ^^ e) ^^ f)) = false) := by decide
        exact hbool _ _ _ _ _ _ hi
      exact hcancel v00 u10 u01 _ _ _ h
    rw [hcomb S'] at hsimp
    exact eq_of_xor_eq_zero _ _ hsimp

  -- Build the `|S'| ≤ 5` spanning list `L`
  let adj : Nat → Nat := fun s => s ^^^ (if dot9 w1 s then u10 else 0) ^^^ (if dot9 w2 s then u01 else 0)
  let L := S'.map adj
  have hL_len : L.length ≤ 5 := by simp [L, hS'_len]
  apply span_lt6_contradiction L hL_len (fun j => gramList H (xs j)) ys hdual
  intro j
  let x := xs j
  let a : Nat → Bool := fun s =>
    xor (xor (dot9 s x) (dot9 v10 x && dot9 w1 s))
        (xor (dot9 v01 x && dot9 w2 s) (dot9 v00 x && !(xor (dot9 w1 s) (dot9 w2 s))))
  -- Show `gramList H x = S'.foldl (fun acc s => acc ^^^ if a s then adj s else 0) 0`!
  have hgram_eq : gramList H x = S'.foldl (fun acc s => acc ^^^ if a s then adj s else 0) 0 := by
    let y := gramList H x
    have hy_raw : y = (if dot9 v00 x then v00 else 0) ^^^ (if dot9 v10 x then v10 else 0) ^^^
        (if dot9 u10 x then u10 else 0) ^^^ (if dot9 v01 x then v01 else 0) ^^^
        (if dot9 u01 x then u01 else 0) ^^^ S'.foldl (fun acc s => acc ^^^ if dot9 s x then s else 0) 0 :=
      hpeel (fun v => if dot9 v x then v else 0)
    -- Step 1: express y = (if c1 then u10 else 0) ^^^ (if c2 then u01 else 0) ^^^ S'.foldl (fun acc s => acc ^^^ if a s then s else 0) 0
    let c1 : Bool := xor (dot9 u10 x) (dot9 v10 x)
    let c2 : Bool := xor (dot9 u01 x) (dot9 v01 x)
    have hpull_if : ∀ (b : Bool) (l : List Nat) (f : Nat → Nat),
        (if b then l.foldl (fun acc s => acc ^^^ f s) 0 else 0) =
        l.foldl (fun acc s => acc ^^^ if b then f s else 0) 0 := by
      intro b l f; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        induction l with
        | nil => rfl
        | cons _ _ ih => rw [List.foldl_cons, Nat.xor_zero]; exact ih
      · simp
    have hy1 : y = (if c1 then u10 else 0) ^^^ (if c2 then u01 else 0) ^^^
        S'.foldl (fun acc s => acc ^^^ if a s then s else 0) 0 := by
      have hsub_if : ∀ (b : Bool) (p q : Nat), p = q → (if b then p else 0) = (if b then q else 0) :=
        fun _ _ _ h => h ▸ rfl
      rw [hy_raw,
          hsub_if (dot9 v00 x) v00 _ heq_v00,
          hsub_if (dot9 v10 x) v10 _ heq_v10,
          hsub_if (dot9 v01 x) v01 _ heq_v01]
      have hif_xor : ∀ (b : Bool) (p q : Nat), (if b then p ^^^ q else 0) = (if b then p else 0) ^^^ (if b then q else 0) := by
        intro b p q; cases b <;> simp
      rw [hif_xor, hif_xor, hpull_if, hpull_if, hpull_if]
      have hcomb4 : ∀ l : List Nat,
          l.foldl (fun acc s => acc ^^^ if dot9 v00 x then (if xor (dot9 w1 s) (dot9 w2 s) then 0 else s) else 0) 0 ^^^
          l.foldl (fun acc s => acc ^^^ if dot9 v10 x then (if dot9 w1 s then s else 0) else 0) 0 ^^^
          l.foldl (fun acc s => acc ^^^ if dot9 v01 x then (if dot9 w2 s then s else 0) else 0) 0 ^^^
          l.foldl (fun acc s => acc ^^^ if dot9 s x then s else 0) 0 =
          l.foldl (fun acc s => acc ^^^ if a s then s else 0) 0 := by
        intro l; induction l with
        | nil => simp
        | cons s ss ih =>
          rw [foldl_nat_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, ← ih]
          exact comb4_xor_step (dot9 v00 x) (dot9 v10 x) (dot9 v01 x) (dot9 s x) (dot9 w1 s) (dot9 w2 s) s _ _ _ _
      rw [← hcomb4 S']
      dsimp only [c1, c2]
      have hrearr : ∀ (b1 b2 b3 b4 : Bool) (u1 u2 T0 T1 T2 T3 : Nat),
          T0 ^^^ ((if b2 then u1 else 0) ^^^ T1) ^^^ (if b1 then u1 else 0) ^^^
            ((if b4 then u2 else 0) ^^^ T2) ^^^ (if b3 then u2 else 0) ^^^ T3 =
          (if xor b1 b2 then u1 else 0) ^^^ (if xor b3 b4 then u2 else 0) ^^^ (T0 ^^^ T1 ^^^ T2 ^^^ T3) := by
        intro b1 b2 b3 b4 u1 u2 T0 T1 T2 T3
        have hix : ∀ (p q : Bool) (u : Nat), (if p then u else 0) ^^^ (if q then u else 0) = if xor p q then u else 0 := by
          intro p q u; cases p <;> cases q <;> simp
        rw [← hix b1 b2 u1, ← hix b3 b4 u2]; ac_rfl
      exact hrearr (dot9 u10 x) (dot9 v10 x) (dot9 u01 x) (dot9 v01 x) u10 u01 _ _ _ _
    -- Step 2: dot hy1 with w1 and w2 to solve for c1, c2!
    have hc1_eq : c1 = S'.foldl (fun acc s => xor acc (a s && dot9 w1 s)) false := by
      have hd1 := hw1_im x
      change dot9 w1 y = false at hd1
      rw [hy1, dot9_xor_right, dot9_xor_right, dot9_foldl_xor] at hd1
      have h1 : dot9 w1 (if c1 then u10 else 0) = c1 := by cases c1 <;> simp [dot9_zero_right, hu10_1]
      have h2 : dot9 w1 (if c2 then u01 else 0) = false := by cases c2 <;> simp [dot9_zero_right, hu01_1]
      rw [h1, h2, Bool.xor_false] at hd1
      have h3 : S'.foldl (fun acc s => xor acc (dot9 w1 (if a s then s else 0))) false =
          S'.foldl (fun acc s => xor acc (a s && dot9 w1 s)) false := by
        apply foldl_bool_xor_ext; intro s _; cases a s <;> simp [dot9_zero_right]
      rw [h3] at hd1
      have hbx : ∀ p q : Bool, xor p q = false → p = q := by decide
      exact hbx _ _ hd1
    have hc2_eq : c2 = S'.foldl (fun acc s => xor acc (a s && dot9 w2 s)) false := by
      have hd2 := hw2_im x
      change dot9 w2 y = false at hd2
      rw [hy1, dot9_xor_right, dot9_xor_right, dot9_foldl_xor] at hd2
      have h1 : dot9 w2 (if c1 then u10 else 0) = false := by cases c1 <;> simp [dot9_zero_right, hu10_2]
      have h2 : dot9 w2 (if c2 then u01 else 0) = c2 := by cases c2 <;> simp [dot9_zero_right, hu01_2]
      rw [h1, h2, Bool.false_xor] at hd2
      have h3 : S'.foldl (fun acc s => xor acc (dot9 w2 (if a s then s else 0))) false =
          S'.foldl (fun acc s => xor acc (a s && dot9 w2 s)) false := by
        apply foldl_bool_xor_ext; intro s _; cases a s <;> simp [dot9_zero_right]
      rw [h3] at hd2
      have hbx : ∀ p q : Bool, xor p q = false → p = q := by decide
      exact hbx _ _ hd2
    -- Step 3: plug c1, c2 back into hy1 to get `S'.foldl (fun acc s => acc ^^^ if a s then adj s else 0) 0`!
    have hadj_fold : ∀ l : List Nat,
        (if l.foldl (fun acc s => xor acc (a s && dot9 w1 s)) false then u10 else 0) ^^^
        (if l.foldl (fun acc s => xor acc (a s && dot9 w2 s)) false then u01 else 0) ^^^
        l.foldl (fun acc s => acc ^^^ if a s then s else 0) 0 =
        l.foldl (fun acc s => acc ^^^ if a s then adj s else 0) 0 := by
      intro l; induction l with
      | nil => simp
      | cons s ss ih =>
        rw [foldl_bool_xor_cons, foldl_bool_xor_cons, foldl_nat_xor_cons, foldl_nat_xor_cons, ← ih]
        exact adj_xor_step (a s) (dot9 w1 s) (dot9 w2 s) _ _ s u10 u01 _
    change y = _
    rw [hy1, hc1_eq, hc2_eq, hadj_fold S']
  rcases linComb_map_packBools S' adj a with ⟨c, hc, heq⟩
  exact ⟨c, hc, by rw [hgram_eq, heq]⟩

-- ============================================================================
-- 7. Unconditional Even Levels, Zero Fiber Sums & All 14 Half-Space Bounds
-- ============================================================================

def dot3 (a c : Nat) : Bool :=
  xor (xor (a.testBit 0 && c.testBit 0) (a.testBit 1 && c.testBit 1)) (a.testBit 2 && c.testBit 2)

def wCombo (w0 w1 w2 : Nat) (a : Nat) : Nat :=
  (if a.testBit 0 then w0 else 0) ^^^ (if a.testBit 1 then w1 else 0) ^^^ (if a.testBit 2 then w2 else 0)

theorem dot9_wCombo (w0 w1 w2 a v : Nat) :
    dot9 (wCombo w0 w1 w2 a) v =
    xor (xor (a.testBit 0 && dot9 w0 v) (a.testBit 1 && dot9 w1 v)) (a.testBit 2 && dot9 w2 v) := by
  unfold wCombo
  simp only [dot9_xor_left]
  cases a.testBit 0 <;> cases a.testBit 1 <;> cases a.testBit 2 <;> simp [dot9_zero_left]

theorem filterTree_split (k : Nat) (P Q : Nat → Bool) :
    (∀ v, (filterTree k P).foldl (fun acc x => acc ^^^ if dot9 x v then x else 0) 0 =
      (filterTree k (fun x => P x && Q x)).foldl (fun acc x => acc ^^^ if dot9 x v then x else 0) 0 ^^^
      (filterTree k (fun x => P x && !Q x)).foldl (fun acc x => acc ^^^ if dot9 x v then x else 0) 0) ∧
    (filterTree k P).length =
      (filterTree k (fun x => P x && Q x)).length + (filterTree k (fun x => P x && !Q x)).length := by
  constructor
  · intro v
    have hgen : ∀ (m : Nat) (P' Q' : Nat → Bool) (f : Nat → Nat),
        (filterTree m P').foldl (fun acc x => acc ^^^ f x) 0 =
        (filterTree m (fun x => P' x && Q' x)).foldl (fun acc x => acc ^^^ f x) 0 ^^^
        (filterTree m (fun x => P' x && !Q' x)).foldl (fun acc x => acc ^^^ f x) 0 := by
      intro m; induction m with
      | zero =>
        intro P' Q' f; unfold filterTree
        cases hP : P' 0 <;> cases hQ : Q' 0 <;> simp [hP, hQ]
      | succ m ihm =>
        intro P' Q' f; simp only [filterTree]
        rw [foldl_nat_xor_append, foldl_nat_xor_append, foldl_nat_xor_append,
            List.foldl_map, List.foldl_map, List.foldl_map]
        rw [ihm P' Q' f, ihm (fun x => P' (x + 2 ^ m)) (fun x => Q' (x + 2 ^ m)) (fun x => f (x + 2 ^ m))]
        ac_rfl
    exact hgen k P Q (fun x => if dot9 x v then x else 0)
  · rw [filterTree_length, filterTree_length, filterTree_length, ← sumTreeNat_add]
    apply sumTreeNat_ext; intro x _; cases P x <;> cases Q x <;> rfl

theorem gramList_filterTree_split (P Q : Nat → Bool) (x : Nat) :
    gramList (filterTree 9 P) x =
    gramList (filterTree 9 (fun v => P v && Q v)) x ^^^
    gramList (filterTree 9 (fun v => P v && !Q v)) x :=
  (filterTree_split 9 P Q).1 x

theorem filterTree_length_ext (k : Nat) (P Q : Nat → Bool) (h : ∀ x < 2 ^ k, P x = Q x) :
    (filterTree k P).length = (filterTree k Q).length := by
  rw [filterTree_length, filterTree_length]
  apply sumTreeNat_ext; intro x hx; rw [h x hx]

theorem gramList_filterTree_ext (k : Nat) (P Q : Nat → Bool) (h : ∀ x < 2 ^ k, P x = Q x) (x : Nat) :
    gramList (filterTree k P) x = gramList (filterTree k Q) x := by
  have heq : filterTree k P = filterTree k Q := by
    induction k generalizing P Q with
    | zero => unfold filterTree; rw [h 0 (by decide)]
    | succ k ih =>
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      simp only [filterTree]
      rw [ih P Q (fun v hv => h v (by omega)),
          ih (fun v => P (v + 2 ^ k)) (fun v => Q (v + 2 ^ k)) (fun v hv => h (v + 2 ^ k) (by omega))]
  rw [heq]

-- ============================================================================
-- 8. 8-Level Arithmetic Contradiction & Master Theorem `mult3_tcount_optimal`
-- ============================================================================

def occMask (m a : Nat) (b : Bool) : Nat :=
  (List.finRange 8).foldl (fun acc c => acc + if m.testBit c.val && (dot3 a c.val == b) then 1 else 0) 0

def pop8 (m : Nat) : Nat :=
  (List.finRange 8).foldl (fun acc c => acc + if m.testBit c.val then 1 else 0) 0

def allHSNonempty (m : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7] : List Nat).all (fun a => occMask m a false > 0 && occMask m a true > 0)

def checkMaskLe3 (m : Nat) : Bool :=
  if pop8 m <= 3 then !allHSNonempty m else true

def isIsolated (m c : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7] : List Nat).any (fun a =>
    ([false, true] : List Bool).any (fun b =>
      occMask m a b == 1 && (dot3 a c == b)))

def isPairIsolated (m c1 c2 : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7] : List Nat).any (fun a =>
    ([false, true] : List Bool).any (fun b =>
      occMask m a b == 2 && (dot3 a c1 == b) && (dot3 a c2 == b)))

def checkMaskEq4 (m : Nat) : Bool :=
  if pop8 m == 4 && allHSNonempty m then
    (List.finRange 8).all (fun c => if m.testBit c.val then isIsolated m c.val else true)
  else true

def checkMaskEq5 (m : Nat) : Bool :=
  if pop8 m == 5 && allHSNonempty m then
    (List.finRange 8).any (fun p =>
      m.testBit p.val && isIsolated m p.val &&
      (List.finRange 8).all (fun q1 =>
        (List.finRange 8).all (fun q2 =>
          if m.testBit q1.val && m.testBit q2.val && q1.val != p.val && q2.val != p.val && q1.val < q2.val then
            isPairIsolated m q1.val q2.val
          else true)))
  else true

def checkMaskEq6 (m : Nat) : Bool :=
  if pop8 m == 6 && allHSNonempty m then
    let hs := ([1, 2, 3, 4, 5, 6, 7] : List Nat).flatMap (fun a =>
      ([false, true] : List Bool).filterMap (fun b =>
        if occMask m a b == 2 then some (a, b) else none))
    hs.any (fun (a1, b1) =>
      hs.any (fun (a2, b2) =>
        hs.any (fun (a3, b3) =>
          (List.finRange 8).all (fun c =>
            if m.testBit c.val then
              let cnt := (if dot3 a1 c.val == b1 then 1 else 0) +
                         (if dot3 a2 c.val == b2 then 1 else 0) +
                         (if dot3 a3 c.val == b3 then 1 else 0)
              cnt == 1
            else true))))
  else true

theorem all_masks_le3 : allTree 8 checkMaskLe3 = true := by decide
theorem all_masks_eq4 : allTree 8 checkMaskEq4 = true := by decide
theorem all_masks_eq5 : allTree 8 checkMaskEq5 = true := by decide
theorem all_masks_eq6 : allTree 8 checkMaskEq6 = true := by decide

def sum8 (f : Fin 8 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def sumHS (f : Fin 8 → Nat) (a : Nat) (b : Bool) : Nat :=
  (if dot3 a 0 == b then f 0 else 0) + (if dot3 a 1 == b then f 1 else 0) +
  (if dot3 a 2 == b then f 2 else 0) + (if dot3 a 3 == b then f 3 else 0) +
  (if dot3 a 4 == b then f 4 else 0) + (if dot3 a 5 == b then f 5 else 0) +
  (if dot3 a 6 == b then f 6 else 0) + (if dot3 a 7 == b then f 7 else 0)

def occHS (f : Fin 8 → Nat) (a : Nat) (b : Bool) : Nat :=
  (if f 0 != 0 && (dot3 a 0 == b) then 1 else 0) + (if f 1 != 0 && (dot3 a 1 == b) then 1 else 0) +
  (if f 2 != 0 && (dot3 a 2 == b) then 1 else 0) + (if f 3 != 0 && (dot3 a 3 == b) then 1 else 0) +
  (if f 4 != 0 && (dot3 a 4 == b) then 1 else 0) + (if f 5 != 0 && (dot3 a 5 == b) then 1 else 0) +
  (if f 6 != 0 && (dot3 a 6 == b) then 1 else 0) + (if f 7 != 0 && (dot3 a 7 == b) then 1 else 0)

def maskOf (f : Fin 8 → Nat) : Nat :=
  (if f 0 != 0 then 1 else 0) + (if f 1 != 0 then 2 else 0) + (if f 2 != 0 then 4 else 0) +
  (if f 3 != 0 then 8 else 0) + (if f 4 != 0 then 16 else 0) + (if f 5 != 0 then 32 else 0) +
  (if f 6 != 0 then 64 else 0) + (if f 7 != 0 then 128 else 0)

theorem maskOf_lt (f : Fin 8 → Nat) : maskOf f < 256 := by
  unfold maskOf; split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem testBit_maskOf (f : Fin 8 → Nat) (c : Fin 8) : (maskOf f).testBit c.val = (f c != 0) := by
  unfold maskOf
  have hgen : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit k.val =
      match k with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 k
    rw [testBit_eq_mod2]
    have h0 : (if b0 then 1 else 0) ≤ 1 := by cases b0 <;> decide
    have h1 : (if b1 then 2 else 0) = (if b1 then 1 else 0) * 2 := by cases b1 <;> rfl
    have h2 : (if b2 then 4 else 0) = (if b2 then 1 else 0) * 4 := by cases b2 <;> rfl
    have h3 : (if b3 then 8 else 0) = (if b3 then 1 else 0) * 8 := by cases b3 <;> rfl
    have h4 : (if b4 then 16 else 0) = (if b4 then 1 else 0) * 16 := by cases b4 <;> rfl
    have h5 : (if b5 then 32 else 0) = (if b5 then 1 else 0) * 32 := by cases b5 <;> rfl
    have h6 : (if b6 then 64 else 0) = (if b6 then 1 else 0) * 64 := by cases b6 <;> rfl
    have h7 : (if b7 then 128 else 0) = (if b7 then 1 else 0) * 128 := by cases b7 <;> rfl
    have c1 : (if b1 then 1 else 0) ≤ 1 := by cases b1 <;> decide
    have c2 : (if b2 then 1 else 0) ≤ 1 := by cases b2 <;> decide
    have c3 : (if b3 then 1 else 0) ≤ 1 := by cases b3 <;> decide
    have c4 : (if b4 then 1 else 0) ≤ 1 := by cases b4 <;> decide
    have c5 : (if b5 then 1 else 0) ≤ 1 := by cases b5 <;> decide
    have c6 : (if b6 then 1 else 0) ≤ 1 := by cases b6 <;> decide
    have c7 : (if b7 then 1 else 0) ≤ 1 := by cases b7 <;> decide
    rw [h1, h2, h3, h4, h5, h6, h7]
    match k with
    | ⟨0, _⟩ => cases b0 <;> simp <;> omega
    | ⟨1, _⟩ => cases b1 <;> simp <;> omega
    | ⟨2, _⟩ => cases b2 <;> simp <;> omega
    | ⟨3, _⟩ => cases b3 <;> simp <;> omega
    | ⟨4, _⟩ => cases b4 <;> simp <;> omega
    | ⟨5, _⟩ => cases b5 <;> simp <;> omega
    | ⟨6, _⟩ => cases b6 <;> simp <;> omega
    | ⟨7, _⟩ => cases b7 <;> simp <;> omega
  rw [hgen (f 0 != 0) (f 1 != 0) (f 2 != 0) (f 3 != 0) (f 4 != 0) (f 5 != 0) (f 6 != 0) (f 7 != 0) c]
  match c with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem occMask_maskOf (f : Fin 8 → Nat) (a : Nat) (b : Bool) :
    occMask (maskOf f) a b = occHS f a b := by
  unfold occMask occHS
  have hfr : List.finRange 8 =
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩,
       ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩] := by decide
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, testBit_maskOf]
  rfl

theorem pop8_maskOf (f : Fin 8 → Nat) :
    pop8 (maskOf f) = occHS f 1 false + occHS f 1 true := by
  unfold pop8 occHS
  have hfr : List.finRange 8 =
      [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩,
       ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩] := by decide
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, testBit_maskOf]
  have hd : dot3 1 0 = false ∧ dot3 1 1 = true ∧ dot3 1 2 = false ∧ dot3 1 3 = true ∧
            dot3 1 4 = false ∧ dot3 1 5 = true ∧ dot3 1 6 = false ∧ dot3 1 7 = true := by decide
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2]
  have htf : (true == false) = false := rfl
  have hft : (false == true) = false := rfl
  simp only [htf, hft, beq_self_eq_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  change (if f 0 != 0 then 1 else 0) + (if f 1 != 0 then 1 else 0) +
         (if f 2 != 0 then 1 else 0) + (if f 3 != 0 then 1 else 0) +
         (if f 4 != 0 then 1 else 0) + (if f 5 != 0 then 1 else 0) +
         (if f 6 != 0 then 1 else 0) + (if f 7 != 0 then 1 else 0) = _
  omega

theorem eight_level_impossible (f : Fin 8 → Nat)
    (hf_even : ∀ c : Fin 8, f c % 2 = 0)
    (hf_ne2 : ∀ c : Fin 8, f c ≠ 2)
    (hsum : sum8 f ≤ 28)
    (hsmall : sumHS f 1 false ≤ 10 ∨ sumHS f 1 true ≤ 10)
    (hhs : ∀ a ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat), ∀ b : Bool, 6 + 2 * occHS f a b ≤ sumHS f a b) :
    False := by
  let m := maskOf f
  have hm_lt : m < 256 := maskOf_lt f
  -- 1. Every half-space is nonempty (`allHSNonempty m = true`)
  have hne_hs : allHSNonempty m = true := by
    unfold allHSNonempty; rw [List.all_eq_true]; intro a ha
    rw [Bool.and_eq_true]
    have h0 := hhs a ha false
    have h1 := hhs a ha true
    have hpos : ∀ b : Bool, 6 ≤ sumHS f a b → 0 < occHS f a b := by
      intro b h6
      apply Classical.byContradiction; intro hz
      have h0' : occHS f a b = 0 := by omega
      unfold occHS at h0'; unfold sumHS at h6
      have hfc : ∀ (c : Fin 8) (k : Nat), (if f c != 0 && (dot3 a k == b) then 1 else 0) = 0 →
          (if dot3 a k == b then f c else 0) = 0 := by
        intro c k hc
        cases hdb : (dot3 a k == b)
        · simp
        · simp only [hdb, Bool.and_true, ↓reduceIte] at hc ⊢
          cases hfc0 : f c with
          | zero => rfl
          | succ m' => simp [hfc0] at hc
      have := hfc 0 0 (by omega); have := hfc 1 1 (by omega); have := hfc 2 2 (by omega); have := hfc 3 3 (by omega)
      have := hfc 4 4 (by omega); have := hfc 5 5 (by omega); have := hfc 6 6 (by omega); have := hfc 7 7 (by omega)
      omega
    rw [occMask_maskOf, occMask_maskOf]
    exact ⟨by simp [hpos false (by omega)], by simp [hpos true (by omega)]⟩
  -- 2. From `hsmall`, `occHS f 1 b ≤ 2`, so `pop8 m ≤ 6`!
  have hpop_le6 : pop8 m ≤ 6 := by
    rw [pop8_maskOf]
    have hmax : ∀ b : Bool, occHS f 1 b ≤ 4 := by
      intro b; unfold occHS
      have hd : dot3 1 0 = false ∧ dot3 1 1 = true ∧ dot3 1 2 = false ∧ dot3 1 3 = true ∧
                dot3 1 4 = false ∧ dot3 1 5 = true ∧ dot3 1 6 = false ∧ dot3 1 7 = true := by decide
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2]
      cases b <;> (simp; split <;> split <;> split <;> split <;> omega)
    rcases hsmall with hs0 | hs1
    · have := hhs 1 (by decide) false; have := hmax true; omega
    · have := hhs 1 (by decide) true; have := hmax false; omega
  -- 3. `pop8 m ≥ 4` (from `all_masks_le3`)
  have hpop_ge4 : 4 ≤ pop8 m := by
    apply Classical.byContradiction; intro hlt
    have hchk := (allTree_iff 8 checkMaskLe3).mp all_masks_le3 m hm_lt
    unfold checkMaskLe3 at hchk
    have hle3 : pop8 m ≤ 3 := by omega
    simp [hle3, hne_hs] at hchk
  -- Clean version of `hiso_ge8` and `hpair_ge10`:
  have hiso_ge8' : ∀ c : Fin 8, f c ≠ 0 → isIsolated m c.val = true → 8 ≤ f c := by
    intro c hfc hi
    unfold isIsolated at hi
    rw [List.any_eq_true] at hi; rcases hi with ⟨a, ha, hb⟩
    rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hocc : occHS f a b = 1 := by rw [← occMask_maskOf]; exact hcond.1
    have hbound := hhs a ha b; rw [hocc] at hbound
    have hfc_b : (f c != 0) = true := bne_iff_ne.mpr hfc
    have hzero_other : ∀ d : Fin 8, d ≠ c → (if dot3 a d.val == b then f d else 0) = 0 := by
      intro d hdc
      cases hdb : (dot3 a d.val == b)
      · rfl
      · simp only [↓reduceIte]
        apply Classical.byContradiction; intro hfd
        have hfd_b : (f d != 0) = true := bne_iff_ne.mpr hfd
        -- Two distinct `c ≠ d` both contribute 1 to `occHS f a b`, contradicting `occHS = 1`!
        let ind : Fin 8 → Nat := fun x => if f x != 0 && (dot3 a x.val == b) then 1 else 0
        have hi_sum : ind 0 + ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 = 1 := hocc
        have h1 : ind c = 1 := by dsimp only [ind]; rw [hfc_b, beq_iff_eq.mpr hcond.2]; rfl
        have h2 : ind d = 1 := by dsimp only [ind]; rw [hfd_b, hdb]; rfl
        have hle : ∀ u : Fin 8, (if u = c then ind c else 0) + (if u = d then ind d else 0) ≤ ind u := by
          intro u
          by_cases uc : u = c
          · subst uc; simp [hdc.symm]
          · by_cases ud : u = d
            · subst ud; simp [uc]
            · simp [uc, ud]
        have := hle 0; have := hle 1; have := hle 2; have := hle 3
        have := hle 4; have := hle 5; have := hle 6; have := hle 7
        have htot : ∀ w : Fin 8,
            (if (0:Fin 8) = w then ind w else 0) + (if (1:Fin 8) = w then ind w else 0) +
            (if (2:Fin 8) = w then ind w else 0) + (if (3:Fin 8) = w then ind w else 0) +
            (if (4:Fin 8) = w then ind w else 0) + (if (5:Fin 8) = w then ind w else 0) +
            (if (6:Fin 8) = w then ind w else 0) + (if (7:Fin 8) = w then ind w else 0) = ind w := by
          intro w; match w with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
        have := htot c; have := htot d
        omega
    -- Now `sumHS f a b = f c`!
    have hsum_eq : sumHS f a b = f c := by
      unfold sumHS
      have hterm : ∀ (d : Fin 8) (k : Nat), d.val = k → (if dot3 a k == b then f d else 0) = if d = c then f c else 0 := by
        intro d k hk; subst hk
        by_cases hd : d = c
        · subst hd; simp [hcond.2]
        · rw [hzero_other d hd]; simp [hd]
      rw [hterm 0 0 rfl, hterm 1 1 rfl, hterm 2 2 rfl, hterm 3 3 rfl,
          hterm 4 4 rfl, hterm 5 5 rfl, hterm 6 6 rfl, hterm 7 7 rfl]
      match c with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
    omega

  -- Even simpler: prove `hpair_ge10` WITHOUT matching 56 pairs! Use a tiny `foldl_fin8` lemma!
  have hfin8_sum : ∀ g : Fin 8 → Nat,
      (List.finRange 8).foldl (fun acc x => acc + g x) 0 =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
    intro g; have hfr : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
    rw [hfr]; simp [List.foldl_cons, List.foldl_nil]
  have hpair_ge10 : ∀ c1 c2 : Fin 8, c1 ≠ c2 → f c1 ≠ 0 → f c2 ≠ 0 →
      isPairIsolated m c1.val c2.val = true → 10 ≤ f c1 + f c2 := by
    intro c1 c2 hne hc1 hc2 hp
    unfold isPairIsolated at hp
    rw [List.any_eq_true] at hp; rcases hp with ⟨a, ha, hb⟩
    rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hocc : occHS f a b = 2 := by rw [← occMask_maskOf]; exact hcond.1.1
    have hbound := hhs a ha b; rw [hocc] at hbound
    -- Show every `d ∉ {c1, c2}` has `(if dot3 a d == b then f d else 0) = 0`!
    have hzero_other : ∀ d : Fin 8, d ≠ c1 → d ≠ c2 → (if dot3 a d.val == b then f d else 0) = 0 := by
      intro d hd1 hd2
      cases hdb : (dot3 a d.val == b)
      · rfl
      · simp only [↓reduceIte]; apply Classical.byContradiction; intro hfd
        -- Count indicators over `Fin 8`: 3 distinct elements have indicator 1!
        let ind : Fin 8 → Nat := fun x => if f x != 0 && (dot3 a x.val == b) then 1 else 0
        have hi_sum : ind 0 + ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 = 2 := hocc
        have h1 : ind c1 = 1 := by dsimp only [ind]; rw [bne_iff_ne.mpr hc1, beq_iff_eq.mpr hcond.1.2]; rfl
        have h2 : ind c2 = 1 := by dsimp only [ind]; rw [bne_iff_ne.mpr hc2, beq_iff_eq.mpr hcond.2]; rfl
        have h3 : ind d = 1 := by dsimp only [ind]; rw [bne_iff_ne.mpr hfd, hdb]; rfl
        have hge3 : 3 ≤ ind 0 + ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 := by
          have hsum_ge : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
              ind x + ind y + ind z ≤ ind 0 + ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 := by
            intro x y z hxy hxz hyz
            have hle : ∀ u : Fin 8, (if u = x then ind x else 0) + (if u = y then ind y else 0) + (if u = z then ind z else 0) ≤ ind u := by
              intro u
              by_cases ux : u = x
              · subst ux; simp [hxy, hxz]
              · by_cases uy : u = y
                · subst uy; simp [ux, hyz]
                · by_cases uz : u = z
                  · subst uz; simp [ux, uy]
                  · simp [ux, uy, uz]
            have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3' := hle 3
            have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
            have htot : ∀ w : Fin 8,
                (if (0:Fin 8) = w then ind w else 0) + (if (1:Fin 8) = w then ind w else 0) +
                (if (2:Fin 8) = w then ind w else 0) + (if (3:Fin 8) = w then ind w else 0) +
                (if (4:Fin 8) = w then ind w else 0) + (if (5:Fin 8) = w then ind w else 0) +
                (if (6:Fin 8) = w then ind w else 0) + (if (7:Fin 8) = w then ind w else 0) = ind w := by
              intro w; match w with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
            have := htot x; have := htot y; have := htot z
            omega
          have := hsum_ge c1 c2 d hne hd1.symm hd2.symm
          omega
        omega
    have hsum_eq : sumHS f a b = f c1 + f c2 := by
      unfold sumHS
      have hterm : ∀ (d : Fin 8) (k : Nat), d.val = k → (if dot3 a k == b then f d else 0) =
          (if d = c1 then f c1 else 0) + (if d = c2 then f c2 else 0) := by
        intro d k hk; subst hk
        by_cases hd1 : d = c1
        · subst hd1; simp [hcond.1.2, hne]
        · by_cases hd2 : d = c2
          · subst hd2; simp [hcond.2, hd1]
          · rw [hzero_other d hd1 hd2]; simp [hd1, hd2]
      rw [hterm 0 0 rfl, hterm 1 1 rfl, hterm 2 2 rfl, hterm 3 3 rfl,
          hterm 4 4 rfl, hterm 5 5 rfl, hterm 6 6 rfl, hterm 7 7 rfl]
      have htot : ∀ w : Fin 8,
          (if (0:Fin 8) = w then f w else 0) + (if (1:Fin 8) = w then f w else 0) +
          (if (2:Fin 8) = w then f w else 0) + (if (3:Fin 8) = w then f w else 0) +
          (if (4:Fin 8) = w then f w else 0) + (if (5:Fin 8) = w then f w else 0) +
          (if (6:Fin 8) = w then f w else 0) + (if (7:Fin 8) = w then f w else 0) = f w := by
        intro w; match w with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
      have := htot c1; have := htot c2
      omega
    omega

  -- Split on `pop8 m ∈ {4, 5, 6}`!
  have hcase : pop8 m = 4 ∨ pop8 m = 5 ∨ pop8 m = 6 := by omega
  rcases hcase with h4 | h5 | h6
  · -- Case t = 4: EVERY nonzero entry is isolated => ≥ 8, so sum ≥ 32 > 28!
    have hchk := (allTree_iff 8 checkMaskEq4).mp all_masks_eq4 m hm_lt
    unfold checkMaskEq4 at hchk
    simp only [h4, beq_self_eq_true, hne_hs, Bool.and_true, ↓reduceIte, List.all_eq_true] at hchk
    have hge8 : ∀ c : Fin 8, 8 * (if f c != 0 then 1 else 0) ≤ f c := by
      intro c
      by_cases h0 : f c = 0
      · simp [h0]
      · have hne0 : (f c != 0) = true := bne_iff_ne.mpr h0
        have hbit : m.testBit c.val = true := by rw [testBit_maskOf]; exact hne0
        have hiso := hchk c (List.mem_finRange c)
        rw [hbit] at hiso; simp only [↓reduceIte] at hiso
        have := hiso_ge8' c h0 hiso
        simp [hne0]; omega
    have hpop_sum : (if f 0 != 0 then 1 else 0) + (if f 1 != 0 then 1 else 0) +
        (if f 2 != 0 then 1 else 0) + (if f 3 != 0 then 1 else 0) +
        (if f 4 != 0 then 1 else 0) + (if f 5 != 0 then 1 else 0) +
        (if f 6 != 0 then 1 else 0) + (if f 7 != 0 then 1 else 0) = 4 := by
      rw [← h4]; unfold m pop8
      have hfr : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
      rw [hfr]; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, testBit_maskOf]
    have := hge8 0; have := hge8 1; have := hge8 2; have := hge8 3
    have := hge8 4; have := hge8 5; have := hge8 6; have := hge8 7
    unfold sum8 at hsum; omega

  · -- Case t = 5: 1 isolated p* (≥ 8) + 4 pairwise ≥ 10 even numbers (sum ≥ 4+6+6+6 = 22) => sum ≥ 30 > 28!
    have hchk := (allTree_iff 8 checkMaskEq5).mp all_masks_eq5 m hm_lt
    unfold checkMaskEq5 at hchk
    simp only [h5, beq_self_eq_true, hne_hs, Bool.and_true, ↓reduceIte, List.any_eq_true] at hchk
    rcases hchk with ⟨p, _, hp_cond⟩
    simp only [Bool.and_eq_true] at hp_cond
    have hp_bit := hp_cond.1.1
    rw [testBit_maskOf] at hp_bit
    have hp_ne : f p ≠ 0 := bne_iff_ne.mp hp_bit
    have hp_ge8 : 8 ≤ f p := hiso_ge8' p hp_ne hp_cond.1.2
    have hq_pairs : ∀ q1 q2 : Fin 8, q1 ≠ p → q2 ≠ p → q1.val < q2.val → f q1 ≠ 0 → f q2 ≠ 0 → 10 ≤ f q1 + f q2 := by
      intro q1 q2 hq1p hq2p hlt hfq1 hfq2
      have h1 := List.all_eq_true.mp hp_cond.2 q1 (List.mem_finRange q1)
      have h2 := List.all_eq_true.mp h1 q2 (List.mem_finRange q2)
      have hb1 : m.testBit q1.val = true := by rw [testBit_maskOf]; exact bne_iff_ne.mpr hfq1
      have hb2 : m.testBit q2.val = true := by rw [testBit_maskOf]; exact bne_iff_ne.mpr hfq2
      have hne1 : (q1.val != p.val) = true := bne_iff_ne.mpr (fun h => hq1p (Fin.ext h))
      have hne2 : (q2.val != p.val) = true := bne_iff_ne.mpr (fun h => hq2p (Fin.ext h))
      have hltb : decide (q1.val < q2.val) = true := by simp [hlt]
      simp [hb1, hb2, hne1, hne2, hltb] at h2
      exact hpair_ge10 q1 q2 (fun h => by rw [h] at hlt; omega) hfq1 hfq2 h2
    -- Every nonzero q ≠ p has f q ≥ 4 (even), and AT MOST ONE nonzero q ≠ p can have f q ≤ 4 (since 4+4 < 10)!
    -- Therefore ∑_{q ≠ p, f q ≠ 0} (f q) ≥ 6 * 4 - 2 = 22! Wait: ∑_{q ≠ p} (if f q != 0 then 1 else 0) = 4!
    have hcount_other : ∀ c : Fin 8, (if c != p && (f c != 0) then 1 else 0) ≤ (if f c != 0 then 1 else 0) := by
      intro c; cases c != p <;> cases f c != 0 <;> decide
    -- Count how many `q ≠ p` have `f q ≠ 0` (4 of them) and how many have `f q ≤ 4` (≤ 1 of them)!
    let isQ : Fin 8 → Bool := fun c => c != p && (f c != 0)
    let isSmallQ : Fin 8 → Bool := fun c => isQ c && decide (f c ≤ 4)
    have hcntQ : (if isQ 0 then 1 else 0) + (if isQ 1 then 1 else 0) + (if isQ 2 then 1 else 0) +
        (if isQ 3 then 1 else 0) + (if isQ 4 then 1 else 0) + (if isQ 5 then 1 else 0) +
        (if isQ 6 then 1 else 0) + (if isQ 7 then 1 else 0) = 4 := by
      have hpop5 : (if f 0 != 0 then 1 else 0) + (if f 1 != 0 then 1 else 0) +
          (if f 2 != 0 then 1 else 0) + (if f 3 != 0 then 1 else 0) +
          (if f 4 != 0 then 1 else 0) + (if f 5 != 0 then 1 else 0) +
          (if f 6 != 0 then 1 else 0) + (if f 7 != 0 then 1 else 0) = 5 := by
        rw [← h5]; unfold m pop8
        have hfr : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
        rw [hfr]; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, testBit_maskOf]
      have hdiff : ∀ c : Fin 8, (if isQ c then 1 else 0) + (if c = p then 1 else 0) = (if f c != 0 then 1 else 0) := by
        intro c; dsimp only [isQ]
        by_cases hcp : c = p
        · subst hcp; simp [bne_iff_ne.mpr hp_ne]
        · have hbne : (c != p) = true := bne_iff_ne.mpr hcp
          simp [hbne, hcp]
      have hp1 : (if (0:Fin 8) = p then 1 else 0) + (if (1:Fin 8) = p then 1 else 0) +
          (if (2:Fin 8) = p then 1 else 0) + (if (3:Fin 8) = p then 1 else 0) +
          (if (4:Fin 8) = p then 1 else 0) + (if (5:Fin 8) = p then 1 else 0) +
          (if (6:Fin 8) = p then 1 else 0) + (if (7:Fin 8) = p then 1 else 0) = 1 := by
        match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
      have := hdiff 0; have := hdiff 1; have := hdiff 2; have := hdiff 3
      have := hdiff 4; have := hdiff 5; have := hdiff 6; have := hdiff 7
      omega
    -- At most ONE `c` satisfies `isSmallQ c = true` (any two distinct give `f c1 + f c2 ≤ 8 < 10`!)
    have hsm_unique : ∀ c1 c2 : Fin 8, isSmallQ c1 = true → isSmallQ c2 = true → c1 = c2 := by
      intro c1 c2 h1 h2
      apply Classical.byContradiction; intro hne
      dsimp only [isSmallQ, isQ] at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have h1p : c1 ≠ p := bne_iff_ne.mp h1.1.1
      have h2p : c2 ≠ p := bne_iff_ne.mp h2.1.1
      have hf1 : f c1 ≠ 0 := bne_iff_ne.mp h1.1.2
      have hf2 : f c2 ≠ 0 := bne_iff_ne.mp h2.1.2
      have hne_v : c1.val ≠ c2.val := fun hv => hne (Fin.ext hv)
      by_cases hlt : c1.val < c2.val
      · have := hq_pairs c1 c2 h1p h2p hlt hf1 hf2; omega
      · have := hq_pairs c2 c1 h2p h1p (by omega) hf2 hf1; omega
    have hcntSmall : (if isSmallQ 0 then 1 else 0) + (if isSmallQ 1 then 1 else 0) +
        (if isSmallQ 2 then 1 else 0) + (if isSmallQ 3 then 1 else 0) +
        (if isSmallQ 4 then 1 else 0) + (if isSmallQ 5 then 1 else 0) +
        (if isSmallQ 6 then 1 else 0) + (if isSmallQ 7 then 1 else 0) ≤ 1 := by
      by_cases hex : ∃ w : Fin 8, isSmallQ w = true
      · rcases hex with ⟨w, hw⟩
        have hle : ∀ c : Fin 8, (if isSmallQ c then 1 else 0) ≤ (if c = w then 1 else 0) := by
          intro c; by_cases hc : isSmallQ c = true
          · have heq := hsm_unique c w hc hw; simp [heq, hw]
          · have hcf : isSmallQ c = false := Bool.eq_false_iff.mpr hc; simp [hcf]
        have hw1_gen : ∀ u : Fin 8, (if (0:Fin 8) = u then 1 else 0) + (if (1:Fin 8) = u then 1 else 0) +
            (if (2:Fin 8) = u then 1 else 0) + (if (3:Fin 8) = u then 1 else 0) +
            (if (4:Fin 8) = u then 1 else 0) + (if (5:Fin 8) = u then 1 else 0) +
            (if (6:Fin 8) = u then 1 else 0) + (if (7:Fin 8) = u then 1 else 0) = 1 := by
          intro u; match u with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
        have hw1 := hw1_gen w
        have := hle 0; have := hle 1; have := hle 2; have := hle 3
        have := hle 4; have := hle 5; have := hle 6; have := hle 7
        omega
      · have h0 : ∀ c : Fin 8, isSmallQ c = false := fun c => Bool.eq_false_iff.mpr (fun h => hex ⟨c, h⟩)
        simp [h0]
    have hlow_c : ∀ c : Fin 8,
        (if c = p then 8 else 0) + 6 * (if isQ c then 1 else 0) ≤
        f c + 2 * (if isSmallQ c then 1 else 0) := by
      intro c
      have hev := hf_even c
      have hne2 := hf_ne2 c
      by_cases hcp : c = p
      · subst hcp; simp [isQ, isSmallQ, hp_ge8]
      · have hbne : (c != p) = true := bne_iff_ne.mpr hcp
        by_cases h0 : f c = 0
        · simp [hcp, isQ, isSmallQ, h0]
        · have hfb : (f c != 0) = true := bne_iff_ne.mpr h0
          by_cases hle4 : f c ≤ 4
          · simp [hcp, isQ, isSmallQ, hbne, hfb, hle4]; omega
          · simp [hcp, isQ, isSmallQ, hbne, hfb, hle4]; omega
    have hp1 : (if (0:Fin 8) = p then 8 else 0) + (if (1:Fin 8) = p then 8 else 0) +
        (if (2:Fin 8) = p then 8 else 0) + (if (3:Fin 8) = p then 8 else 0) +
        (if (4:Fin 8) = p then 8 else 0) + (if (5:Fin 8) = p then 8 else 0) +
        (if (6:Fin 8) = p then 8 else 0) + (if (7:Fin 8) = p then 8 else 0) = 8 := by
      match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp
    have := hlow_c 0; have := hlow_c 1; have := hlow_c 2; have := hlow_c 3
    have := hlow_c 4; have := hlow_c 5; have := hlow_c 6; have := hlow_c 7
    unfold sum8 at hsum; omega

  · -- Case t = 6: 3 disjoint pairs, each sum ≥ 10 => sum ≥ 30 > 28!
    have hchk := (allTree_iff 8 checkMaskEq6).mp all_masks_eq6 m hm_lt
    unfold checkMaskEq6 at hchk
    simp only [h6, beq_self_eq_true, hne_hs, Bool.and_true, ↓reduceIte, List.any_eq_true] at hchk
    rcases hchk with ⟨⟨a1, b1⟩, h1m, ⟨a2, b2⟩, h2m, ⟨a3, b3⟩, h3m, hpart⟩
    have hmem_hs : ∀ a b, (a, b) ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat).flatMap (fun a' =>
        ([false, true] : List Bool).filterMap (fun b' =>
          if occMask m a' b' == 2 then some (a', b') else none)) →
        a ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat) ∧ occHS f a b = 2 := by
      intro a b hm
      rcases List.mem_flatMap.mp hm with ⟨a', ha', hfm⟩
      rcases List.mem_filterMap.mp hfm with ⟨b', _, hopt⟩
      split at hopt
      · next h =>
        simp at hopt; rcases hopt with ⟨rfl, rfl⟩
        exact ⟨ha', by rw [← occMask_maskOf]; exact beq_iff_eq.mp h⟩
      · simp at hopt
    rcases hmem_hs a1 b1 h1m with ⟨ha1, ho1⟩
    rcases hmem_hs a2 b2 h2m with ⟨ha2, ho2⟩
    rcases hmem_hs a3 b3 h3m with ⟨ha3, ho3⟩
    have hb1 := hhs a1 ha1 b1; rw [ho1] at hb1
    have hb2 := hhs a2 ha2 b2; rw [ho2] at hb2
    have hb3 := hhs a3 ha3 b3; rw [ho3] at hb3
    -- Since every nonzero c lies in EXACTLY 1 of the 3 half-spaces, `sumHS 1 + sumHS 2 + sumHS 3 = sum8 f`!
    have hadd : sumHS f a1 b1 + sumHS f a2 b2 + sumHS f a3 b3 = sum8 f := by
      have hc : ∀ (c : Fin 8) (k : Nat), c.val = k →
          (if dot3 a1 k == b1 then f c else 0) +
          (if dot3 a2 k == b2 then f c else 0) +
          (if dot3 a3 k == b3 then f c else 0) = f c := by
        intro c k hk; subst hk
        by_cases h0 : f c = 0
        · simp [h0]
        · have hbit : m.testBit c.val = true := by rw [testBit_maskOf]; exact bne_iff_ne.mpr h0
          have hp := List.all_eq_true.mp hpart c (List.mem_finRange c)
          rw [hbit] at hp; simp only [↓reduceIte, beq_iff_eq] at hp
          by_cases h1 : dot3 a1 c.val = b1 <;> by_cases h2 : dot3 a2 c.val = b2 <;> by_cases h3 : dot3 a3 c.val = b3 <;>
            simp [h1, h2, h3] at hp ⊢ <;> omega
      unfold sumHS sum8
      have := hc 0 0 rfl; have := hc 1 1 rfl; have := hc 2 2 rfl; have := hc 3 3 rfl
      have := hc 4 4 rfl; have := hc 5 5 rfl; have := hc 6 6 rfl; have := hc 7 7 rfl
      omega
    omega

-- ============================================================================
-- 9. Master Lower Bound & Optimality Theorem (`mult3_tcount_optimal`)
-- ============================================================================

/-- Every accepted `mult-3` artifact has T-count `≥ 29`. -/
theorem mult3_tcount_lower (a : Artifact) (h : Accepted a) : 29 ≤ score a := by
  apply Classical.byContradiction; intro hlt
  have hlen : (decoded a).length ≤ 28 := by
    unfold decoded score at *; rw [List.length_map]; omega
  rcases even_completion (decoded a) h.2.2.2.2.2 hlen with ⟨A, hev, hwt, hmatch⟩
  have hhalves := fun u (_ : u < 512) => A_halves_even A hmatch u
  rcases exists_small_half A hev hwt hhalves with ⟨w0, hw0_lt, hw0_ne, b0, hb0_le⟩
  -- Extract verified witness data for `w0` from `all_directions_verified`!
  have hcode0 := checkWTree_spec 9 0 witnessTree all_directions_verified w0 hw0_lt
  simp only [Nat.zero_add] at hcode0
  let code0 := wLookup 9 witnessTree w0
  let w1 := codeW1 code0
  let w2 := codeW2 code0
  -- Extract `combosOK` and `isoOK` from `hcode0`
  have hw0_beq : (w0 == 0) = false := beq_false_of_ne hw0_ne
  unfold checkCode at hcode0
  simp only [hw0_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcode0
  have hcombos : w1 < 512 ∧ w2 < 512 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ (w0 ^^^ w1) ≠ 0 ∧ (w0 ^^^ w2) ≠ 0 ∧
      (w1 ^^^ w2) ≠ 0 ∧ (w0 ^^^ w1 ^^^ w2) ≠ 0 := by
    have hc := hcode0.1.2
    simp only [decide_eq_true_eq, bne_iff_ne] at hc
    exact ⟨hc.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2,
           hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  -- Helper: extract `dualWitness6 v` property for ANY nonzero `v < 512`
  have hdual_any : ∀ v < 512, v ≠ 0 →
      ∀ i j : Fin 6, dot9 ((dualWitness6 v).2 i) (matVec v ((dualWitness6 v).1 j)) = (i == j) := by
    intro v hv hvnz i j
    have hcv := checkWTree_spec 9 0 witnessTree all_directions_verified v hv
    simp only [Nat.zero_add] at hcv
    unfold checkCode at hcv
    rw [beq_false_of_ne hvnz] at hcv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcv
    have hd := List.all_eq_true.mp hcv.1.1 i (List.mem_finRange i)
    have hd' := List.all_eq_true.mp hd j (List.mem_finRange j)
    have heq := beq_iff_eq.mp hd'
    unfold dualWitness6
    dsimp only
    rw [← matVecFast_eq_matVec]
    match j, heq with
    | ⟨0, _⟩, h | ⟨1, _⟩, h | ⟨2, _⟩, h | ⟨3, _⟩, h | ⟨4, _⟩, h | ⟨5, _⟩, h => exact h
  -- Extract total isotropy: `matVec wi wj = 0` for all `i, j ∈ {0, 1, 2}`!
  have hiso_mv :
      matVec w0 w0 = 0 ∧ matVec w0 w1 = 0 ∧ matVec w0 w2 = 0 ∧
      matVec w1 w0 = 0 ∧ matVec w1 w1 = 0 ∧ matVec w1 w2 = 0 ∧
      matVec w2 w0 = 0 ∧ matVec w2 w1 = 0 ∧ matVec w2 w2 = 0 := by
    have hi := hcode0.2
    simp only [beq_iff_eq, matVecFast_eq_matVec] at hi
    exact ⟨hi.1.1.1.1.1.1.1.1, hi.1.1.1.1.1.1.1.2, hi.1.1.1.1.1.1.2,
           hi.1.1.1.1.1.2, hi.1.1.1.1.2, hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩
  have hc2_01 : ∀ r : Fin 9, contract2 w0 w1 r = false := contract2_of_matVec_zero w0 w1 hiso_mv.2.1
  have hc2_02 : ∀ r : Fin 9, contract2 w0 w2 r = false := contract2_of_matVec_zero w0 w2 hiso_mv.2.2.1
  have hc2_12 : ∀ r : Fin 9, contract2 w1 w2 r = false := contract2_of_matVec_zero w1 w2 hiso_mv.2.2.2.2.2.1

  -- Define the 8 fibers `F_c` (`c : Fin 8`)
  let fiberP : Fin 8 → Nat → Bool := fun c v =>
    A v && (dot9 w0 v == c.val.testBit 0) && (dot9 w1 v == c.val.testBit 1) && (dot9 w2 v == c.val.testBit 2)
  let fiberL : Fin 8 → List Nat := fun c => filterTree 9 (fiberP c)
  let fSz : Fin 8 → Nat := fun c => (fiberL c).length

  -- Step A: EVERY fiber `fSz c` is EVEN!
  have hf_even : ∀ c : Fin 8, fSz c % 2 = 0 := by
    intro c
    have hm := xorTree_mod2 9 (fiberP c)
    have hlen_eq : fSz c = sumTreeNat 9 (fun v => if fiberP c v then 1 else 0) := filterTree_length 9 (fiberP c)
    rw [← hlen_eq] at hm
    -- Expand `fiberP c v` into XOR of degree ≤ 3 terms in `dot9 w0 v, dot9 w1 v, dot9 w2 v`!
    let c0 := c.val.testBit 0; let c1 := c.val.testBit 1; let c2 := c.val.testBit 2
    have hexp : xorTree 9 (fiberP c) = false := by
      have hpt : ∀ v, fiberP c v =
          xor (xor (xor (!c0 && !c1 && !c2 && A v)
                        (xor (!c1 && !c2 && (A v && dot9 w0 v))
                             (xor (!c0 && !c2 && (A v && dot9 w1 v)) (!c0 && !c1 && (A v && dot9 w2 v)))))
                   (xor (!c2 && (A v && dot9 w0 v && dot9 w1 v))
                        (xor (!c1 && (A v && dot9 w0 v && dot9 w2 v)) (!c0 && (A v && dot9 w1 v && dot9 w2 v)))))
              (A v && dot9 w0 v && dot9 w1 v && dot9 w2 v) := by
        have hb : ∀ av d0 d1 d2 b0 b1 b2 : Bool,
            (av && (d0 == b0) && (d1 == b1) && (d2 == b2)) =
            xor (xor (xor (!b0 && !b1 && !b2 && av)
                          (xor (!b1 && !b2 && (av && d0))
                               (xor (!b0 && !b2 && (av && d1)) (!b0 && !b1 && (av && d2)))))
                     (xor (!b2 && (av && d0 && d1))
                          (xor (!b1 && (av && d0 && d2)) (!b0 && (av && d1 && d2)))))
                (av && d0 && d1 && d2) := by decide
        intro v; exact hb (A v) (dot9 w0 v) (dot9 w1 v) (dot9 w2 v) c0 c1 c2
      rw [xorTree_ext 9 _ _ (fun v _ => hpt v)]
      simp only [xorTree_xor, xorTree_and_const]
      have hA_ev : xorTree 9 A = false := by
        have := xorTree_mod2 9 A
        unfold wt512 at hev; rw [hev] at this; exact this.symm
      rw [hA_ev, A_dot1_zero A hmatch w0, A_dot1_zero A hmatch w1, A_dot1_zero A hmatch w2,
          A_dot2_zero A hmatch w0 w1, A_dot2_zero A hmatch w0 w2, A_dot2_zero A hmatch w1 w2,
          A_dot3 A hmatch w0 w1 w2]
      rw [foldl_bool_xor_ext _ _ (fun _ => false) (fun r _ => by rw [hc2_01 r, Bool.and_false]),
          foldl_bool_xor_false]
      simp
    rw [hexp] at hm
    have : ¬ (fSz c % 2 = 1) := fun h => by simp [h] at hm
    omega

  -- Step B: ALL 8 fiber XOR-sums are IDENTICAL!
  have hflip_same : ∀ (c1 c2 : Fin 8),
      (c1.val ^^^ c2.val = 1 ∨ c1.val ^^^ c2.val = 2 ∨ c1.val ^^^ c2.val = 4) →
      (fiberL c1).foldl (· ^^^ ·) 0 = (fiberL c2).foldl (· ^^^ ·) 0 := by
    intro c1 c2 hdiff
    have hlt1 : (fiberL c1).foldl (· ^^^ ·) 0 < 512 :=
      foldl_nat_xor_lt_512 _ id (fun v hv => ((filterTree_mem 9 _ v).mp hv).1)
    have hlt2 : (fiberL c2).foldl (· ^^^ ·) 0 < 512 :=
      foldl_nat_xor_lt_512 _ id (fun v hv => ((filterTree_mem 9 _ v).mp hv).1)
    apply nat_eq_of_bit9_eq _ _ hlt1 hlt2; intro r
    change bit9 ((filterTree 9 (fiberP c1)).foldl (fun acc v => acc ^^^ id v) 0) r =
           bit9 ((filterTree 9 (fiberP c2)).foldl (fun acc v => acc ^^^ id v) 0) r
    rw [bit9_filterTree_xor, bit9_filterTree_xor]
    have hxor0 : xor (xorTree 9 (fun v => fiberP c1 v && bit9 v r))
                     (xorTree 9 (fun v => fiberP c2 v && bit9 v r)) = false := by
      rw [← xorTree_xor]
      have hdeg2 : ∀ (wa wb : Nat) (ba bb : Bool) (hiso : ∀ r', contract2 wa wb r' = false),
          xorTree 9 (fun v => A v && (dot9 wa v == ba) && (dot9 wb v == bb) && bit9 v r) = false := by
        intro wa wb ba bb hiso
        have hpt : ∀ v, (A v && (dot9 wa v == ba) && (dot9 wb v == bb) && bit9 v r) =
            xor (xor (!ba && !bb && (A v && bit9 v r))
                     (xor (!bb && (A v && dot9 wa v && bit9 v r)) (!ba && (A v && dot9 wb v && bit9 v r))))
                (A v && dot9 wa v && dot9 wb v && bit9 v r) := by
          intro v; cases A v <;> cases dot9 wa v <;> cases dot9 wb v <;> cases ba <;> cases bb <;> cases bit9 v r <;> rfl
        rw [xorTree_ext 9 _ _ (fun v _ => hpt v)]
        simp only [xorTree_xor, xorTree_and_const, A_linear_zero A hmatch r,
                   A_dot1_bit_zero A hmatch wa r, A_dot1_bit_zero A hmatch wb r,
                   A_dot2_bit A hmatch wa wb r, hiso r]
        simp
      have hbit_eq : ∀ k, (c1.val ^^^ c2.val).testBit k = xor (c1.val.testBit k) (c2.val.testBit k) :=
        fun k => Nat.testBit_xor c1.val c2.val k
      have hflip0 : ∀ av d0 d1 d2 b0 b1 b2 vr : Bool,
          xor (av && (d0 == !b0) && (d1 == b1) && (d2 == b2) && vr)
              (av && (d0 == b0) && (d1 == b1) && (d2 == b2) && vr) =
          (av && (d1 == b1) && (d2 == b2) && vr) := by decide
      have hflip1 : ∀ av d0 d1 d2 b0 b1 b2 vr : Bool,
          xor (av && (d0 == b0) && (d1 == !b1) && (d2 == b2) && vr)
              (av && (d0 == b0) && (d1 == b1) && (d2 == b2) && vr) =
          (av && (d0 == b0) && (d2 == b2) && vr) := by decide
      have hflip2 : ∀ av d0 d1 d2 b0 b1 b2 vr : Bool,
          xor (av && (d0 == b0) && (d1 == b1) && (d2 == !b2) && vr)
              (av && (d0 == b0) && (d1 == b1) && (d2 == b2) && vr) =
          (av && (d0 == b0) && (d1 == b1) && vr) := by decide
      have hbf : ∀ p q : Bool, xor p q = true → p = !q := by decide
      have hbs : ∀ p q : Bool, xor p q = false → p = q := by decide
      rcases hdiff with h1 | h2 | h4
      · have hb0 : c1.val.testBit 0 = !c2.val.testBit 0 := hbf _ _ (by have := hbit_eq 0; rw [h1] at this; exact this.symm)
        have hb1 : c1.val.testBit 1 = c2.val.testBit 1 := hbs _ _ (by have := hbit_eq 1; rw [h1] at this; exact this.symm)
        have hb2 : c1.val.testBit 2 = c2.val.testBit 2 := hbs _ _ (by have := hbit_eq 2; rw [h1] at this; exact this.symm)
        rw [xorTree_ext 9 _ (fun v => A v && (dot9 w1 v == c2.val.testBit 1) && (dot9 w2 v == c2.val.testBit 2) && bit9 v r)
          (fun v _ => by dsimp only [fiberP]; rw [hb0, hb1, hb2]; exact hflip0 _ _ _ _ _ _ _ _)]
        exact hdeg2 w1 w2 _ _ hc2_12
      · have hb0 : c1.val.testBit 0 = c2.val.testBit 0 := hbs _ _ (by have := hbit_eq 0; rw [h2] at this; exact this.symm)
        have hb1 : c1.val.testBit 1 = !c2.val.testBit 1 := hbf _ _ (by have := hbit_eq 1; rw [h2] at this; exact this.symm)
        have hb2 : c1.val.testBit 2 = c2.val.testBit 2 := hbs _ _ (by have := hbit_eq 2; rw [h2] at this; exact this.symm)
        rw [xorTree_ext 9 _ (fun v => A v && (dot9 w0 v == c2.val.testBit 0) && (dot9 w2 v == c2.val.testBit 2) && bit9 v r)
          (fun v _ => by dsimp only [fiberP]; rw [hb0, hb1, hb2]; exact hflip1 _ _ _ _ _ _ _ _)]
        exact hdeg2 w0 w2 _ _ hc2_02
      · have hb0 : c1.val.testBit 0 = c2.val.testBit 0 := hbs _ _ (by have := hbit_eq 0; rw [h4] at this; exact this.symm)
        have hb1 : c1.val.testBit 1 = c2.val.testBit 1 := hbs _ _ (by have := hbit_eq 1; rw [h4] at this; exact this.symm)
        have hb2 : c1.val.testBit 2 = !c2.val.testBit 2 := hbf _ _ (by have := hbit_eq 2; rw [h4] at this; exact this.symm)
        rw [xorTree_ext 9 _ (fun v => A v && (dot9 w0 v == c2.val.testBit 0) && (dot9 w1 v == c2.val.testBit 1) && bit9 v r)
          (fun v _ => by dsimp only [fiberP]; rw [hb0, hb1, hb2]; exact hflip2 _ _ _ _ _ _ _ _)]
        exact hdeg2 w0 w1 _ _ hc2_01
    have hbx : ∀ p q : Bool, xor p q = false → p = q := by decide
    exact hbx _ _ hxor0

  have hconst_sum : ∀ c : Fin 8, (fiberL c).foldl (· ^^^ ·) 0 = (fiberL 0).foldl (· ^^^ ·) 0 := by
    intro c
    have h01 := hflip_same 1 0 (Or.inl (by decide))
    have h02 := hflip_same 2 0 (Or.inr (Or.inl (by decide)))
    have h04 := hflip_same 4 0 (Or.inr (Or.inr (by decide)))
    have h32 := hflip_same 3 2 (Or.inl (by decide))
    have h54 := hflip_same 5 4 (Or.inl (by decide))
    have h64 := hflip_same 6 4 (Or.inr (Or.inl (by decide)))
    have h76 := hflip_same 7 6 (Or.inl (by decide))
    match c with
    | ⟨0,_⟩ => rfl | ⟨1,_⟩ => exact h01 | ⟨2,_⟩ => exact h02
    | ⟨3,_⟩ => exact h32.trans h02 | ⟨4,_⟩ => exact h04
    | ⟨5,_⟩ => exact h54.trans h04 | ⟨6,_⟩ => exact h64.trans h04
    | ⟨7,_⟩ => exact h76.trans (h64.trans h04)

  -- Step C: Apply `slot_space_has_empty` on `H = filterTree 9 (fun v => A v && (dot9 w0 v == b0))`!
  let H := filterTree 9 (fun v => A v && (dot9 w0 v == b0))
  have hH_len : H.length ≤ 10 := by
    dsimp only [H]; rw [filterTree_length]; exact hb0_le
  have hH_gram : ∀ x, gramList H x = matVec w0 x := fun x => gramList_half_eq_matVec A hmatch w0 b0 x
  have hH_no_all4 := slot_space_has_empty H (filterTree_nodup 9 _) hH_len w1 w2
    (half_xorSum_zero A hmatch w0 b0)
    (by rw [hH_gram w1, hiso_mv.2.1])
    (by rw [hH_gram w2, hiso_mv.2.2.1])
    (fun x => by rw [hH_gram x, dot9_matVec_symm, hiso_mv.2.1, dot9_zero_right])
    (fun x => by rw [hH_gram x, dot9_matVec_symm, hiso_mv.2.2.1, dot9_zero_right])
    (dualWitness6 w0).1 (dualWitness6 w0).2
    (fun i j => by rw [hH_gram]; exact hdual_any w0 hw0_lt hw0_ne i j)
  -- Therefore some `(d1, d2)` in `H` has `< 2` elements, hence `= 0` (since even!), so ALL fibers have XOR-sum 0!
  have hfiber_sum_zero : ∀ c : Fin 8, (fiberL c).foldl (· ^^^ ·) 0 = 0 := by
    have hex_empty : ∃ c0 : Fin 8, fSz c0 = 0 := by
      apply Classical.byContradiction; intro hnone
      apply hH_no_all4
      intro d1 d2
      let c0 : Fin 8 := ⟨(if b0 then 1 else 0) + (if d1 then 2 else 0) + (if d2 then 4 else 0),
        by cases b0 <;> cases d1 <;> cases d2 <;> decide⟩
      have hne0 : fSz c0 ≠ 0 := fun h0 => hnone ⟨c0, h0⟩
      have hev0 := hf_even c0
      have hge2 : 2 ≤ fSz c0 := by omega
      -- Link `(H.filter (fun v => (dot9 w1 v == d1) && (dot9 w2 v == d2))).length = fSz c0`!
      have hfilt_eq : ∀ (k : Nat) (P Q : Nat → Bool),
          (filterTree k P).filter Q = filterTree k (fun v => P v && Q v) := by
        intro k; induction k with
        | zero => intro P Q; unfold filterTree; cases hP : P 0 <;> cases hQ : Q 0 <;> simp [hP, hQ]
        | succ k ih =>
          intro P Q; simp only [filterTree, List.filter_append, List.filter_map, ih]
          rfl
      have hlen_eq : (H.filter (fun v => (dot9 w1 v == d1) && (dot9 w2 v == d2))).length = fSz c0 := by
        dsimp only [H, fSz, fiberL]
        rw [hfilt_eq, filterTree_length, filterTree_length]
        apply sumTreeNat_ext; intro v _
        have hc0 : c0.val.testBit 0 = b0 ∧ c0.val.testBit 1 = d1 ∧ c0.val.testBit 2 = d2 := by
          dsimp only [c0]; cases b0 <;> cases d1 <;> cases d2 <;> decide
        have hbool : (A v && (dot9 w0 v == b0) && ((dot9 w1 v == d1) && (dot9 w2 v == d2))) = fiberP c0 v := by
          dsimp only [fiberP]; rw [hc0.1, hc0.2.1, hc0.2.2]
          cases A v <;> cases dot9 w0 v == b0 <;> cases dot9 w1 v == d1 <;> cases dot9 w2 v == d2 <;> rfl
        rw [hbool]
      omega
    rcases hex_empty with ⟨c0, hc0⟩
    have hl0 : fiberL c0 = [] := List.eq_nil_of_length_eq_zero hc0
    have hz0 : (fiberL c0).foldl (· ^^^ ·) 0 = 0 := by rw [hl0]; rfl
    intro c
    rw [hconst_sum c, ← hconst_sum c0, hz0]

  -- Step D: Every fiber has size ≠ 2 (`hf_ne2`), total sum `sum8 fSz ≤ 28`, small half `≤ 10`,
  --         AND all 14 half-spaces satisfy `6 + 2 * occHS fSz a b ≤ sumHS fSz a b`!
  have hf_ne2 : ∀ c : Fin 8, fSz c ≠ 2 := fun c =>
    fiber_ne_two (fiberL c) (filterTree_nodup 9 _) (hfiber_sum_zero c)

  -- Clean decomposition of ANY Boolean predicate `Q : Fin 8 → Bool` on fiber indices `c = (w0·v, w1·v, w2·v)`:
  have hfib_sum : ∀ (Q : Fin 8 → Bool),
      let P := fun v => A v && Q ⟨(if dot9 w0 v then 1 else 0) + (if dot9 w1 v then 2 else 0) + (if dot9 w2 v then 4 else 0),
                                   by cases dot9 w0 v <;> cases dot9 w1 v <;> cases dot9 w2 v <;> decide⟩
      (filterTree 9 P).length =
        (if Q 0 then fSz 0 else 0) + (if Q 1 then fSz 1 else 0) +
        (if Q 2 then fSz 2 else 0) + (if Q 3 then fSz 3 else 0) +
        (if Q 4 then fSz 4 else 0) + (if Q 5 then fSz 5 else 0) +
        (if Q 6 then fSz 6 else 0) + (if Q 7 then fSz 7 else 0) ∧
      ∀ x, gramList (filterTree 9 P) x =
        (if Q 0 then gramList (fiberL 0) x else 0) ^^^ (if Q 1 then gramList (fiberL 1) x else 0) ^^^
        (if Q 2 then gramList (fiberL 2) x else 0) ^^^ (if Q 3 then gramList (fiberL 3) x else 0) ^^^
        (if Q 4 then gramList (fiberL 4) x else 0) ^^^ (if Q 5 then gramList (fiberL 5) x else 0) ^^^
        (if Q 6 then gramList (fiberL 6) x else 0) ^^^ (if Q 7 then gramList (fiberL 7) x else 0) := by
    intro Q
    let P := fun v => A v && Q ⟨(if dot9 w0 v then 1 else 0) + (if dot9 w1 v then 2 else 0) + (if dot9 w2 v then 4 else 0),
                                 by cases dot9 w0 v <;> cases dot9 w1 v <;> cases dot9 w2 v <;> decide⟩
    constructor
    · have hif_sum : ∀ (b : Bool) (g : Nat → Nat),
          (if b then sumTreeNat 9 g else 0) = sumTreeNat 9 (fun v => if b then g v else 0) := by
        intro b g; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ k, sumTreeNat k (fun _ => 0) = 0 := by
            intro k; induction k with | zero => rfl | succ k ih => simp [sumTreeNat, ih]
          exact (hz 9).symm
        · simp
      simp only [fSz, fiberL, filterTree_length, hif_sum, ← sumTreeNat_add]
      apply sumTreeNat_ext; intro v _
      have hpt : ∀ (av d0 d1 d2 : Bool),
          (if (av && Q ⟨(if d0 then 1 else 0) + (if d1 then 2 else 0) + (if d2 then 4 else 0),
                        by cases d0 <;> cases d1 <;> cases d2 <;> decide⟩) then 1 else 0) =
          (if Q 0 then if av && (d0 == false) && (d1 == false) && (d2 == false) then 1 else 0 else 0) +
          (if Q 1 then if av && (d0 == true)  && (d1 == false) && (d2 == false) then 1 else 0 else 0) +
          (if Q 2 then if av && (d0 == false) && (d1 == true)  && (d2 == false) then 1 else 0 else 0) +
          (if Q 3 then if av && (d0 == true)  && (d1 == true)  && (d2 == false) then 1 else 0 else 0) +
          (if Q 4 then if av && (d0 == false) && (d1 == false) && (d2 == true)  then 1 else 0 else 0) +
          (if Q 5 then if av && (d0 == true)  && (d1 == false) && (d2 == true)  then 1 else 0 else 0) +
          (if Q 6 then if av && (d0 == false) && (d1 == true)  && (d2 == true)  then 1 else 0 else 0) +
          (if Q 7 then if av && (d0 == true)  && (d1 == true)  && (d2 == true)  then 1 else 0 else 0) := by
        have hif0 : ∀ b : Bool, (if b = true then 0 else 0) = 0 := fun b => by cases b <;> rfl
        have htf : (true == false) = false := rfl
        have hft : (false == true) = false := rfl
        intro av d0 d1 d2
        cases av <;> cases d0 <;> cases d1 <;> cases d2 <;>
          (simp only [Bool.false_and, Bool.true_and, beq_self_eq_true, htf, hft,
                      ↓reduceIte, Bool.false_eq_true, hif0, Nat.add_zero, Nat.zero_add];
           try rfl)
      exact hpt (A v) (dot9 w0 v) (dot9 w1 v) (dot9 w2 v)
    · intro x
      have hlt_lhs : gramList (filterTree 9 P) x < 512 :=
        gramList_lt_512 _ (fun v hv => ((filterTree_mem 9 _ v).mp hv).1) x
      have hlt_c : ∀ c : Fin 8, (if Q c then gramList (fiberL c) x else 0) < 512 := fun c => by
        cases Q c
        · simp
        · exact gramList_lt_512 _ (fun v hv => ((filterTree_mem 9 _ v).mp hv).1) x
      have hlt_rhs :
          (if Q 0 then gramList (fiberL 0) x else 0) ^^^ (if Q 1 then gramList (fiberL 1) x else 0) ^^^
          (if Q 2 then gramList (fiberL 2) x else 0) ^^^ (if Q 3 then gramList (fiberL 3) x else 0) ^^^
          (if Q 4 then gramList (fiberL 4) x else 0) ^^^ (if Q 5 then gramList (fiberL 5) x else 0) ^^^
          (if Q 6 then gramList (fiberL 6) x else 0) ^^^ (if Q 7 then gramList (fiberL 7) x else 0) < 512 :=
        Nat.xor_lt_two_pow (n := 9) (Nat.xor_lt_two_pow (n := 9) (Nat.xor_lt_two_pow (n := 9)
          (Nat.xor_lt_two_pow (n := 9) (Nat.xor_lt_two_pow (n := 9) (Nat.xor_lt_two_pow (n := 9)
            (Nat.xor_lt_two_pow (n := 9) (hlt_c 0) (hlt_c 1)) (hlt_c 2)) (hlt_c 3)) (hlt_c 4))
          (hlt_c 5)) (hlt_c 6)) (hlt_c 7)
      apply nat_eq_of_bit9_eq _ _ hlt_lhs hlt_rhs; intro r
      unfold gramList fiberL
      simp only [bit9_xor]
      have hif_bit : ∀ (b : Bool) (n : Nat), bit9 (if b then n else 0) r = (b && bit9 n r) := by
        intro b n; cases b <;> simp [bit9]
      simp only [hif_bit, bit9_filterTree_xor, ← xorTree_and_const, ← xorTree_xor]
      apply xorTree_ext; intro v _
      have hpt : ∀ (av d0 d1 d2 z : Bool),
          ((av && Q ⟨(if d0 then 1 else 0) + (if d1 then 2 else 0) + (if d2 then 4 else 0),
                     by cases d0 <;> cases d1 <;> cases d2 <;> decide⟩ && z) =
          ((Q 0 && (av && (d0 == false) && (d1 == false) && (d2 == false) && z)) ^^
           (Q 1 && (av && (d0 == true)  && (d1 == false) && (d2 == false) && z)) ^^
           (Q 2 && (av && (d0 == false) && (d1 == true)  && (d2 == false) && z)) ^^
           (Q 3 && (av && (d0 == true)  && (d1 == true)  && (d2 == false) && z)) ^^
           (Q 4 && (av && (d0 == false) && (d1 == false) && (d2 == true)  && z)) ^^
           (Q 5 && (av && (d0 == true)  && (d1 == false) && (d2 == true)  && z)) ^^
           (Q 6 && (av && (d0 == false) && (d1 == true)  && (d2 == true)  && z)) ^^
           (Q 7 && (av && (d0 == true)  && (d1 == true)  && (d2 == true)  && z)))) := by
        have htf : (true == false) = false := rfl
        have hft : (false == true) = false := rfl
        intro av d0 d1 d2 z
        cases av <;> cases d0 <;> cases d1 <;> cases d2 <;>
          (simp only [Bool.false_and, Bool.true_and, Bool.and_false, beq_self_eq_true, htf, hft,
                      Bool.xor_false, Bool.false_xor, ↓reduceIte, Bool.false_eq_true,
                      Nat.add_zero, Nat.zero_add];
           try rfl)
      exact hpt (A v) (dot9 w0 v) (dot9 w1 v) (dot9 w2 v) (dot9 v x && bit9 v r)

  -- Total sum `sum8 fSz = wt512 A ≤ 28`
  have hsum_le28 : sum8 fSz ≤ 28 := by
    have h1 := (hfib_sum (fun _ => true)).1
    have heq : (filterTree 9 (fun v => A v && true)).length = wt512 A := by
      rw [filterTree_length]; unfold wt512; apply sumTreeNat_ext; intro v _; simp
    rw [heq] at h1
    unfold sum8; simp only [↓reduceIte] at h1; omega

  -- Small half `sumHS fSz 1 b0 ≤ 10`
  have hsmall : sumHS fSz 1 false ≤ 10 ∨ sumHS fSz 1 true ≤ 10 := by
    have h1 := (hfib_sum (fun c => dot3 1 c.val == b0)).1
    have heq : (filterTree 9 (fun v => A v && (dot3 1 ((if dot9 w0 v then 1 else 0) + (if dot9 w1 v then 2 else 0) + (if dot9 w2 v then 4 else 0)) == b0))).length = countHalf A w0 b0 := by
      rw [filterTree_length]; unfold countHalf; apply sumTreeNat_ext; intro v _
      cases A v <;> cases dot9 w0 v <;> cases dot9 w1 v <;> cases dot9 w2 v <;> cases b0 <;> rfl
    rw [heq] at h1
    change countHalf A w0 b0 = sumHS fSz 1 b0 at h1
    cases b0
    · left; omega
    · right; omega

  -- All 14 half-space bounds: `6 + 2 * occHS fSz a b ≤ sumHS fSz a b`!
  have hhs_all : ∀ a ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat), ∀ b : Bool,
      6 + 2 * occHS fSz a b ≤ sumHS fSz a b := by
    intro a ha b
    let wa := wCombo w0 w1 w2 a
    have hwa_ok : wa < 512 ∧ wa ≠ 0 := by
      have h7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by simp at ha; omega
      rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have he : wa = w0 := by
          dsimp only [wa, wCombo]
          have : (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧ (1 : Nat).testBit 2 = false := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.xor_zero]
        rw [he]; exact ⟨hw0_lt, hw0_ne⟩
      · have he : wa = w1 := by
          dsimp only [wa, wCombo]
          have : (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧ (2 : Nat).testBit 2 = false := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.xor_zero, Nat.zero_xor]
        rw [he]; exact ⟨hcombos.1, hcombos.2.2.1⟩
      · have he : wa = w0 ^^^ w1 := by
          dsimp only [wa, wCombo]
          have : (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true ∧ (3 : Nat).testBit 2 = false := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.xor_zero]
        rw [he]; exact ⟨Nat.xor_lt_two_pow (n := 9) hw0_lt hcombos.1, hcombos.2.2.2.2.1⟩
      · have he : wa = w2 := by
          dsimp only [wa, wCombo]
          have : (4 : Nat).testBit 0 = false ∧ (4 : Nat).testBit 1 = false ∧ (4 : Nat).testBit 2 = true := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.zero_xor]
        rw [he]; exact ⟨hcombos.2.1, hcombos.2.2.2.1⟩
      · have he : wa = w0 ^^^ w2 := by
          dsimp only [wa, wCombo]
          have : (5 : Nat).testBit 0 = true ∧ (5 : Nat).testBit 1 = false ∧ (5 : Nat).testBit 2 = true := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.xor_zero]
        rw [he]; exact ⟨Nat.xor_lt_two_pow (n := 9) hw0_lt hcombos.2.1, hcombos.2.2.2.2.2.1⟩
      · have he : wa = w1 ^^^ w2 := by
          dsimp only [wa, wCombo]
          have : (6 : Nat).testBit 0 = false ∧ (6 : Nat).testBit 1 = true ∧ (6 : Nat).testBit 2 = true := by decide
          rw [this.1, this.2.1, this.2.2]; simp [Nat.zero_xor]
        rw [he]; exact ⟨Nat.xor_lt_two_pow (n := 9) hcombos.1 hcombos.2.1, hcombos.2.2.2.2.2.2.1⟩
      · have he : wa = w0 ^^^ w1 ^^^ w2 := by
          dsimp only [wa, wCombo]
          have : (7 : Nat).testBit 0 = true ∧ (7 : Nat).testBit 1 = true ∧ (7 : Nat).testBit 2 = true := by decide
          rw [this.1, this.2.1, this.2.2]; simp
        rw [he]; exact ⟨Nat.xor_lt_two_pow (n := 9) (Nat.xor_lt_two_pow (n := 9) hw0_lt hcombos.1) hcombos.2.1,
                        hcombos.2.2.2.2.2.2.2⟩
    -- Concatenate `spanFiber (fiberL c)` for all `c : Fin 8` with `dot3 a c.val == b`!
    let Q : Fin 8 → Bool := fun c => dot3 a c.val == b
    let Lc : Fin 8 → List Nat := fun c => if Q c then spanFiber (fiberL c) else []
    let Lall := Lc 0 ++ Lc 1 ++ Lc 2 ++ Lc 3 ++ Lc 4 ++ Lc 5 ++ Lc 6 ++ Lc 7
    have hLall_len : Lall.length + 2 * occHS fSz a b = sumHS fSz a b := by
      have hlen_c : ∀ (c : Fin 8) (k : Nat), c.val = k →
          (Lc c).length + 2 * (if fSz c != 0 && (dot3 a k == b) then 1 else 0) =
          if dot3 a k == b then fSz c else 0 := by
        intro c k hk; subst hk; dsimp only [Lc, Q]
        by_cases hq : (dot3 a c.val == b) = true
        · simp only [hq, Bool.and_true, ↓reduceIte, spanFiber_length (fiberL c) (hf_even c)]
          change (if fSz c = 0 then 0 else fSz c - 2) + 2 * (if fSz c != 0 then 1 else 0) = fSz c
          have hev_c := hf_even c
          cases hf0 : fSz c with
          | zero => simp
          | succ k => simp; omega
        · have hqf : (dot3 a c.val == b) = false := Bool.eq_false_iff.mpr hq
          simp [hqf]
      dsimp only [Lall]; simp only [List.length_append]
      unfold occHS sumHS
      have := hlen_c 0 0 rfl; have := hlen_c 1 1 rfl; have := hlen_c 2 2 rfl; have := hlen_c 3 3 rfl
      have := hlen_c 4 4 rfl; have := hlen_c 5 5 rfl; have := hlen_c 6 6 rfl; have := hlen_c 7 7 rfl
      omega
    -- If `Lall.length ≤ 5`, `span_lt6_contradiction` fires against `dualWitness6 wa`!
    apply Classical.byContradiction; intro hlt6
    have hle5 : Lall.length ≤ 5 := by omega
    apply span_lt6_contradiction Lall hle5 (fun j => matVec wa ((dualWitness6 wa).1 j)) (dualWitness6 wa).2
      (hdual_any wa hwa_ok.1 hwa_ok.2)
    intro j
    let x := (dualWitness6 wa).1 j
    have hgram_eq : matVec wa x =
        (if Q 0 then gramList (fiberL 0) x else 0) ^^^ (if Q 1 then gramList (fiberL 1) x else 0) ^^^
        (if Q 2 then gramList (fiberL 2) x else 0) ^^^ (if Q 3 then gramList (fiberL 3) x else 0) ^^^
        (if Q 4 then gramList (fiberL 4) x else 0) ^^^ (if Q 5 then gramList (fiberL 5) x else 0) ^^^
        (if Q 6 then gramList (fiberL 6) x else 0) ^^^ (if Q 7 then gramList (fiberL 7) x else 0) := by
      rw [← gramList_half_eq_matVec A hmatch wa b x]
      rw [← (hfib_sum Q).2 x]
      have hflt_ext : ∀ (k : Nat) (P1 P2 : Nat → Bool),
          (∀ v < 2 ^ k, P1 v = P2 v) → filterTree k P1 = filterTree k P2 := by
        intro k; induction k with
        | zero => intro P1 P2 h; unfold filterTree; rw [h 0 (by decide)]
        | succ k ih =>
          intro P1 P2 h; unfold filterTree
          rw [ih P1 P2 (fun v hv => h v (by rw [Nat.pow_succ]; omega)),
              ih (fun v => P1 (v + 2 ^ k)) (fun v => P2 (v + 2 ^ k)) (fun v hv => h (v + 2 ^ k) (by rw [Nat.pow_succ]; omega))]
      congr 1
      apply hflt_ext; intro v _
      dsimp only [Q, wa]; rw [dot9_wCombo]
      have hdot_a : ∀ d0 d1 d2 : Bool,
          xor (xor (a.testBit 0 && d0) (a.testBit 1 && d1)) (a.testBit 2 && d2) =
          dot3 a ((if d0 then 1 else 0) + (if d1 then 2 else 0) + (if d2 then 4 else 0)) := by
        have h7 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by simp at ha; omega
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hdot_a (dot9 w0 v) (dot9 w1 v) (dot9 w2 v)]
    have hspan_c : ∀ c : Fin 8, ∃ k < 2 ^ (Lc c).length,
        (if Q c then gramList (fiberL c) x else 0) = linComb (Lc c) k := by
      intro c; dsimp only [Lc]
      cases Q c
      · exact ⟨0, by simp, rfl⟩
      · exact gramList_zero_sum_even_span (fiberL c) (hf_even c) (hfiber_sum_zero c) x
    have hcomb2 : ∀ (L1 L2 : List Nat) (v1 v2 : Nat),
        (∃ k1 < 2 ^ L1.length, v1 = linComb L1 k1) →
        (∃ k2 < 2 ^ L2.length, v2 = linComb L2 k2) →
        ∃ k < 2 ^ (L1 ++ L2).length, v1 ^^^ v2 = linComb (L1 ++ L2) k := by
      intro L1 L2 v1 v2 ⟨k1, hk1, hv1⟩ ⟨k2, hk2, hv2⟩
      refine ⟨k1 + k2 * 2 ^ L1.length, ?_, ?_⟩
      · rw [List.length_append, Nat.pow_add]
        have h1 : k2 + 1 ≤ 2 ^ L2.length := hk2
        have h2 : (k2 + 1) * 2 ^ L1.length ≤ 2 ^ L2.length * 2 ^ L1.length := Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ L2.length)] at h2
        omega
      · rw [linComb_append L1 L2 k1 k2 hk1, hv1, hv2]
    have h01 := hcomb2 _ _ _ _ (hspan_c 0) (hspan_c 1)
    have h02 := hcomb2 _ _ _ _ h01 (hspan_c 2)
    have h03 := hcomb2 _ _ _ _ h02 (hspan_c 3)
    have h04 := hcomb2 _ _ _ _ h03 (hspan_c 4)
    have h05 := hcomb2 _ _ _ _ h04 (hspan_c 5)
    have h06 := hcomb2 _ _ _ _ h05 (hspan_c 6)
    have h07 := hcomb2 _ _ _ _ h06 (hspan_c 7)
    rwa [hgram_eq]

  exact eight_level_impossible fSz hf_even hf_ne2 hsum_le28 hsmall hhs_all

/-- Main Optimality Theorem for QArena `tcount / mult-3` (GF(2^3) multiplication, T = 29). -/
theorem mult3_tcount_optimal :
    (Accepted witness29 ∧ score witness29 = 29) ∧
    (∀ a : Artifact, Accepted a → 29 ≤ score a) :=
  ⟨witness29_accepted, mult3_tcount_lower⟩

#print axioms mult3_tcount_optimal

end ClearSpring.TCountMult3
