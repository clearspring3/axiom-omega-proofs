/-!
# QArena `pcover / pc2-n20` — Machine-Verified Optimal Pauli Covering Array (`M = 15`)

* **Board / Instance:** `pcover / pc2-n20` (20 qubits, strength 2, Pauli bases `{X, Y, Z}`)
* **Exact Optimum:** `15` measurement settings (`CAN(2, 20, 3) = 15`)
* **Lean Version:** Lean `v4.36.0` (standard `Init` library only — zero Mathlib, zero `sorry`, zero `native_decide`)
* **Axioms:** strictly `[propext, Classical.choice, Quot.sound]`

## Proof Overview (Zero-Search Algebraic Sum-of-Squares Theorem)
Classical lower bounds for `CAN(2, k, 3) = 15` (such as `CAN(2, 11, 3) = 15` in
Kokkala–Meagher–Naserasr–Nurmela–Östergård–Stevens 2020) rely on exhaustive backtrack search.
Here we give a **completely search-free, universal integer Sum-of-Squares (Delsarte/Johnson-scheme)
proof** that NO strength-2 covering array `CA(14; 2, 20, 3)` exists — in fact proving `k ≤ 17`
for all `CA(14; 2, k, 3)` simultaneously across all 5 possible column frequency profiles
`(3,3,8), (3,4,7), (3,5,6), (4,4,6), (4,5,5)`.

1. **Padding & Frequency Floor:** Any accepted `≤ 14`-row array pads (by duplicating row 0) to
   a 14-row covering array `M : Fin 20 → Fin 14 → Fin 3`. Because every pair of columns covers
   all 9 symbol pairs, every symbol `0, 1, 2` appears at least 3 times in every column.
2. **Explicit Johnson-Scheme Integer Features:** Each column `c` with symbol counts `(n0, n1, n2)`
   (`n_a ≥ 3, n0 + n1 + n2 = 14`) defines two explicit integer tensors:
   * Pair tensor `f_c : Fin 14 → Fin 14 → Int` (rescaled `J(14, 2)` harmonic projection `V_77`
     using `vP = [12, 9, 4, -1, -3, -5]`).
   * Triple tensor `g_c : Fin 14 → Fin 14 → Fin 14 → Int` (rescaled `J(14, 3)` harmonic
     projection `V_273` using `vT = [-14, -9, -2, -4, -6, -5, 2]`).
3. **Ordered-Tuple Sum-of-Squares Expansion:**
   ```
   0 ≤ 3 * ∑_{r ≠ s} (∑_c f_c(r, s))^2 + ∑_{r, s, t distinct} (∑_c g_c(r, s, t))^2
     = ∑_c Self(c) + ∑_{c1 ≠ c2} Cross(c1, c2).
   ```
   By elementary inclusion-exclusion and distributivity, `Self(c)` depends only on `(n0, n1, n2)`
   and `Cross(c1, c2)` depends only on the `3 × 3` contingency table `M_{a,b} ≥ 1` (`∑ M = 14`).
4. **Exhaustive Kernel Check over All 21 Profiles & All 1,287 Contingency Tables:**
   * For all 21 ordered triples `(n0, n1, n2) ≥ 3` summing to 14: `Self ≤ 118143744`.
   * For all `C(13, 8) = 1,287` ordered 9-tuples `M_{a,b} ≥ 1` summing to 14: `Cross ≤ -6953328`.
   * For `k = 20`: `0 ≤ 20 * 118143744 + 20 * 19 * (-6953328) = -279389760 < 0`, contradiction!
-/

namespace ClearSpring.PCover20

-- ============================================================================
-- 1. Exact QArena `pcover / pc2-n20` Verifier Specification & 15-Row Witness
-- ============================================================================

abbrev Artifact := List String

def validPauliChar (c : Char) : Bool :=
  c == 'X' || c == 'Y' || c == 'Z'

def charAtStr (s : String) (i : Nat) : Char :=
  (s.toList.getD i ' ')

def validRow (s : String) : Bool :=
  s.length == 20 && s.toList.all validPauliChar

def rowCoversPair (s : String) (i j : Nat) (p q : Char) : Bool :=
  charAtStr s i == p && charAtStr s j == q

def Accepted (a : Artifact) : Prop :=
  (∀ s ∈ a, validRow s = true) ∧
  (∀ i j : Fin 20, i.val < j.val →
    ∀ p ∈ (['X', 'Y', 'Z'] : List Char), ∀ q ∈ (['X', 'Y', 'Z'] : List Char),
      ∃ s ∈ a, rowCoversPair s i.val j.val p q = true)

def score (a : Artifact) : Nat := a.length

/-- Verified 15-setting `CA(15; 2, 20, 3)` (QArena `pcover / pc2-n20` record). -/
def witness15 : Artifact :=
  [ "ZXXXZXXZYZXZYZXXXXXY"
  , "ZZXYZZZXZZXXXXZZZZYZ"
  , "ZYXYXYXYXYZXZYXXXXZZ"
  , "XXYZZXYXYYZYZXXZZZZY"
  , "XZZXYXZZXZZXYYYZYXZX"
  , "XYZXXXYZZXYZZYZXZZYZ"
  , "YXZYZXZYYXYXXYXYYYYY"
  , "XXYYYYZZZYXZYZZYXYZZ"
  , "YYZZZYXXXYYZYXYZXZYX"
  , "YYYZXZZXYZXYZYYXYYXZ"
  , "YZXZXZYZZXYYXXYYXXZY"
  , "ZXZYXZYYXXXYYZYZZYXX"
  , "XZXXYZXYZYZZXXXXYYXX"
  , "ZYYZYYYYXZYXXZZYYZXY"
  , "YZYXYYXXYXZYZZZYZXYX"
  ]

def checkWitness (a : Artifact) : Bool :=
  a.all validRow &&
  (List.finRange 20).all (fun i =>
    (List.finRange 20).all (fun j =>
      if i.val < j.val then
        (['X', 'Y', 'Z'] : List Char).all (fun p =>
          (['X', 'Y', 'Z'] : List Char).all (fun q =>
            a.any (fun s => rowCoversPair s i.val j.val p q)))
      else true))

theorem checkWitness_ok : checkWitness witness15 = true := by decide

theorem witness15_accepted : Accepted witness15 ∧ score witness15 = 15 := by
  have h := checkWitness_ok
  unfold checkWitness at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨⟨fun s hs => h.1 s hs, ?_⟩, rfl⟩
  intro i j hij p hp q hq
  have h2 := h.2 i (List.mem_finRange i) j (List.mem_finRange j)
  simp only [hij, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p hp
  have h4 := List.all_eq_true.mp h3 q hq
  rcases List.any_eq_true.mp h4 with ⟨s, hs, hcov⟩
  exact ⟨s, hs, hcov⟩

-- ============================================================================
-- 2. Finite Sums over `Fin n` (Init-only, Zero Mathlib)
-- ============================================================================

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc x => acc + f x) 0

def sumFinNat {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc x => acc + f x) 0

theorem beq_comm_fin {n : Nat} (a b : Fin n) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem foldl_ext_fn {α β : Type} (l : List α) (f g : β → α → β) (z : β)
    (h : ∀ acc x, f acc x = g acc x) :
    l.foldl f z = l.foldl g z := by
  induction l generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h z x]
    exact ih (g z x)

theorem foldl_int_add_init {α : Type} (l : List α) (f : α → Int) (z : Int) :
    l.foldl (fun acc x => acc + f x) z = z + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (z + f x), ih (f x), Int.add_assoc]

theorem foldl_int_add_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 = f x + xs.foldl (fun acc y => acc + f y) 0 := by
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_int_add_init xs f (f x)

theorem foldl_int_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons, foldl_int_add_cons, ih]; omega

theorem foldl_int_sub {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons, foldl_int_add_cons, ih]; omega

theorem foldl_int_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons, ih, Int.mul_add]

theorem foldl_int_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + f x * c) 0 = l.foldl (fun acc x => acc + f x) 0 * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons, ih, Int.add_mul]

theorem foldl_int_ext {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons, h x (List.Mem.head _),
        ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem foldl_int_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem foldl_int_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, foldl_int_add_cons]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem foldl_int_const {α : Type} (l : List α) (c : Int) :
    l.foldl (fun acc _ => acc + c) 0 = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_int_add_cons, ih, List.length_cons]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul, Int.add_comm]

theorem foldl_int_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    l1.foldl (fun acc a => acc + l2.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
    l2.foldl (fun acc b => acc + l1.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    induction l2 with
    | nil => rfl
    | cons b bs ih2 => rw [foldl_int_add_cons, Int.zero_add, ← ih2]
  | cons a as ih =>
    rw [foldl_int_add_cons, ih]
    rw [← foldl_int_add]
    apply foldl_int_ext; intro b _
    rw [foldl_int_add_cons]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  foldl_int_add _ f g

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun x => f x - g x) = sumFin f - sumFin g :=
  foldl_int_sub _ f g

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun x => c * f x) = c * sumFin f :=
  foldl_int_mul_left _ c f

theorem sumFin_mul_right {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun x => f x * c) = sumFin f * c :=
  foldl_int_mul_right _ c f

theorem sumFin_ext {n : Nat} (f g : Fin n → Int) (h : ∀ x, f x = g x) :
    sumFin f = sumFin g :=
  foldl_int_ext _ f g (fun x _ => h x)

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumFin f :=
  foldl_int_nonneg _ f (fun x _ => h x)

theorem sumFin_le {n : Nat} (f g : Fin n → Int) (h : ∀ x, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  foldl_int_le _ f g (fun x _ => h x)

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin (n := n) (fun _ => c) = (n : Int) * c := by
  unfold sumFin; rw [foldl_int_const, List.length_finRange]

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) :=
  foldl_int_swap _ _ f

theorem sumFin_sq {n : Nat} (f : Fin n → Int) :
    sumFin f * sumFin f = sumFin (fun i => sumFin (fun j => f i * f j)) := by
  rw [← sumFin_mul_right]
  apply sumFin_ext; intro i
  rw [← sumFin_mul_left]

theorem sumFin_indicator {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin (fun x => if x == a then f x else 0) = f a := by
  unfold sumFin
  have hmem : a ∈ List.finRange n := List.mem_finRange a
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc x => acc + if x == a then f x else 0) 0 = if a ∈ l then f a else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd'
      have hnc := List.nodup_cons.mp hnd'
      rw [foldl_int_add_cons, ih hnc.2]
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ xs := hnc.1
        simp [hnot]
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        have hmem_cons : (a ∈ x :: xs) ↔ (a ∈ xs) := by simp [Ne.symm hxa]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.zero_add, hmem_cons]
  rw [hgen _ hnd]; simp [hmem]

theorem sumFin_group {n m : Nat} (tag : Fin n → Fin m) (val : Fin m → Int) :
    sumFin (fun r => val (tag r)) =
    sumFin (fun k => sumFin (fun r => if tag r == k then (1 : Int) else 0) * val k) := by
  have hpt : ∀ r : Fin n, val (tag r) = sumFin (fun k => if tag r == k then val k else 0) := by
    intro r
    rw [← sumFin_indicator (tag r) val]
    apply sumFin_ext; intro k
    rw [beq_comm_fin (tag r) k]
  rw [sumFin_ext _ _ hpt, sumFin_swap]
  apply sumFin_ext; intro k
  rw [← sumFin_mul_right]
  apply sumFin_ext; intro r
  cases tag r == k <;> simp

theorem sumFin_split_diag {n : Nat} (h : Fin n → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => if i != j then h i j else 0)) =
    sumFin (fun i => sumFin (fun j => h i j)) - sumFin (fun i => h i i) := by
  rw [← sumFin_sub]
  apply sumFin_ext; intro i
  have h1 : sumFin (fun j => if i != j then h i j else 0) + h i i = sumFin (fun j => h i j) := by
    have hi := sumFin_indicator i (fun j => h i j)
    rw [← hi, ← sumFin_add]
    apply sumFin_ext; intro j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i != j) = true := bne_iff_ne.mpr hij
      have hbeq : (j == i) = false := beq_false_of_ne (Ne.symm hij)
      simp [hne, hbeq]
  omega

theorem sumFin_split_distinct3 {n : Nat} (h : Fin n → Fin n → Fin n → Int) :
    sumFin (fun r => sumFin (fun s => sumFin (fun t =>
      if r != s && r != t && s != t then h r s t else 0))) =
    sumFin (fun r => sumFin (fun s => sumFin (fun t => h r s t))) -
    sumFin (fun r => sumFin (fun t => h r r t)) -
    sumFin (fun r => sumFin (fun s => h r s r)) -
    sumFin (fun r => sumFin (fun s => h r s s)) +
    2 * sumFin (fun r => h r r r) := by
  have hpt : ∀ r s t : Fin n,
      (if r != s && r != t && s != t then h r s t else 0) =
      h r s t - (if r == s then h r s t else 0) - (if r == t then h r s t else 0) -
      (if s == t then h r s t else 0) + 2 * (if r == s && s == t then h r s t else 0) := by
    intro r s t
    by_cases hrs : r = s <;> by_cases hrt : r = t <;> by_cases hst : s = t
    · subst hrs; subst hrt; simp; omega
    · subst hrs; subst hrt; exact absurd rfl hst
    · subst hrs; exact absurd hst hrt
    · subst hrs; simp [beq_false_of_ne hrt]
    · subst hrt; exact absurd hst.symm hrs
    · subst hrt; simp [hrs, hst]
    · subst hst; simp [hrs]
    · simp [bne_iff_ne.mpr hrs, bne_iff_ne.mpr hrt, bne_iff_ne.mpr hst,
            beq_false_of_ne hrs, beq_false_of_ne hrt, beq_false_of_ne hst]
  have heq1 : sumFin (fun r => sumFin (fun s => sumFin (fun t =>
      if r != s && r != t && s != t then h r s t else 0))) =
      sumFin (fun r => sumFin (fun s => sumFin (fun t => h r s t))) -
      sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == s then h r s t else 0))) -
      sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == t then h r s t else 0))) -
      sumFin (fun r => sumFin (fun s => sumFin (fun t => if s == t then h r s t else 0))) +
      2 * sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == s && s == t then h r s t else 0))) := by
    rw [sumFin_ext _ _ (fun r => sumFin_ext _ _ (fun s => sumFin_ext _ _ (fun t => hpt r s t)))]
    simp only [sumFin_add, sumFin_sub, sumFin_mul_left]
  rw [heq1]
  have h1 : sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == s then h r s t else 0))) =
      sumFin (fun r => sumFin (fun t => h r r t)) := by
    apply sumFin_ext; intro r; rw [sumFin_swap]; apply sumFin_ext; intro t
    rw [← sumFin_indicator r (fun s => h r s t)]
    apply sumFin_ext; intro s; rw [beq_comm_fin r s]
  have h2 : sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == t then h r s t else 0))) =
      sumFin (fun r => sumFin (fun s => h r s r)) := by
    apply sumFin_ext; intro r; apply sumFin_ext; intro s
    rw [← sumFin_indicator r (fun t => h r s t)]
    apply sumFin_ext; intro t; rw [beq_comm_fin r t]
  have h3 : sumFin (fun r => sumFin (fun s => sumFin (fun t => if s == t then h r s t else 0))) =
      sumFin (fun r => sumFin (fun s => h r s s)) := by
    apply sumFin_ext; intro r; apply sumFin_ext; intro s
    rw [← sumFin_indicator s (fun t => h r s t)]
    apply sumFin_ext; intro t; rw [beq_comm_fin s t]
  have h4 : sumFin (fun r => sumFin (fun s => sumFin (fun t => if r == s && s == t then h r s t else 0))) =
      sumFin (fun r => h r r r) := by
    apply sumFin_ext; intro r
    have hinner : ∀ s : Fin n, sumFin (fun t => if r == s && s == t then h r s t else 0) =
        if s == r then h r s s else 0 := by
      intro s
      by_cases hrs : r = s
      · subst hrs
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        rw [← sumFin_indicator r (fun t => h r r t)]
        apply sumFin_ext; intro t; rw [beq_comm_fin r t]
      · simp only [beq_false_of_ne hrs, beq_false_of_ne (Ne.symm hrs), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_const]; simp
    rw [sumFin_ext _ _ hinner, sumFin_indicator r (fun s => h r s s)]
  rw [h1, h2, h3, h4]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [this]; exact Int.mul_nonneg h' h'

-- ============================================================================
-- 3. Explicit Johnson-Scheme Integer Features & Kernel-Verified Bounds
-- ============================================================================

def vP (sz : Nat) : Int :=
  match sz with
  | 3 => 12
  | 4 => 9
  | 5 => 4
  | 6 => -1
  | 7 => -3
  | 8 => -5
  | _ => 0

def vT (sz : Nat) : Int :=
  match sz with
  | 3 => -14
  | 4 => -9
  | 5 => -2
  | 6 => -4
  | 7 => -6
  | 8 => -5
  | _ => 0

def vT_diff : Int := 2

def szOf (n0 n1 n2 : Nat) (a : Fin 3) : Nat :=
  match a with
  | ⟨0, _⟩ => n0
  | ⟨1, _⟩ => n1
  | ⟨2, _⟩ => n2

/-- Rescaled `J(14, 2)` harmonic feature `fPair` on color pair `(a, b)`. -/
def fPair (n0 n1 n2 : Nat) (a b : Fin 3) : Int :=
  let d0 : Int := ((n0 : Int) - 1) * vP n0
  let d1 : Int := ((n1 : Int) - 1) * vP n1
  let d2 : Int := ((n2 : Int) - 1) * vP n2
  let d : Fin 3 → Int := fun c => match c with | ⟨0,_⟩ => d0 | ⟨1,_⟩ => d1 | ⟨2,_⟩ => d2
  let S : Int := ((n0 * (n0 - 1) / 2 : Nat) : Int) * vP n0 +
                 ((n1 * (n1 - 1) / 2 : Nat) : Int) * vP n1 +
                 ((n2 * (n2 - 1) / 2 : Nat) : Int) * vP n2
  let x : Int := if a == b then vP (szOf n0 n1 n2 a) else 0
  156 * x - 13 * (d a + d b) + 2 * S

/-- Rescaled `J(14, 3)` harmonic feature `gTriple` on color triple `(a, b, c)`. -/
def gTriple (n0 n1 n2 : Nat) (a b c : Fin 3) : Int :=
  let p : Fin 3 → Fin 3 → Int := fun u v =>
    if u == v then ((szOf n0 n1 n2 u : Int) - 2) * vT (szOf n0 n1 n2 u)
    else
      let other : Nat :=
        if (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) then n2
        else if (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) then n1
        else n0
      (other : Int) * vT_diff
  let d0 : Int := (((n0 - 1) * (n0 - 2) / 2 : Nat) : Int) * vT n0 + (n1 * n2 : Nat) * vT_diff
  let d1 : Int := (((n1 - 1) * (n1 - 2) / 2 : Nat) : Int) * vT n1 + (n2 * n0 : Nat) * vT_diff
  let d2 : Int := (((n2 - 1) * (n2 - 2) / 2 : Nat) : Int) * vT n2 + (n0 * n1 : Nat) * vT_diff
  let d : Fin 3 → Int := fun u => match u with | ⟨0,_⟩ => d0 | ⟨1,_⟩ => d1 | ⟨2,_⟩ => d2
  let S : Int := ((n0 * (n0 - 1) * (n0 - 2) / 6 : Nat) : Int) * vT n0 +
                 ((n1 * (n1 - 1) * (n1 - 2) / 6 : Nat) : Int) * vT n1 +
                 ((n2 * (n2 - 1) * (n2 - 2) / 6 : Nat) : Int) * vT n2 +
                 ((n0 * n1 * n2 : Nat) : Int) * vT_diff
  let y : Int :=
    if a == b && b == c then vT (szOf n0 n1 n2 a)
    else if a != b && a != c && b != c then vT_diff
    else 0
  220 * y - 22 * (p a b + p a c + p b c) + 4 * (d a + d b + d c) - S

/-- Ordered-pair + ordered-triple self-contribution for a column with counts `(n0, n1, n2)`. -/
def selfVal (n0 n1 n2 : Nat) : Int :=
  let ns : Fin 3 → Int := fun a => (szOf n0 n1 n2 a : Int)
  let pairAll := sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
    ns a * ns b * (fPair n0 n1 n2 a b * fPair n0 n1 n2 a b)))
  let pairDiag := sumFin (fun a : Fin 3 =>
    ns a * (fPair n0 n1 n2 a a * fPair n0 n1 n2 a a))
  let triAll := sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 => sumFin (fun c : Fin 3 =>
    ns a * ns b * ns c * (gTriple n0 n1 n2 a b c * gTriple n0 n1 n2 a b c))))
  let triEq12 := sumFin (fun a : Fin 3 => sumFin (fun c : Fin 3 =>
    ns a * ns c * (gTriple n0 n1 n2 a a c * gTriple n0 n1 n2 a a c)))
  let triEq13 := sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
    ns a * ns b * (gTriple n0 n1 n2 a b a * gTriple n0 n1 n2 a b a)))
  let triEq23 := sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
    ns a * ns b * (gTriple n0 n1 n2 a b b * gTriple n0 n1 n2 a b b)))
  let triEqAll := sumFin (fun a : Fin 3 =>
    ns a * (gTriple n0 n1 n2 a a a * gTriple n0 n1 n2 a a a))
  3 * (pairAll - pairDiag) + (triAll - triEq12 - triEq13 - triEq23 + 2 * triEqAll)

def cellA (u : Fin 9) : Fin 3 := ⟨u.val / 3, by omega⟩
def cellB (u : Fin 9) : Fin 3 := ⟨u.val % 3, by omega⟩

/-- Ordered-pair + ordered-triple cross-contribution for a `3 × 3` contingency table `M : Fin 9 → Nat`. -/
def crossVal (M : Fin 9 → Nat) : Int :=
  let n0 := M 0 + M 1 + M 2
  let n1 := M 3 + M 4 + M 5
  let n2 := M 6 + M 7 + M 8
  let m0 := M 0 + M 3 + M 6
  let m1 := M 1 + M 4 + M 7
  let m2 := M 2 + M 5 + M 8
  let fp (u v : Fin 9) : Int := fPair n0 n1 n2 (cellA u) (cellA v) * fPair m0 m1 m2 (cellB u) (cellB v)
  let gt (u v w : Fin 9) : Int :=
    gTriple n0 n1 n2 (cellA u) (cellA v) (cellA w) * gTriple m0 m1 m2 (cellB u) (cellB v) (cellB w)
  let mu (u : Fin 9) : Int := (M u : Int)
  let pairAll := sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => mu u * mu v * fp u v))
  let pairDiag := sumFin (fun u : Fin 9 => mu u * fp u u)
  let triAll := sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
    mu u * mu v * mu w * gt u v w)))
  let triEq12 := sumFin (fun u : Fin 9 => sumFin (fun w : Fin 9 => mu u * mu w * gt u u w))
  let triEq13 := sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => mu u * mu v * gt u v u))
  let triEq23 := sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => mu u * mu v * gt u v v))
  let triEqAll := sumFin (fun u : Fin 9 => mu u * gt u u u)
  3 * (pairAll - pairDiag) + (triAll - triEq12 - triEq13 - triEq23 + 2 * triEqAll)

def checkAllSelf : Bool :=
  (List.range 6).all (fun d0 =>
    (List.range 6).all (fun d1 =>
      if d0 + d1 ≤ 5 then
        let n0 := d0 + 3
        let n1 := d1 + 3
        let n2 := (5 - d0 - d1) + 3
        decide (selfVal n0 n1 n2 ≤ 118143744)
      else true))

theorem all_self_bound_ok : checkAllSelf = true := by decide

theorem selfVal_le (n0 n1 n2 : Nat) (h0 : 3 ≤ n0) (h1 : 3 ≤ n1) (h2 : 3 ≤ n2)
    (hsum : n0 + n1 + n2 = 14) : selfVal n0 n1 n2 ≤ 118143744 := by
  have h := all_self_bound_ok
  unfold checkAllSelf at h
  have h1' := List.all_eq_true.mp h (n0 - 3) (List.mem_range.mpr (by omega))
  have h2' := List.all_eq_true.mp h1' (n1 - 3) (List.mem_range.mpr (by omega))
  have hle : (n0 - 3) + (n1 - 3) ≤ 5 := by omega
  simp only [hle, ↓reduceIte, decide_eq_true_eq] at h2'
  have e0 : n0 - 3 + 3 = n0 := by omega
  have e1 : n1 - 3 + 3 = n1 := by omega
  have e2 : 5 - (n0 - 3) - (n1 - 3) + 3 = n2 := by omega
  rwa [e0, e1, e2] at h2'

theorem fPair_symm (n0 n1 n2 : Nat) (a b : Fin 3) :
    fPair n0 n1 n2 a b = fPair n0 n1 n2 b a := by
  match a, b with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
  | ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨1,_⟩ =>
    simp [fPair]; omega

theorem gTriple_symm12 (n0 n1 n2 : Nat) (a b c : Fin 3) :
    gTriple n0 n1 n2 a b c = gTriple n0 n1 n2 b a c := by
  match a, b, c with
  | ⟨0,_⟩, ⟨0,_⟩, _ | ⟨1,_⟩, ⟨1,_⟩, _ | ⟨2,_⟩, ⟨2,_⟩, _ => rfl
  | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩
  | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩
  | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩
  | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
  | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩
  | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩ =>
    simp [gTriple, szOf]; omega

theorem gTriple_symm23 (n0 n1 n2 : Nat) (a b c : Fin 3) :
    gTriple n0 n1 n2 a b c = gTriple n0 n1 n2 a c b := by
  match a, b, c with
  | _, ⟨0,_⟩, ⟨0,_⟩ | _, ⟨1,_⟩, ⟨1,_⟩ | _, ⟨2,_⟩, ⟨2,_⟩ => rfl
  | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩
  | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩
  | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
  | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩
  | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩
  | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ =>
    simp [gTriple, szOf]; omega

theorem sumFin3_eq (f : Fin 3 → Int) : sumFin f = f 0 + f 1 + f 2 := by
  unfold sumFin; simp [List.finRange]

theorem sumFin9_eq (f : Fin 9 → Int) :
    sumFin f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  unfold sumFin; simp [List.finRange]

/-- Harmonic centering of `fPair` and `gTriple` across all 21 valid column profiles `(n0, n1, n2)`. -/
def checkCentering : Bool :=
  (List.range 6).all (fun d0 =>
    (List.range 6).all (fun d1 =>
      if d0 + d1 ≤ 5 then
        let n0 := d0 + 3; let n1 := d1 + 3; let n2 := (5 - d0 - d1) + 3
        (List.finRange 3).all (fun a =>
          decide ((n0 : Int) * fPair n0 n1 n2 a 0 + (n1 : Int) * fPair n0 n1 n2 a 1 +
                  (n2 : Int) * fPair n0 n1 n2 a 2 - fPair n0 n1 n2 a a = 0)) &&
        (List.finRange 3).all (fun a =>
          (List.finRange 3).all (fun b =>
            decide ((n0 : Int) * gTriple n0 n1 n2 a b 0 + (n1 : Int) * gTriple n0 n1 n2 a b 1 +
                    (n2 : Int) * gTriple n0 n1 n2 a b 2 - gTriple n0 n1 n2 a b a - gTriple n0 n1 n2 a b b = 0)))
      else true))

theorem centering_ok : checkCentering = true := by decide

theorem fPair_row_sum_zero (n0 n1 n2 : Nat) (h0 : 3 ≤ n0) (h1 : 3 ≤ n1) (h2 : 3 ≤ n2)
    (hsum : n0 + n1 + n2 = 14) (a : Fin 3) :
    (n0 : Int) * fPair n0 n1 n2 a 0 + (n1 : Int) * fPair n0 n1 n2 a 1 +
    (n2 : Int) * fPair n0 n1 n2 a 2 - fPair n0 n1 n2 a a = 0 := by
  have h := centering_ok; unfold checkCentering at h
  have h1' := List.all_eq_true.mp h (n0 - 3) (List.mem_range.mpr (by omega))
  have h2' := List.all_eq_true.mp h1' (n1 - 3) (List.mem_range.mpr (by omega))
  have hle : (n0 - 3) + (n1 - 3) ≤ 5 := by omega
  simp only [hle, ↓reduceIte, Bool.and_eq_true] at h2'
  have ha := List.all_eq_true.mp h2'.1 a (List.mem_finRange a)
  simp only [decide_eq_true_eq] at ha
  have e0 : n0 - 3 + 3 = n0 := by omega
  have e1 : n1 - 3 + 3 = n1 := by omega
  have e2 : 5 - (n0 - 3) - (n1 - 3) + 3 = n2 := by omega
  rwa [e0, e1, e2] at ha

theorem gTriple_pair_sum_zero (n0 n1 n2 : Nat) (h0 : 3 ≤ n0) (h1 : 3 ≤ n1) (h2 : 3 ≤ n2)
    (hsum : n0 + n1 + n2 = 14) (a b : Fin 3) :
    (n0 : Int) * gTriple n0 n1 n2 a b 0 + (n1 : Int) * gTriple n0 n1 n2 a b 1 +
    (n2 : Int) * gTriple n0 n1 n2 a b 2 - gTriple n0 n1 n2 a b a - gTriple n0 n1 n2 a b b = 0 := by
  have h := centering_ok; unfold checkCentering at h
  have h1' := List.all_eq_true.mp h (n0 - 3) (List.mem_range.mpr (by omega))
  have h2' := List.all_eq_true.mp h1' (n1 - 3) (List.mem_range.mpr (by omega))
  have hle : (n0 - 3) + (n1 - 3) ≤ 5 := by omega
  simp only [hle, ↓reduceIte, Bool.and_eq_true] at h2'
  have ha := List.all_eq_true.mp h2'.2 a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  simp only [decide_eq_true_eq] at hb
  have e0 : n0 - 3 + 3 = n0 := by omega
  have e1 : n1 - 3 + 3 = n1 := by omega
  have e2 : 5 - (n0 - 3) - (n1 - 3) + 3 = n2 := by omega
  rwa [e0, e1, e2] at hb

/-- Closed-form harmonic-orthogonality evaluator for `crossVal` (zero nested loops!). -/
def crossFast (m0 m1 m2 m3 m4 m5 m6 m7 m8 : Nat) : Int :=
  let n0 := m0 + m1 + m2; let n1 := m3 + m4 + m5; let n2 := m6 + m7 + m8
  let c0 := m0 + m3 + m6; let c1 := m1 + m4 + m7; let c2 := m2 + m5 + m8
  let vp0 := vP c0; let vp1 := vP c1; let vp2 := vP c2
  let d2P0 : Int := ((c0 : Int) - 1) * vp0
  let d2P1 : Int := ((c1 : Int) - 1) * vp1
  let d2P2 : Int := ((c2 : Int) - 1) * vp2
  let S2P : Int := ((c0 * (c0 - 1) / 2 : Nat) : Int) * vp0 +
                   ((c1 * (c1 - 1) / 2 : Nat) : Int) * vp1 +
                   ((c2 * (c2 - 1) / 2 : Nat) : Int) * vp2
  let pRow (a0 a1 a2 na : Nat) : Int :=
    let i0 : Int := a0; let i1 : Int := a1; let i2 : Int := a2; let ina : Int := na
    156 * vP na * (
      156 * (i0 * (i0 - 1) * vp0 + i1 * (i1 - 1) * vp1 + i2 * (i2 - 1) * vp2)
      - 26 * (ina - 1) * (i0 * d2P0 + i1 * d2P1 + i2 * d2P2)
      + 2 * ina * (ina - 1) * S2P)
  let pSum := pRow m0 m1 m2 n0 + pRow m3 m4 m5 n1 + pRow m6 m7 m8 n2
  let vt0 := vT c0; let vt1 := vT c1; let vt2 := vT c2
  let p200 : Int := ((c0 : Int) - 2) * vt0
  let p211 : Int := ((c1 : Int) - 2) * vt1
  let p222 : Int := ((c2 : Int) - 2) * vt2
  let p201 : Int := (c2 : Int) * 2
  let p202 : Int := (c1 : Int) * 2
  let p212 : Int := (c0 : Int) * 2
  let d2T0 : Int := (((c0 - 1) * (c0 - 2) / 2 : Nat) : Int) * vt0 + ((c1 * c2 : Nat) : Int) * 2
  let d2T1 : Int := (((c1 - 1) * (c1 - 2) / 2 : Nat) : Int) * vt1 + ((c2 * c0 : Nat) : Int) * 2
  let d2T2 : Int := (((c2 - 1) * (c2 - 2) / 2 : Nat) : Int) * vt2 + ((c0 * c1 : Nat) : Int) * 2
  let S2T : Int := ((c0 * (c0 - 1) * (c0 - 2) / 6 : Nat) : Int) * vt0 +
                   ((c1 * (c1 - 1) * (c1 - 2) / 6 : Nat) : Int) * vt1 +
                   ((c2 * (c2 - 1) * (c2 - 2) / 6 : Nat) : Int) * vt2 +
                   ((c0 * c1 * c2 : Nat) : Int) * 2
  let tRow (a0 a1 a2 na : Nat) : Int :=
    let i0 : Int := a0; let i1 : Int := a1; let i2 : Int := a2; let ina : Int := na
    let sy := i0 * (i0 - 1) * (i0 - 2) * vt0 + i1 * (i1 - 1) * (i1 - 2) * vt1 +
              i2 * (i2 - 1) * (i2 - 2) * vt2 + 12 * i0 * i1 * i2
    let sp := i0 * (i0 - 1) * p200 + i1 * (i1 - 1) * p211 + i2 * (i2 - 1) * p222 +
              2 * i0 * i1 * p201 + 2 * i0 * i2 * p202 + 2 * i1 * i2 * p212
    let sd := i0 * d2T0 + i1 * d2T1 + i2 * d2T2
    220 * vT na * (220 * sy - 66 * (ina - 2) * sp + 12 * (ina - 1) * (ina - 2) * sd - ina * (ina - 1) * (ina - 2) * S2T)
  let r00 : Int := m0; let r01 : Int := m1; let r02 : Int := m2
  let r10 : Int := m3; let r11 : Int := m4; let r12 : Int := m5
  let r20 : Int := m6; let r21 : Int := m7; let r22 : Int := m8
  let in0 : Int := n0; let in1 : Int := n1; let in2 : Int := n2
  let sy_d := r00 * r10 * r20 * vt0 + r01 * r11 * r21 * vt1 + r02 * r12 * r22 * vt2 +
              (r00 * (r11 * r22 + r12 * r21) + r01 * (r10 * r22 + r12 * r20) + r02 * (r10 * r21 + r11 * r20)) * 2
  let pd (u0 u1 u2 v0 v1 v2 : Int) : Int :=
    u0 * v0 * p200 + u1 * v1 * p211 + u2 * v2 * p222 +
    (u0 * v1 + u1 * v0) * p201 + (u0 * v2 + u2 * v0) * p202 + (u1 * v2 + u2 * v1) * p212
  let sp_d := pd r00 r01 r02 r10 r11 r12 * in2 + pd r00 r01 r02 r20 r21 r22 * in1 + pd r10 r11 r12 r20 r21 r22 * in0
  let sd_d := (r00 * d2T0 + r01 * d2T1 + r02 * d2T2) * in1 * in2 +
              (r10 * d2T0 + r11 * d2T1 + r12 * d2T2) * in0 * in2 +
              (r20 * d2T0 + r21 * d2T1 + r22 * d2T2) * in0 * in1
  let tDist := 2640 * (220 * sy_d - 22 * sp_d + 4 * sd_d - in0 * in1 * in2 * S2T)
  let tSum := tRow m0 m1 m2 n0 + tRow m3 m4 m5 n1 + tRow m6 m7 m8 n2 + tDist
  3 * pSum + tSum

def checkCrossD0 (d0 : Nat) : Bool :=
  let r1 := 5 - d0
  (List.range (r1 + 1)).all (fun d1 =>
    let r2 := r1 - d1
    (List.range (r2 + 1)).all (fun d2 =>
      let r3 := r2 - d2
      (List.range (r3 + 1)).all (fun d3 =>
        let r4 := r3 - d3
        (List.range (r4 + 1)).all (fun d4 =>
          let r5 := r4 - d4
          (List.range (r5 + 1)).all (fun d5 =>
            let r6 := r5 - d5
            (List.range (r6 + 1)).all (fun d6 =>
              let r7 := r6 - d6
              (List.range (r7 + 1)).all (fun d7 =>
                let d8 := r7 - d7
                decide (crossFast (d0+1) (d1+1) (d2+1) (d3+1) (d4+1) (d5+1) (d6+1) (d7+1) (d8+1) ≤ -6953328))))))))

theorem cross_d0_0 : checkCrossD0 0 = true := by decide
theorem cross_d0_1 : checkCrossD0 1 = true := by decide
theorem cross_d0_2 : checkCrossD0 2 = true := by decide
theorem cross_d0_3 : checkCrossD0 3 = true := by decide
theorem cross_d0_4 : checkCrossD0 4 = true := by decide
theorem cross_d0_5 : checkCrossD0 5 = true := by decide

theorem crossFast_le (M : Fin 9 → Nat) (hge : ∀ u : Fin 9, 1 ≤ M u)
    (hsum : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 = 14) :
    crossFast (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) ≤ -6953328 := by
  have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
  have h3 := hge 3; have h4 := hge 4; have h5 := hge 5
  have h6 := hge 6; have h7 := hge 7; have h8 := hge 8
  let d0 := M 0 - 1; let d1 := M 1 - 1; let d2 := M 2 - 1
  let d3 := M 3 - 1; let d4 := M 4 - 1; let d5 := M 5 - 1
  let d6 := M 6 - 1; let d7 := M 7 - 1
  have h0le : d0 ≤ 5 := by omega
  have hd_chk : checkCrossD0 d0 = true := by
    match d0, h0le with
    | 0, _ => exact cross_d0_0
    | 1, _ => exact cross_d0_1
    | 2, _ => exact cross_d0_2
    | 3, _ => exact cross_d0_3
    | 4, _ => exact cross_d0_4
    | 5, _ => exact cross_d0_5
  unfold checkCrossD0 at hd_chk
  have hd1 := List.all_eq_true.mp hd_chk d1 (List.mem_range.mpr (by omega))
  have hd2 := List.all_eq_true.mp hd1 d2 (List.mem_range.mpr (by omega))
  have hd3 := List.all_eq_true.mp hd2 d3 (List.mem_range.mpr (by omega))
  have hd4 := List.all_eq_true.mp hd3 d4 (List.mem_range.mpr (by omega))
  have hd5 := List.all_eq_true.mp hd4 d5 (List.mem_range.mpr (by omega))
  have hd6 := List.all_eq_true.mp hd5 d6 (List.mem_range.mpr (by omega))
  have hd7 := List.all_eq_true.mp hd6 d7 (List.mem_range.mpr (by omega))
  have hd8 := decide_eq_true_eq.mp hd7
  have e0 : d0 + 1 = M 0 := by omega
  have e1 : d1 + 1 = M 1 := by omega
  have e2 : d2 + 1 = M 2 := by omega
  have e3 : d3 + 1 = M 3 := by omega
  have e4 : d4 + 1 = M 4 := by omega
  have e5 : d5 + 1 = M 5 := by omega
  have e6 : d6 + 1 = M 6 := by omega
  have e7 : d7 + 1 = M 7 := by omega
  have e8 : 5 - d0 - d1 - d2 - d3 - d4 - d5 - d6 - d7 + 1 = M 8 := by omega
  rwa [e0, e1, e2, e3, e4, e5, e6, e7, e8] at hd8

-- Linear pair and triple operators over `Fin 9` for clean harmonic orthogonality reduction
def pairOp9 (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Int) : Int :=
  sumFin (fun u => sumFin (fun v => mu u * mu v * h u v)) - sumFin (fun u => mu u * h u u)

def triOp9 (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Fin 9 → Int) : Int :=
  sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h u v w))) -
  sumFin (fun u => sumFin (fun w => mu u * mu w * h u u w)) -
  sumFin (fun u => sumFin (fun v => mu u * mu v * h u v u)) -
  sumFin (fun u => sumFin (fun v => mu u * mu v * h u v v)) +
  2 * sumFin (fun u => mu u * h u u u)

theorem pairOp9_ext (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Int)
    (heq : ∀ u v, h1 u v = h2 u v) : pairOp9 mu h1 = pairOp9 mu h2 := by
  unfold pairOp9
  have s1 : sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v)) :=
    sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => by rw [heq u v]))
  have s2 : sumFin (fun u => mu u * h1 u u) = sumFin (fun u => mu u * h2 u u) :=
    sumFin_ext _ _ (fun u => by rw [heq u u])
  rw [s1, s2]

theorem pairOp9_add (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Int) :
    pairOp9 mu (fun u v => h1 u v + h2 u v) = pairOp9 mu h1 + pairOp9 mu h2 := by
  unfold pairOp9; dsimp only
  have s1 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v + h2 u v))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v)) +
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]
    apply sumFin_ext; intro v; rw [Int.mul_add]
  have s2 : sumFin (fun u => mu u * (h1 u u + h2 u u)) =
      sumFin (fun u => mu u * h1 u u) + sumFin (fun u => mu u * h2 u u) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [Int.mul_add]
  omega

theorem pairOp9_sub (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Int) :
    pairOp9 mu (fun u v => h1 u v - h2 u v) = pairOp9 mu h1 - pairOp9 mu h2 := by
  unfold pairOp9; dsimp only
  have s1 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v - h2 u v))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v)) -
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]
    apply sumFin_ext; intro v; rw [Int.mul_sub]
  have s2 : sumFin (fun u => mu u * (h1 u u - h2 u u)) =
      sumFin (fun u => mu u * h1 u u) - sumFin (fun u => mu u * h2 u u) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [Int.mul_sub]
  omega

theorem pairOp9_mul_left (c : Int) (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Int) :
    pairOp9 mu (fun u v => c * h u v) = c * pairOp9 mu h := by
  unfold pairOp9
  have s1 : sumFin (fun u => sumFin (fun v => mu u * mu v * (c * h u v))) =
      c * sumFin (fun u => sumFin (fun v => mu u * mu v * h u v)) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro v
    rw [← Int.mul_assoc, Int.mul_comm (mu u * mu v) c, Int.mul_assoc]
  have s2 : sumFin (fun u => mu u * (c * h u u)) = c * sumFin (fun u => mu u * h u u) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← Int.mul_assoc, Int.mul_comm (mu u) c, Int.mul_assoc]
  rw [s1, s2, Int.mul_sub]

theorem pairOp9_swap (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Int) :
    pairOp9 mu (fun u v => h v u) = pairOp9 mu h := by
  unfold pairOp9; congr 1
  rw [sumFin_swap]; apply sumFin_ext; intro v; apply sumFin_ext; intro u
  rw [Int.mul_comm (mu u) (mu v)]

theorem pairOp9_kill_right (mu : Fin 9 → Int) (a : Fin 9 → Int) (g : Fin 9 → Fin 9 → Int)
    (hzero : ∀ u, sumFin (fun v => mu v * g u v) - g u u = 0) :
    pairOp9 mu (fun u v => a u * g u v) = 0 := by
  unfold pairOp9; dsimp only
  have h1 : sumFin (fun u => sumFin (fun v => mu u * mu v * (a u * g u v))) -
      sumFin (fun u => mu u * (a u * g u u)) =
      sumFin (fun u => mu u * a u * (sumFin (fun v => mu v * g u v) - g u u)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u
    rw [Int.mul_sub, ← sumFin_mul_left (mu u * a u)]
    congr 1
    · apply sumFin_ext; intro v
      have : mu u * mu v * (a u * g u v) = mu u * a u * (mu v * g u v) := by
        rw [Int.mul_assoc (mu u), Int.mul_assoc (mu u)]; congr 1
        rw [← Int.mul_assoc (mu v), Int.mul_comm (mu v) (a u), Int.mul_assoc]
      exact this
    · rw [← Int.mul_assoc]
  rw [h1]
  have h2 := sumFin_ext (fun u => mu u * a u * (sumFin (fun v => mu v * g u v) - g u u))
    (fun _ => 0) (fun u => by rw [hzero u, Int.mul_zero])
  rw [h2, sumFin_const]; rfl

theorem triOp9_ext (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Fin 9 → Int)
    (heq : ∀ u v w, h1 u v w = h2 u v w) : triOp9 mu h1 = triOp9 mu h2 := by
  unfold triOp9
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h1 u v w))) =
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h2 u v w))) :=
    sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => sumFin_ext _ _ (fun w => by rw [heq u v w])))
  have s1 : sumFin (fun u => sumFin (fun w => mu u * mu w * h1 u u w)) =
      sumFin (fun u => sumFin (fun w => mu u * mu w * h2 u u w)) :=
    sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun w => by rw [heq u u w]))
  have s2 : sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v u)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v u)) :=
    sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => by rw [heq u v u]))
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v v)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v v)) :=
    sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => by rw [heq u v v]))
  have s4 : sumFin (fun u => mu u * h1 u u u) = sumFin (fun u => mu u * h2 u u u) :=
    sumFin_ext _ _ (fun u => by rw [heq u u u])
  rw [s0, s1, s2, s3, s4]

theorem triOp9_add (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Fin 9 → Int) :
    triOp9 mu (fun u v w => h1 u v w + h2 u v w) = triOp9 mu h1 + triOp9 mu h2 := by
  unfold triOp9; dsimp only
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * (h1 u v w + h2 u v w)))) =
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h1 u v w))) +
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h2 u v w))) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]; apply sumFin_ext; intro v
    rw [← sumFin_add]; apply sumFin_ext; intro w; rw [Int.mul_add]
  have s1 : sumFin (fun u => sumFin (fun w => mu u * mu w * (h1 u u w + h2 u u w))) =
      sumFin (fun u => sumFin (fun w => mu u * mu w * h1 u u w)) +
      sumFin (fun u => sumFin (fun w => mu u * mu w * h2 u u w)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]; apply sumFin_ext; intro w; rw [Int.mul_add]
  have s2 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v u + h2 u v u))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v u)) +
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v u)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]; apply sumFin_ext; intro v; rw [Int.mul_add]
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v v + h2 u v v))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v v)) +
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v v)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]; apply sumFin_ext; intro v; rw [Int.mul_add]
  have s4 : sumFin (fun u => mu u * (h1 u u u + h2 u u u)) =
      sumFin (fun u => mu u * h1 u u u) + sumFin (fun u => mu u * h2 u u u) := by
    rw [← sumFin_add]; apply sumFin_ext; intro u; rw [Int.mul_add]
  omega

theorem triOp9_sub (mu : Fin 9 → Int) (h1 h2 : Fin 9 → Fin 9 → Fin 9 → Int) :
    triOp9 mu (fun u v w => h1 u v w - h2 u v w) = triOp9 mu h1 - triOp9 mu h2 := by
  unfold triOp9; dsimp only
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * (h1 u v w - h2 u v w)))) =
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h1 u v w))) -
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h2 u v w))) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]; apply sumFin_ext; intro v
    rw [← sumFin_sub]; apply sumFin_ext; intro w; rw [Int.mul_sub]
  have s1 : sumFin (fun u => sumFin (fun w => mu u * mu w * (h1 u u w - h2 u u w))) =
      sumFin (fun u => sumFin (fun w => mu u * mu w * h1 u u w)) -
      sumFin (fun u => sumFin (fun w => mu u * mu w * h2 u u w)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]; apply sumFin_ext; intro w; rw [Int.mul_sub]
  have s2 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v u - h2 u v u))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v u)) -
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v u)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]; apply sumFin_ext; intro v; rw [Int.mul_sub]
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * (h1 u v v - h2 u v v))) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h1 u v v)) -
      sumFin (fun u => sumFin (fun v => mu u * mu v * h2 u v v)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]; apply sumFin_ext; intro v; rw [Int.mul_sub]
  have s4 : sumFin (fun u => mu u * (h1 u u u - h2 u u u)) =
      sumFin (fun u => mu u * h1 u u u) - sumFin (fun u => mu u * h2 u u u) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [Int.mul_sub]
  omega

theorem triOp9_mul_left (c : Int) (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Fin 9 → Int) :
    triOp9 mu (fun u v w => c * h u v w) = c * triOp9 mu h := by
  unfold triOp9
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * (c * h u v w)))) =
      c * sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h u v w))) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro v
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro w
    rw [← Int.mul_assoc, Int.mul_comm (mu u * mu v * mu w) c, Int.mul_assoc]
  have s1 : sumFin (fun u => sumFin (fun w => mu u * mu w * (c * h u u w))) =
      c * sumFin (fun u => sumFin (fun w => mu u * mu w * h u u w)) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro w
    rw [← Int.mul_assoc, Int.mul_comm (mu u * mu w) c, Int.mul_assoc]
  have s2 : sumFin (fun u => sumFin (fun v => mu u * mu v * (c * h u v u))) =
      c * sumFin (fun u => sumFin (fun v => mu u * mu v * h u v u)) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro v
    rw [← Int.mul_assoc, Int.mul_comm (mu u * mu v) c, Int.mul_assoc]
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * (c * h u v v))) =
      c * sumFin (fun u => sumFin (fun v => mu u * mu v * h u v v)) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro v
    rw [← Int.mul_assoc, Int.mul_comm (mu u * mu v) c, Int.mul_assoc]
  have s4 : sumFin (fun u => mu u * (c * h u u u)) = c * sumFin (fun u => mu u * h u u u) := by
    rw [← sumFin_mul_left c]; apply sumFin_ext; intro u
    rw [← Int.mul_assoc, Int.mul_comm (mu u) c, Int.mul_assoc]
  rw [s0, s1, s2, s3, s4]
  simp only [Int.mul_add, Int.mul_sub]
  have : 2 * (c * sumFin (fun u => mu u * h u u u)) = c * (2 * sumFin (fun u => mu u * h u u u)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]
  rw [this]

theorem triOp9_swap23 (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Fin 9 → Int) :
    triOp9 mu (fun u v w => h u w v) = triOp9 mu h := by
  unfold triOp9; dsimp only
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h u w v))) =
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h u v w))) := by
    apply sumFin_ext; intro u; rw [sumFin_swap]; apply sumFin_ext; intro w; apply sumFin_ext; intro v
    have : mu u * mu v * mu w = mu u * mu w * mu v := by
      rw [Int.mul_assoc, Int.mul_comm (mu v) (mu w), ← Int.mul_assoc]
    rw [this]
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * h u v v)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h u v v)) := rfl
  rw [s0]; omega

theorem triOp9_swap12 (mu : Fin 9 → Int) (h : Fin 9 → Fin 9 → Fin 9 → Int) :
    triOp9 mu (fun u v w => h v u w) = triOp9 mu h := by
  unfold triOp9; dsimp only
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h v u w))) =
      sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * h u v w))) := by
    rw [sumFin_swap]; apply sumFin_ext; intro v; apply sumFin_ext; intro u; apply sumFin_ext; intro w
    rw [Int.mul_comm (mu u) (mu v)]
  have s2 : sumFin (fun u => sumFin (fun v => mu u * mu v * h v u u)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h u v v)) := by
    rw [sumFin_swap]; apply sumFin_ext; intro v; apply sumFin_ext; intro u; rw [Int.mul_comm (mu u) (mu v)]
  have s3 : sumFin (fun u => sumFin (fun v => mu u * mu v * h v u v)) =
      sumFin (fun u => sumFin (fun v => mu u * mu v * h u v u)) := by
    rw [sumFin_swap]; apply sumFin_ext; intro v; apply sumFin_ext; intro u; rw [Int.mul_comm (mu u) (mu v)]
  rw [s0, s2, s3]; omega

theorem triOp9_kill_third (mu : Fin 9 → Int) (a : Fin 9 → Fin 9 → Int) (g : Fin 9 → Fin 9 → Fin 9 → Int)
    (hzero : ∀ u v, sumFin (fun w => mu w * g u v w) - g u v u - g u v v = 0) :
    triOp9 mu (fun u v w => a u v * g u v w) = 0 := by
  unfold triOp9; dsimp only
  have hterm : ∀ u v : Fin 9,
      sumFin (fun w => mu u * mu v * mu w * (a u v * g u v w)) -
      mu u * mu v * (a u v * g u v u) -
      mu u * mu v * (a u v * g u v v) =
      mu u * mu v * a u v * (sumFin (fun w => mu w * g u v w) - g u v u - g u v v) := by
    intro u v
    rw [Int.mul_sub, Int.mul_sub, ← sumFin_mul_left (mu u * mu v * a u v)]
    congr 1; congr 1
    · apply sumFin_ext; intro w
      rw [Int.mul_assoc (mu u * mu v), Int.mul_assoc (mu u * mu v)]
      congr 1
      rw [← Int.mul_assoc (mu w), Int.mul_comm (mu w) (a u v), Int.mul_assoc]
    · rw [← Int.mul_assoc (mu u * mu v)]
    · rw [← Int.mul_assoc (mu u * mu v)]
  have hdiag : ∀ u : Fin 9,
      sumFin (fun w => mu u * mu w * (a u u * g u u w)) - 2 * (mu u * (a u u * g u u u)) =
      mu u * a u u * (sumFin (fun w => mu w * g u u w) - g u u u - g u u u) := by
    intro u
    rw [Int.mul_sub, Int.mul_sub, ← sumFin_mul_left (mu u * a u u)]
    have hsw : sumFin (fun w => mu u * mu w * (a u u * g u u w)) =
        sumFin (fun w => mu u * a u u * (mu w * g u u w)) := by
      apply sumFin_ext; intro w
      rw [Int.mul_assoc (mu u), Int.mul_assoc (mu u)]; congr 1
      rw [← Int.mul_assoc (mu w), Int.mul_comm (mu w) (a u u), Int.mul_assoc]
    have ha2 : mu u * a u u * g u u u = mu u * (a u u * g u u u) := Int.mul_assoc _ _ _
    rw [hsw, ha2]; omega
  have hA : sumFin (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * (a u v * g u v w)))) -
      sumFin (fun u => sumFin (fun v => mu u * mu v * (a u v * g u v u))) -
      sumFin (fun u => sumFin (fun v => mu u * mu v * (a u v * g u v v))) = 0 := by
    rw [← sumFin_sub, ← sumFin_sub]
    have he := sumFin_ext
      (fun u => sumFin (fun v => sumFin (fun w => mu u * mu v * mu w * (a u v * g u v w))) -
                sumFin (fun v => mu u * mu v * (a u v * g u v u)) -
                sumFin (fun v => mu u * mu v * (a u v * g u v v)))
      (fun _ => 0) (fun u => by
        rw [← sumFin_sub, ← sumFin_sub]
        have he2 := sumFin_ext
          (fun v => sumFin (fun w => mu u * mu v * mu w * (a u v * g u v w)) -
                    mu u * mu v * (a u v * g u v u) -
                    mu u * mu v * (a u v * g u v v))
          (fun _ => 0) (fun v => by rw [hterm u v, hzero u v, Int.mul_zero])
        rw [he2, sumFin_const]; rfl)
    rw [he, sumFin_const]; rfl
  have hB : sumFin (fun u => sumFin (fun w => mu u * mu w * (a u u * g u u w))) -
      2 * sumFin (fun u => mu u * (a u u * g u u u)) = 0 := by
    rw [← sumFin_mul_left 2, ← sumFin_sub]
    have he := sumFin_ext
      (fun u => sumFin (fun w => mu u * mu w * (a u u * g u u w)) - 2 * (mu u * (a u u * g u u u)))
      (fun _ => 0) (fun u => by rw [hdiag u, hzero u u, Int.mul_zero])
    rw [he, sumFin_const]; rfl
  omega

-- ============================================================================
-- 3b. Modular Harmonic-Orthogonality Proof (`crossVal M = crossFast M`)
-- ============================================================================

theorem sumFin9_row_filt (k : Fin 3) (F : Fin 9 → Int) :
    sumFin (fun u : Fin 9 => if cellA u == k then F u else 0) =
    sumFin (fun a : Fin 3 => F ⟨a.val + k.val * 3, by omega⟩) := by
  rw [sumFin9_eq, sumFin3_eq]
  have h0 : cellA 0 = 0 := rfl; have h1 : cellA 1 = 0 := rfl; have h2 : cellA 2 = 0 := rfl
  have h3 : cellA 3 = 1 := rfl; have h4 : cellA 4 = 1 := rfl; have h5 : cellA 5 = 1 := rfl
  have h6 : cellA 6 = 2 := rfl; have h7 : cellA 7 = 2 := rfl; have h8 : cellA 8 = 2 := rfl
  match k with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem fin9_row0 (b : Fin 3) : (⟨b.val + (0 : Fin 3).val * 3, by omega⟩ : Fin 9) = ⟨b.val, by omega⟩ := Fin.ext (by simp)
theorem fin9_row1 (b : Fin 3) : (⟨b.val + (1 : Fin 3).val * 3, by omega⟩ : Fin 9) = ⟨b.val + 3, by omega⟩ := Fin.ext (by simp)
theorem fin9_row2 (b : Fin 3) : (⟨b.val + (2 : Fin 3).val * 3, by omega⟩ : Fin 9) = ⟨b.val + 6, by omega⟩ := Fin.ext (by simp)
theorem fin9_idx_0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 9) = 0 := rfl
theorem fin9_idx_1 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 9) = 1 := rfl
theorem fin9_idx_2 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 9) = 2 := rfl
theorem fin9_idx_3 : (⟨(0 : Fin 3).val + 3, by omega⟩ : Fin 9) = 3 := rfl
theorem fin9_idx_4 : (⟨(1 : Fin 3).val + 3, by omega⟩ : Fin 9) = 4 := rfl
theorem fin9_idx_5 : (⟨(2 : Fin 3).val + 3, by omega⟩ : Fin 9) = 5 := rfl
theorem fin9_idx_6 : (⟨(0 : Fin 3).val + 6, by omega⟩ : Fin 9) = 6 := rfl
theorem fin9_idx_7 : (⟨(1 : Fin 3).val + 6, by omega⟩ : Fin 9) = 7 := rfl
theorem fin9_idx_8 : (⟨(2 : Fin 3).val + 6, by omega⟩ : Fin 9) = 8 := rfl

theorem pairBlock_eq (a0 a1 a2 : Int) (vp0 vp1 vp2 d0 d1 d2 S : Int) :
    let m : Fin 3 → Int := fun b => match b with | ⟨0,_⟩ => a0 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a2
    let f : Fin 3 → Fin 3 → Int := fun u v =>
      156 * (if u == v then (match u with | ⟨0,_⟩ => vp0 | ⟨1,_⟩ => vp1 | ⟨2,_⟩ => vp2) else 0) -
      13 * ((match u with | ⟨0,_⟩ => d0 | ⟨1,_⟩ => d1 | ⟨2,_⟩ => d2) +
            (match v with | ⟨0,_⟩ => d0 | ⟨1,_⟩ => d1 | ⟨2,_⟩ => d2)) + 2 * S
    sumFin (fun u : Fin 3 => sumFin (fun v : Fin 3 => m u * m v * f u v)) -
    sumFin (fun u : Fin 3 => m u * f u u) =
    156 * (a0 * (a0 - 1) * vp0 + a1 * (a1 - 1) * vp1 + a2 * (a2 - 1) * vp2) -
    26 * (a0 + a1 + a2 - 1) * (a0 * d0 + a1 * d1 + a2 * d2) +
    2 * (a0 + a1 + a2) * (a0 + a1 + a2 - 1) * S := by
  intro m f
  let P (h : Fin 3 → Fin 3 → Int) : Int :=
    sumFin (fun u => sumFin (fun v => m u * m v * h u v)) - sumFin (fun u => m u * h u u)
  have hP_add : ∀ h1 h2, P (fun u v => h1 u v + h2 u v) = P h1 + P h2 := by
    intro h1 h2; dsimp only [P]
    have s1 : sumFin (fun u => sumFin (fun v => m u * m v * (h1 u v + h2 u v))) =
        sumFin (fun u => sumFin (fun v => m u * m v * h1 u v)) +
        sumFin (fun u => sumFin (fun v => m u * m v * h2 u v)) := by
      rw [← sumFin_add]; apply sumFin_ext; intro u; rw [← sumFin_add]
      apply sumFin_ext; intro v; rw [Int.mul_add]
    have s2 : sumFin (fun u => m u * (h1 u u + h2 u u)) =
        sumFin (fun u => m u * h1 u u) + sumFin (fun u => m u * h2 u u) := by
      rw [← sumFin_add]; apply sumFin_ext; intro u; rw [Int.mul_add]
    omega
  have hP_sub : ∀ h1 h2, P (fun u v => h1 u v - h2 u v) = P h1 - P h2 := by
    intro h1 h2; dsimp only [P]
    have s1 : sumFin (fun u => sumFin (fun v => m u * m v * (h1 u v - h2 u v))) =
        sumFin (fun u => sumFin (fun v => m u * m v * h1 u v)) -
        sumFin (fun u => sumFin (fun v => m u * m v * h2 u v)) := by
      rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [← sumFin_sub]
      apply sumFin_ext; intro v; rw [Int.mul_sub]
    have s2 : sumFin (fun u => m u * (h1 u u - h2 u u)) =
        sumFin (fun u => m u * h1 u u) - sumFin (fun u => m u * h2 u u) := by
      rw [← sumFin_sub]; apply sumFin_ext; intro u; rw [Int.mul_sub]
    omega
  have hP_mul : ∀ k h, P (fun u v => k * h u v) = k * P h := by
    intro k h; dsimp only [P]
    have s1 : sumFin (fun u => sumFin (fun v => m u * m v * (k * h u v))) =
        k * sumFin (fun u => sumFin (fun v => m u * m v * h u v)) := by
      rw [← sumFin_mul_left k]; apply sumFin_ext; intro u
      rw [← sumFin_mul_left k]; apply sumFin_ext; intro v
      rw [← Int.mul_assoc, Int.mul_comm (m u * m v) k, Int.mul_assoc]
    have s2 : sumFin (fun u => m u * (k * h u u)) = k * sumFin (fun u => m u * h u u) := by
      rw [← sumFin_mul_left k]; apply sumFin_ext; intro u
      rw [← Int.mul_assoc, Int.mul_comm (m u) k, Int.mul_assoc]
    rw [s1, s2, Int.mul_sub]
  let dv : Fin 3 → Int := fun u => match u with | ⟨0,_⟩ => d0 | ⟨1,_⟩ => d1 | ⟨2,_⟩ => d2
  let xv : Fin 3 → Fin 3 → Int := fun u v =>
    if u == v then (match u with | ⟨0,_⟩ => vp0 | ⟨1,_⟩ => vp1 | ⟨2,_⟩ => vp2) else 0
  have hf_eq : P f = P (fun u v => 156 * xv u v - 13 * dv u - 13 * dv v + 2 * S) := by
    dsimp only [P]
    have s1 : sumFin (fun u => sumFin (fun v => m u * m v * f u v)) =
        sumFin (fun u => sumFin (fun v => m u * m v * (156 * xv u v - 13 * dv u - 13 * dv v + 2 * S))) :=
      sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => by dsimp only [f, xv, dv]; congr 1; omega))
    have s2 : sumFin (fun u => m u * f u u) =
        sumFin (fun u => m u * (156 * xv u u - 13 * dv u - 13 * dv u + 2 * S)) :=
      sumFin_ext _ _ (fun u => by dsimp only [f, xv, dv]; congr 1; omega)
    rw [s1, s2]
  change P f = _
  rw [hf_eq, hP_add, hP_sub, hP_sub, hP_mul 156, hP_mul 13, hP_mul 13]
  have h1 : P xv = a0 * (a0 - 1) * vp0 + a1 * (a1 - 1) * vp1 + a2 * (a2 - 1) * vp2 := by
    dsimp only [P, xv, m]; simp [sumFin3_eq]
    have e : ∀ x v : Int, x * (x - 1) * v = x * x * v - x * v := fun x v => by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    rw [e, e, e]; omega
  have hsum : sumFin m = a0 + a1 + a2 := sumFin3_eq m
  have hd_u : P (fun u _ => dv u) = (a0 + a1 + a2 - 1) * (a0 * d0 + a1 * d1 + a2 * d2) := by
    dsimp only [P]
    have ha : sumFin (fun u => sumFin (fun v => m u * m v * dv u)) =
        sumFin m * sumFin (fun u => m u * dv u) := by
      rw [← sumFin_mul_left (sumFin m)]; apply sumFin_ext; intro u
      rw [← sumFin_mul_right (m u * dv u)]; apply sumFin_ext; intro v
      rw [Int.mul_comm (m u) (m v), Int.mul_assoc]
    rw [ha, hsum, sumFin3_eq (fun u => m u * dv u)]
    dsimp only [m, dv]
    rw [Int.sub_mul, Int.one_mul]
  have hd_v : P (fun _ v => dv v) = P (fun u _ => dv u) := by
    dsimp only [P]; congr 1; rw [sumFin_swap]
    apply sumFin_ext; intro v; apply sumFin_ext; intro u; rw [Int.mul_comm (m u) (m v)]
  have hS : P (fun _ _ => 2 * S) = 2 * (a0 + a1 + a2) * (a0 + a1 + a2 - 1) * S := by
    dsimp only [P]
    have ha : sumFin (fun u => sumFin (fun v => m u * m v * (2 * S))) =
        sumFin m * sumFin m * (2 * S) := by
      rw [sumFin_ext _ _ (fun u => sumFin_mul_right (2 * S) (fun v => m u * m v))]
      rw [sumFin_mul_right (2 * S)]; congr 1
      rw [sumFin_ext _ _ (fun u => sumFin_mul_left (m u) m), sumFin_mul_right (sumFin m)]
    have hb : sumFin (fun u => m u * (2 * S)) = sumFin m * (2 * S) := by rw [← sumFin_mul_right (2 * S)]
    rw [ha, hb, hsum]
    have e : ∀ x : Int, 2 * x * (x - 1) * S = x * x * (2 * S) - x * (2 * S) := fun x => by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
      have c1 : 2 * x * x * S = x * x * (2 * S) := by
        rw [Int.mul_assoc 2, Int.mul_comm 2 (x * x), Int.mul_assoc]
      have c2 : 2 * x * S = x * (2 * S) := by
        rw [Int.mul_comm 2 x, Int.mul_assoc]
      omega
    rw [e]
  rw [h1, hd_v, hd_u, hS]
  have h26 : 26 * (a0 + a1 + a2 - 1) * (a0 * d0 + a1 * d1 + a2 * d2) =
      26 * ((a0 + a1 + a2 - 1) * (a0 * d0 + a1 * d1 + a2 * d2)) := Int.mul_assoc _ _ _
  omega

-- Standalone 3-element triple-block operator and its 6 linear evaluation lemmas
def triBlock3 (m : Fin 3 → Int) (h : Fin 3 → Fin 3 → Fin 3 → Int) : Int :=
  sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h a b c))) -
  sumFin (fun a => sumFin (fun c => m a * m c * h a a c)) -
  sumFin (fun a => sumFin (fun b => m a * m b * h a b a)) -
  sumFin (fun a => sumFin (fun b => m a * m b * h a b b)) +
  2 * sumFin (fun a => m a * h a a a)

theorem triBlock3_ext (m : Fin 3 → Int) (h1 h2 : Fin 3 → Fin 3 → Fin 3 → Int)
    (heq : ∀ a b c, h1 a b c = h2 a b c) : triBlock3 m h1 = triBlock3 m h2 := by
  unfold triBlock3
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h1 a b c))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h2 a b c))) :=
    sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun b => sumFin_ext _ _ (fun c => by rw [heq a b c])))
  have s1 : sumFin (fun a => sumFin (fun c => m a * m c * h1 a a c)) =
      sumFin (fun a => sumFin (fun c => m a * m c * h2 a a c)) :=
    sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun c => by rw [heq a a c]))
  have s2 : sumFin (fun a => sumFin (fun b => m a * m b * h1 a b a)) =
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b a)) :=
    sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun b => by rw [heq a b a]))
  have s3 : sumFin (fun a => sumFin (fun b => m a * m b * h1 a b b)) =
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b b)) :=
    sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun b => by rw [heq a b b]))
  have s4 : sumFin (fun a => m a * h1 a a a) = sumFin (fun a => m a * h2 a a a) :=
    sumFin_ext _ _ (fun a => by rw [heq a a a])
  rw [s0, s1, s2, s3, s4]

theorem triBlock3_add (m : Fin 3 → Int) (h1 h2 : Fin 3 → Fin 3 → Fin 3 → Int) :
    triBlock3 m (fun a b c => h1 a b c + h2 a b c) = triBlock3 m h1 + triBlock3 m h2 := by
  unfold triBlock3; dsimp only
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * (h1 a b c + h2 a b c)))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h1 a b c))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h2 a b c))) := by
    rw [← sumFin_add]; apply sumFin_ext; intro a; rw [← sumFin_add]; apply sumFin_ext; intro b
    rw [← sumFin_add]; apply sumFin_ext; intro c; rw [Int.mul_add]
  have s1 : sumFin (fun a => sumFin (fun c => m a * m c * (h1 a a c + h2 a a c))) =
      sumFin (fun a => sumFin (fun c => m a * m c * h1 a a c)) +
      sumFin (fun a => sumFin (fun c => m a * m c * h2 a a c)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro a; rw [← sumFin_add]; apply sumFin_ext; intro c; rw [Int.mul_add]
  have s2 : sumFin (fun a => sumFin (fun b => m a * m b * (h1 a b a + h2 a b a))) =
      sumFin (fun a => sumFin (fun b => m a * m b * h1 a b a)) +
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b a)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro a; rw [← sumFin_add]; apply sumFin_ext; intro b; rw [Int.mul_add]
  have s3 : sumFin (fun a => sumFin (fun b => m a * m b * (h1 a b b + h2 a b b))) =
      sumFin (fun a => sumFin (fun b => m a * m b * h1 a b b)) +
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b b)) := by
    rw [← sumFin_add]; apply sumFin_ext; intro a; rw [← sumFin_add]; apply sumFin_ext; intro b; rw [Int.mul_add]
  have s4 : sumFin (fun a => m a * (h1 a a a + h2 a a a)) =
      sumFin (fun a => m a * h1 a a a) + sumFin (fun a => m a * h2 a a a) := by
    rw [← sumFin_add]; apply sumFin_ext; intro a; rw [Int.mul_add]
  omega

theorem triBlock3_sub (m : Fin 3 → Int) (h1 h2 : Fin 3 → Fin 3 → Fin 3 → Int) :
    triBlock3 m (fun a b c => h1 a b c - h2 a b c) = triBlock3 m h1 - triBlock3 m h2 := by
  unfold triBlock3; dsimp only
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * (h1 a b c - h2 a b c)))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h1 a b c))) -
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h2 a b c))) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro a; rw [← sumFin_sub]; apply sumFin_ext; intro b
    rw [← sumFin_sub]; apply sumFin_ext; intro c; rw [Int.mul_sub]
  have s1 : sumFin (fun a => sumFin (fun c => m a * m c * (h1 a a c - h2 a a c))) =
      sumFin (fun a => sumFin (fun c => m a * m c * h1 a a c)) -
      sumFin (fun a => sumFin (fun c => m a * m c * h2 a a c)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro a; rw [← sumFin_sub]; apply sumFin_ext; intro c; rw [Int.mul_sub]
  have s2 : sumFin (fun a => sumFin (fun b => m a * m b * (h1 a b a - h2 a b a))) =
      sumFin (fun a => sumFin (fun b => m a * m b * h1 a b a)) -
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b a)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro a; rw [← sumFin_sub]; apply sumFin_ext; intro b; rw [Int.mul_sub]
  have s3 : sumFin (fun a => sumFin (fun b => m a * m b * (h1 a b b - h2 a b b))) =
      sumFin (fun a => sumFin (fun b => m a * m b * h1 a b b)) -
      sumFin (fun a => sumFin (fun b => m a * m b * h2 a b b)) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro a; rw [← sumFin_sub]; apply sumFin_ext; intro b; rw [Int.mul_sub]
  have s4 : sumFin (fun a => m a * (h1 a a a - h2 a a a)) =
      sumFin (fun a => m a * h1 a a a) - sumFin (fun a => m a * h2 a a a) := by
    rw [← sumFin_sub]; apply sumFin_ext; intro a; rw [Int.mul_sub]
  omega

theorem triBlock3_mul (k : Int) (m : Fin 3 → Int) (h : Fin 3 → Fin 3 → Fin 3 → Int) :
    triBlock3 m (fun a b c => k * h a b c) = k * triBlock3 m h := by
  unfold triBlock3; dsimp only
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * (k * h a b c)))) =
      k * sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h a b c))) := by
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro a
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro c
    rw [← Int.mul_assoc, Int.mul_comm (m a * m b * m c) k, Int.mul_assoc]
  have s1 : sumFin (fun a => sumFin (fun c => m a * m c * (k * h a a c))) =
      k * sumFin (fun a => sumFin (fun c => m a * m c * h a a c)) := by
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro a
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro c
    rw [← Int.mul_assoc, Int.mul_comm (m a * m c) k, Int.mul_assoc]
  have s2 : sumFin (fun a => sumFin (fun b => m a * m b * (k * h a b a))) =
      k * sumFin (fun a => sumFin (fun b => m a * m b * h a b a)) := by
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro a
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b
    rw [← Int.mul_assoc, Int.mul_comm (m a * m b) k, Int.mul_assoc]
  have s3 : sumFin (fun a => sumFin (fun b => m a * m b * (k * h a b b))) =
      k * sumFin (fun a => sumFin (fun b => m a * m b * h a b b)) := by
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro a
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b
    rw [← Int.mul_assoc, Int.mul_comm (m a * m b) k, Int.mul_assoc]
  have s4 : sumFin (fun a => m a * (k * h a a a)) = k * sumFin (fun a => m a * h a a a) := by
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro a
    rw [← Int.mul_assoc, Int.mul_comm (m a) k, Int.mul_assoc]
  rw [s0, s1, s2, s3, s4]; simp only [Int.mul_add, Int.mul_sub]
  have : 2 * (k * sumFin (fun a => m a * h a a a)) = k * (2 * sumFin (fun a => m a * h a a a)) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 k, Int.mul_assoc]
  rw [this]

theorem triBlock3_swap23 (m : Fin 3 → Int) (h : Fin 3 → Fin 3 → Fin 3 → Int) :
    triBlock3 m (fun a b c => h a c b) = triBlock3 m h := by
  unfold triBlock3; dsimp only
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h a c b))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h a b c))) := by
    apply sumFin_ext; intro a; rw [sumFin_swap]; apply sumFin_ext; intro c; apply sumFin_ext; intro b
    have : m a * m b * m c = m a * m c * m b := by
      rw [Int.mul_assoc, Int.mul_comm (m b) (m c), ← Int.mul_assoc]
    rw [this]
  rw [s0]; omega

theorem triBlock3_swap12 (m : Fin 3 → Int) (h : Fin 3 → Fin 3 → Fin 3 → Int) :
    triBlock3 m (fun a b c => h b a c) = triBlock3 m h := by
  unfold triBlock3; dsimp only
  have s0 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h b a c))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * h a b c))) := by
    rw [sumFin_swap]; apply sumFin_ext; intro b; apply sumFin_ext; intro a; apply sumFin_ext; intro c
    rw [Int.mul_comm (m a) (m b)]
  have s2 : sumFin (fun a => sumFin (fun b => m a * m b * h b a a)) =
      sumFin (fun a => sumFin (fun b => m a * m b * h a b b)) := by
    rw [sumFin_swap]; apply sumFin_ext; intro b; apply sumFin_ext; intro a; rw [Int.mul_comm (m a) (m b)]
  have s3 : sumFin (fun a => sumFin (fun b => m a * m b * h b a b)) =
      sumFin (fun a => sumFin (fun b => m a * m b * h a b a)) := by
    rw [sumFin_swap]; apply sumFin_ext; intro b; apply sumFin_ext; intro a; rw [Int.mul_comm (m a) (m b)]
  rw [s0, s2, s3]; omega

theorem triBlock3_const (m : Fin 3 → Int) (K : Int) :
    let S := m 0 + m 1 + m 2
    triBlock3 m (fun _ _ _ => K) = S * (S - 1) * (S - 2) * K := by
  unfold triBlock3; dsimp only
  have hsum : sumFin m = m 0 + m 1 + m 2 := sumFin3_eq m
  have h1 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * K))) =
      sumFin m * sumFin m * sumFin m * K := by
    rw [sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun b => sumFin_mul_right K (fun c => m a * m b * m c)))]
    rw [sumFin_ext _ _ (fun a => sumFin_mul_right K (fun b => sumFin (fun c => m a * m b * m c)))]
    rw [sumFin_mul_right K]; congr 1
    rw [sumFin_ext _ _ (fun a => sumFin_ext _ _ (fun b => sumFin_mul_left (m a * m b) m))]
    rw [sumFin_ext _ _ (fun a => by rw [sumFin_mul_right (sumFin m) (fun b => m a * m b), sumFin_mul_left (m a) m])]
    rw [sumFin_mul_right (sumFin m) (fun a => m a * sumFin m), sumFin_mul_right (sumFin m) m]
  have h2 : sumFin (fun a => sumFin (fun c => m a * m c * K)) = sumFin m * sumFin m * K := by
    rw [sumFin_ext _ _ (fun a => sumFin_mul_right K (fun c => m a * m c))]
    rw [sumFin_mul_right K]; congr 1
    rw [sumFin_ext _ _ (fun a => sumFin_mul_left (m a) m), sumFin_mul_right (sumFin m) m]
  have h3 : sumFin (fun a => m a * K) = sumFin m * K := by rw [← sumFin_mul_right K]
  rw [h1, h2, h3, hsum]
  have hpoly : ∀ S : Int, S * S * S * K - S * S * K - S * S * K - S * S * K + 2 * (S * K) =
      S * (S - 1) * (S - 2) * K := by
    intro S
    have e1 : S * (S - 1) = S * S - S := by rw [Int.mul_sub, Int.mul_one]
    have e2 : S * (S - 1) * (S - 2) = S * S * S - 3 * (S * S) + 2 * S := by
      rw [e1, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have : S * S * 2 = 2 * (S * S) := Int.mul_comm _ _
      have : S * 2 = 2 * S := Int.mul_comm _ _
      omega
    rw [e2, Int.add_mul, Int.sub_mul]
    have : 3 * (S * S) * K = 3 * (S * S * K) := Int.mul_assoc _ _ _
    have : 2 * S * K = 2 * (S * K) := Int.mul_assoc _ _ _
    omega
  exact hpoly (m 0 + m 1 + m 2)

theorem triBlock3_unary (m d : Fin 3 → Int) :
    let S := m 0 + m 1 + m 2
    triBlock3 m (fun a _ _ => d a) = (S - 1) * (S - 2) * sumFin (fun a => m a * d a) := by
  unfold triBlock3; dsimp only
  have hsum : sumFin m = m 0 + m 1 + m 2 := sumFin3_eq m
  let D := sumFin (fun a => m a * d a)
  have h1 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * d a))) =
      sumFin m * sumFin m * D := by
    have ha : ∀ a, sumFin (fun b => sumFin (fun c => m a * m b * m c * d a)) =
        sumFin m * sumFin m * (m a * d a) := by
      intro a
      have hb : ∀ b, sumFin (fun c => m a * m b * m c * d a) = m b * (sumFin m * (m a * d a)) := by
        intro b
        rw [← sumFin_mul_right (m a * d a), ← sumFin_mul_left (m b)]
        apply sumFin_ext; intro c
        rw [Int.mul_comm (m a) (m b), Int.mul_assoc (m b), Int.mul_assoc (m b)]
        congr 1; rw [Int.mul_comm (m a) (m c), Int.mul_assoc (m c)]
      rw [sumFin_ext _ _ hb, Int.mul_assoc, ← sumFin_mul_right (sumFin m * (m a * d a))]
    rw [sumFin_ext _ _ ha, ← sumFin_mul_left (sumFin m * sumFin m)]
  have h2 : sumFin (fun a => sumFin (fun c => m a * m c * d a)) = sumFin m * D := by
    have ha : ∀ a, sumFin (fun c => m a * m c * d a) = sumFin m * (m a * d a) := by
      intro a; rw [← sumFin_mul_right (m a * d a)]; apply sumFin_ext; intro c
      rw [Int.mul_comm (m a) (m c), Int.mul_assoc (m c)]
    rw [sumFin_ext _ _ ha, ← sumFin_mul_left (sumFin m)]
  rw [h1, h2, hsum]
  have hpoly : ∀ S : Int, S * S * D - S * D - S * D - S * D + 2 * D = (S - 1) * (S - 2) * D := by
    intro S
    have e1 : (S - 1) * (S - 2) = S * S - 3 * S + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have : S * 2 = 2 * S := Int.mul_comm _ _
      omega
    rw [e1, Int.add_mul, Int.sub_mul]
    have : 3 * S * D = 3 * (S * D) := Int.mul_assoc _ _ _
    omega
  exact hpoly (m 0 + m 1 + m 2)

theorem triBlock3_binary (m : Fin 3 → Int) (p : Fin 3 → Fin 3 → Int)
    (hsym : ∀ a b, p a b = p b a) :
    let S := m 0 + m 1 + m 2
    triBlock3 m (fun a b _ => p a b) =
    (S - 2) * (m 0 * (m 0 - 1) * p 0 0 + m 1 * (m 1 - 1) * p 1 1 + m 2 * (m 2 - 1) * p 2 2 +
               2 * m 0 * m 1 * p 0 1 + 2 * m 0 * m 2 * p 0 2 + 2 * m 1 * m 2 * p 1 2) := by
  unfold triBlock3; dsimp only
  have hsum : sumFin m = m 0 + m 1 + m 2 := sumFin3_eq m
  let P := sumFin (fun a => sumFin (fun b => m a * m b * p a b)) - sumFin (fun a => m a * p a a)
  have hmain : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * p a b))) -
      sumFin (fun a => sumFin (fun c => m a * m c * p a a)) -
      sumFin (fun a => sumFin (fun b => m a * m b * p a b)) -
      sumFin (fun a => sumFin (fun b => m a * m b * p a b)) +
      2 * sumFin (fun a => m a * p a a) = (sumFin m - 2) * P := by
    have h1 : sumFin (fun a => sumFin (fun b => sumFin (fun c => m a * m b * m c * p a b))) =
        sumFin m * sumFin (fun a => sumFin (fun b => m a * m b * p a b)) := by
      rw [← sumFin_mul_left (sumFin m)]; apply sumFin_ext; intro a
      rw [← sumFin_mul_left (sumFin m)]; apply sumFin_ext; intro b
      rw [← sumFin_mul_right (m a * m b * p a b)]; apply sumFin_ext; intro c
      rw [Int.mul_comm (m c), Int.mul_assoc, Int.mul_comm (m c) (p a b), ← Int.mul_assoc]
    have h2 : sumFin (fun a => sumFin (fun c => m a * m c * p a a)) =
        sumFin m * sumFin (fun a => m a * p a a) := by
      rw [← sumFin_mul_left (sumFin m)]; apply sumFin_ext; intro a
      rw [← sumFin_mul_right (m a * p a a)]; apply sumFin_ext; intro c
      rw [Int.mul_comm (m c), Int.mul_assoc, Int.mul_comm (m c) (p a a), ← Int.mul_assoc]
    rw [h1, h2]; dsimp only [P]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [hmain, hsum]
  congr 1; dsimp only [P]
  simp only [sumFin3_eq]
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  have e1 : ∀ x y : Int, x * (x - 1) * y = x * x * y - x * y := fun x y => by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
  have c01 : m 1 * m 0 = m 0 * m 1 := Int.mul_comm _ _
  have c02 : m 2 * m 0 = m 0 * m 2 := Int.mul_comm _ _
  have c12 : m 2 * m 1 = m 1 * m 2 := Int.mul_comm _ _
  have a2 : ∀ x y z : Int, 2 * x * y * z = 2 * (x * y * z) := fun x y z => by simp only [Int.mul_assoc]
  rw [e1, e1, e1, c01, c02, c12, a2, a2, a2]; omega

theorem triBlock3_y2 (m : Fin 3 → Int) (vt0 vt1 vt2 : Int) :
    let y2 (a b c : Fin 3) : Int :=
      if a == b && b == c then (match a with | ⟨0,_⟩ => vt0 | ⟨1,_⟩ => vt1 | ⟨2,_⟩ => vt2)
      else if a != b && a != c && b != c then 2
      else 0
    triBlock3 m y2 =
    m 0 * (m 0 - 1) * (m 0 - 2) * vt0 + m 1 * (m 1 - 1) * (m 1 - 2) * vt1 +
    m 2 * (m 2 - 1) * (m 2 - 2) * vt2 + 12 * m 0 * m 1 * m 2 := by
  intro y2; unfold triBlock3
  simp [sumFin3_eq, y2]
  have hcube : ∀ x v : Int, x * x * x * v - 3 * (x * x * v) + 2 * (x * v) = x * (x - 1) * (x - 2) * v := by
    intro x v
    have e1 : x * (x - 1) = x * x - x := by rw [Int.mul_sub, Int.mul_one]
    have e2 : x * (x - 1) * (x - 2) = x * x * x - 3 * (x * x) + 2 * x := by
      rw [e1, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have : x * x * 2 = 2 * (x * x) := Int.mul_comm _ _
      have : x * 2 = 2 * x := Int.mul_comm _ _
      omega
    rw [e2, Int.add_mul, Int.sub_mul]
    have : 3 * (x * x) * v = 3 * (x * x * v) := Int.mul_assoc _ _ _
    have : 2 * x * v = 2 * (x * v) := Int.mul_assoc _ _ _
    omega
  have p1 : m 0 * m 2 * m 1 = m 0 * m 1 * m 2 := by rw [Int.mul_assoc, Int.mul_comm (m 2) (m 1), ← Int.mul_assoc]
  have p2 : m 1 * m 0 * m 2 = m 0 * m 1 * m 2 := by rw [Int.mul_comm (m 1) (m 0)]
  have p3 : m 1 * m 2 * m 0 = m 0 * m 1 * m 2 := by rw [Int.mul_comm (m 1 * m 2) (m 0), ← Int.mul_assoc]
  have p4 : m 2 * m 0 * m 1 = m 0 * m 1 * m 2 := by rw [Int.mul_comm (m 2 * m 0) (m 1), Int.mul_comm (m 2) (m 0), ← Int.mul_assoc, Int.mul_comm (m 1) (m 0)]
  have p5 : m 2 * m 1 * m 0 = m 0 * m 1 * m 2 := by rw [Int.mul_comm (m 2) (m 1), Int.mul_comm (m 1 * m 2) (m 0), ← Int.mul_assoc]
  rw [p1, p2, p3, p4, p5]
  have k0 := hcube (m 0) vt0; have k1 := hcube (m 1) vt1; have k2 := hcube (m 2) vt2
  have h12 : 12 * m 0 * m 1 * m 2 = 6 * (m 0 * m 1 * m 2 * 2) := by
    have c1 : m 0 * m 1 * m 2 * 2 = 2 * (m 0 * m 1 * m 2) := Int.mul_comm _ _
    rw [c1]; simp only [← Int.mul_assoc]
    have c2 : (6 : Int) * 2 = 12 := rfl
    rw [c2]
  rw [← k0, ← k1, ← k2, h12]; omega

theorem triBlock3_gTriple (c0 c1 c2 : Nat) (m : Fin 3 → Int) (na : Nat) (hna : (na : Int) = m 0 + m 1 + m 2) :
    let d2T0 : Int := (((c0 - 1) * (c0 - 2) / 2 : Nat) : Int) * vT c0 + ((c1 * c2 : Nat) : Int) * 2
    let d2T1 : Int := (((c1 - 1) * (c1 - 2) / 2 : Nat) : Int) * vT c1 + ((c2 * c0 : Nat) : Int) * 2
    let d2T2 : Int := (((c2 - 1) * (c2 - 2) / 2 : Nat) : Int) * vT c2 + ((c0 * c1 : Nat) : Int) * 2
    let S2T : Int := ((c0 * (c0 - 1) * (c0 - 2) / 6 : Nat) : Int) * vT c0 +
                     ((c1 * (c1 - 1) * (c1 - 2) / 6 : Nat) : Int) * vT c1 +
                     ((c2 * (c2 - 1) * (c2 - 2) / 6 : Nat) : Int) * vT c2 +
                     ((c0 * c1 * c2 : Nat) : Int) * 2
    triBlock3 m (gTriple c0 c1 c2) =
    220 * (m 0 * (m 0 - 1) * (m 0 - 2) * vT c0 + m 1 * (m 1 - 1) * (m 1 - 2) * vT c1 +
           m 2 * (m 2 - 1) * (m 2 - 2) * vT c2 + 12 * m 0 * m 1 * m 2) -
    66 * ((na : Int) - 2) * (m 0 * (m 0 - 1) * (((c0 : Int) - 2) * vT c0) +
           m 1 * (m 1 - 1) * (((c1 : Int) - 2) * vT c1) + m 2 * (m 2 - 1) * (((c2 : Int) - 2) * vT c2) +
           2 * m 0 * m 1 * ((c2 : Int) * 2) + 2 * m 0 * m 2 * ((c1 : Int) * 2) +
           2 * m 1 * m 2 * ((c0 : Int) * 2)) +
    12 * ((na : Int) - 1) * ((na : Int) - 2) * (m 0 * d2T0 + m 1 * d2T1 + m 2 * d2T2) -
    (na : Int) * ((na : Int) - 1) * ((na : Int) - 2) * S2T := by
  intro d2T0 d2T1 d2T2 S2T
  let p2Fn (u v : Fin 3) : Int :=
    if u == v then ((szOf c0 c1 c2 u : Int) - 2) * vT (szOf c0 c1 c2 u)
    else
      let other : Nat :=
        if (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) then c2
        else if (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) then c1
        else c0
      (other : Int) * 2
  have hp2_sym : ∀ u v, p2Fn u v = p2Fn v u := by
    intro u v; match u, v with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
    | ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨1,_⟩ =>
      simp [p2Fn]
  let d2Fn (u : Fin 3) : Int := match u with | ⟨0,_⟩ => d2T0 | ⟨1,_⟩ => d2T1 | ⟨2,_⟩ => d2T2
  let y2Fn (a b c : Fin 3) : Int :=
    if a == b && b == c then (match a with | ⟨0,_⟩ => vT c0 | ⟨1,_⟩ => vT c1 | ⟨2,_⟩ => vT c2)
    else if a != b && a != c && b != c then 2
    else 0
  have hg2_decomp : ∀ a b c : Fin 3,
      gTriple c0 c1 c2 a b c = 220 * y2Fn a b c - 22 * p2Fn a b - 22 * p2Fn a c - 22 * p2Fn b c +
                 4 * d2Fn a + 4 * d2Fn b + 4 * d2Fn c - S2T := by
    intro a b c; dsimp only [gTriple, y2Fn, p2Fn, d2Fn, d2T0, d2T1, d2T2, S2T, vT_diff]
    have hsz : (match a with | ⟨0,_⟩ => vT c0 | ⟨1,_⟩ => vT c1 | ⟨2,_⟩ => vT c2) = vT (szOf c0 c1 c2 a) := by
      match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    rw [hsz]; omega
  rw [triBlock3_ext m _ _ hg2_decomp]
  rw [triBlock3_sub, triBlock3_add, triBlock3_add, triBlock3_add,
      triBlock3_sub, triBlock3_sub, triBlock3_sub]
  rw [triBlock3_mul 220, triBlock3_mul 22, triBlock3_mul 22, triBlock3_mul 22,
      triBlock3_mul 4, triBlock3_mul 4, triBlock3_mul 4]
  have hp_ac : triBlock3 m (fun a _ c => p2Fn a c) = triBlock3 m (fun a b _ => p2Fn a b) :=
    triBlock3_swap23 m (fun a b _ => p2Fn a b)
  have hp_bc : triBlock3 m (fun _ b c => p2Fn b c) = triBlock3 m (fun a b _ => p2Fn a b) := by
    rw [← triBlock3_swap12 m (fun _ b c => p2Fn b c)]
    exact triBlock3_swap23 m (fun a b _ => p2Fn a b)
  have hd_b : triBlock3 m (fun _ b _ => d2Fn b) = triBlock3 m (fun a _ _ => d2Fn a) :=
    triBlock3_swap12 m (fun a _ _ => d2Fn a)
  have hd_c : triBlock3 m (fun _ _ c => d2Fn c) = triBlock3 m (fun a _ _ => d2Fn a) := by
    rw [← triBlock3_swap23 m (fun _ _ c => d2Fn c)]
    exact triBlock3_swap12 m (fun a _ _ => d2Fn a)
  rw [hp_ac, hp_bc, hd_b, hd_c]
  rw [triBlock3_y2, triBlock3_binary m p2Fn hp2_sym, triBlock3_unary m d2Fn, triBlock3_const m S2T]
  rw [← hna, sumFin3_eq]
  have ep00 : p2Fn 0 0 = ((c0 : Int) - 2) * vT c0 := rfl
  have ep11 : p2Fn 1 1 = ((c1 : Int) - 2) * vT c1 := rfl
  have ep22 : p2Fn 2 2 = ((c2 : Int) - 2) * vT c2 := rfl
  have ep01 : p2Fn 0 1 = (c2 : Int) * 2 := rfl
  have ep02 : p2Fn 0 2 = (c1 : Int) * 2 := rfl
  have ep12 : p2Fn 1 2 = (c0 : Int) * 2 := rfl
  rw [ep00, ep11, ep22, ep01, ep02, ep12]
  dsimp only [d2Fn]
  have h66 : 66 * ((na : Int) - 2) * (m 0 * (m 0 - 1) * (((c0 : Int) - 2) * vT c0) +
           m 1 * (m 1 - 1) * (((c1 : Int) - 2) * vT c1) + m 2 * (m 2 - 1) * (((c2 : Int) - 2) * vT c2) +
           2 * m 0 * m 1 * ((c2 : Int) * 2) + 2 * m 0 * m 2 * ((c1 : Int) * 2) +
           2 * m 1 * m 2 * ((c0 : Int) * 2)) =
      66 * (((na : Int) - 2) * (m 0 * (m 0 - 1) * (((c0 : Int) - 2) * vT c0) +
           m 1 * (m 1 - 1) * (((c1 : Int) - 2) * vT c1) + m 2 * (m 2 - 1) * (((c2 : Int) - 2) * vT c2) +
           2 * m 0 * m 1 * ((c2 : Int) * 2) + 2 * m 0 * m 2 * ((c1 : Int) * 2) +
           2 * m 1 * m 2 * ((c0 : Int) * 2))) := Int.mul_assoc _ _ _
  have h12 : 12 * ((na : Int) - 1) * ((na : Int) - 2) * (m 0 * d2T0 + m 1 * d2T1 + m 2 * d2T2) =
      12 * (((na : Int) - 1) * ((na : Int) - 2) * (m 0 * d2T0 + m 1 * d2T1 + m 2 * d2T2)) := by
    simp only [Int.mul_assoc]
  rw [h66, h12]; omega

-- Standalone distinct-row triple evaluation
theorem triDist_eval (c0 c1 c2 n0 n1 n2 : Nat) (r0 r1 r2 : Fin 3 → Int)
    (hr0 : r0 0 + r0 1 + r0 2 = n0) (hr1 : r1 0 + r1 1 + r1 2 = n1) (hr2 : r2 0 + r2 1 + r2 2 = n2) :
    let p200 : Int := ((c0 : Int) - 2) * vT c0
    let p211 : Int := ((c1 : Int) - 2) * vT c1
    let p222 : Int := ((c2 : Int) - 2) * vT c2
    let p201 : Int := (c2 : Int) * 2
    let p202 : Int := (c1 : Int) * 2
    let p212 : Int := (c0 : Int) * 2
    let d2T0 : Int := (((c0 - 1) * (c0 - 2) / 2 : Nat) : Int) * vT c0 + ((c1 * c2 : Nat) : Int) * 2
    let d2T1 : Int := (((c1 - 1) * (c1 - 2) / 2 : Nat) : Int) * vT c1 + ((c2 * c0 : Nat) : Int) * 2
    let d2T2 : Int := (((c2 - 1) * (c2 - 2) / 2 : Nat) : Int) * vT c2 + ((c0 * c1 : Nat) : Int) * 2
    let S2T : Int := ((c0 * (c0 - 1) * (c0 - 2) / 6 : Nat) : Int) * vT c0 +
                     ((c1 * (c1 - 1) * (c1 - 2) / 6 : Nat) : Int) * vT c1 +
                     ((c2 * (c2 - 1) * (c2 - 2) / 6 : Nat) : Int) * vT c2 +
                     ((c0 * c1 * c2 : Nat) : Int) * 2
    let pd (u0 u1 u2 v0 v1 v2 : Int) : Int :=
      u0 * v0 * p200 + u1 * v1 * p211 + u2 * v2 * p222 +
      (u0 * v1 + u1 * v0) * p201 + (u0 * v2 + u2 * v0) * p202 + (u1 * v2 + u2 * v1) * p212
    let sy_d := r0 0 * r1 0 * r2 0 * vT c0 + r0 1 * r1 1 * r2 1 * vT c1 + r0 2 * r1 2 * r2 2 * vT c2 +
                (r0 0 * (r1 1 * r2 2 + r1 2 * r2 1) + r0 1 * (r1 0 * r2 2 + r1 2 * r2 0) + r0 2 * (r1 0 * r2 1 + r1 1 * r2 0)) * 2
    let sp_d := pd (r0 0) (r0 1) (r0 2) (r1 0) (r1 1) (r1 2) * (n2 : Int) +
                pd (r0 0) (r0 1) (r0 2) (r2 0) (r2 1) (r2 2) * (n1 : Int) +
                pd (r1 0) (r1 1) (r1 2) (r2 0) (r2 1) (r2 2) * (n0 : Int)
    let sd_d := (r0 0 * d2T0 + r0 1 * d2T1 + r0 2 * d2T2) * (n1 : Int) * (n2 : Int) +
                (r1 0 * d2T0 + r1 1 * d2T1 + r1 2 * d2T2) * (n0 : Int) * (n2 : Int) +
                (r2 0 * d2T0 + r2 1 * d2T1 + r2 2 * d2T2) * (n0 : Int) * (n1 : Int)
    sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
      r0 b0 * r1 b1 * r2 b2 * gTriple c0 c1 c2 b0 b1 b2))) =
    220 * sy_d - 22 * sp_d + 4 * sd_d - (n0 : Int) * (n1 : Int) * (n2 : Int) * S2T := by
  intro p200 p211 p222 p201 p202 p212 d2T0 d2T1 d2T2 S2T pd sy_d sp_d sd_d
  let p2Fn (u v : Fin 3) : Int :=
    if u == v then ((szOf c0 c1 c2 u : Int) - 2) * vT (szOf c0 c1 c2 u)
    else
      let other : Nat :=
        if (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) then c2
        else if (u.val == 0 && v.val == 2) || (u.val == 2 && v.val == 0) then c1
        else c0
      (other : Int) * 2
  let d2Fn (u : Fin 3) : Int := match u with | ⟨0,_⟩ => d2T0 | ⟨1,_⟩ => d2T1 | ⟨2,_⟩ => d2T2
  let y2Fn (a b c : Fin 3) : Int :=
    if a == b && b == c then (match a with | ⟨0,_⟩ => vT c0 | ⟨1,_⟩ => vT c1 | ⟨2,_⟩ => vT c2)
    else if a != b && a != c && b != c then 2
    else 0
  have hg2_decomp : ∀ a b c : Fin 3,
      gTriple c0 c1 c2 a b c = 220 * y2Fn a b c - 22 * p2Fn a b - 22 * p2Fn a c - 22 * p2Fn b c +
                 4 * d2Fn a + 4 * d2Fn b + 4 * d2Fn c - S2T := by
    intro a b c; dsimp only [gTriple, y2Fn, p2Fn, d2Fn, d2T0, d2T1, d2T2, S2T, vT_diff]
    have hsz : (match a with | ⟨0,_⟩ => vT c0 | ⟨1,_⟩ => vT c1 | ⟨2,_⟩ => vT c2) = vT (szOf c0 c1 c2 a) := by
      match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    rw [hsz]; omega
  have hlin : ∀ (h1 h2 : Fin 3 → Fin 3 → Fin 3 → Int),
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * (h1 b0 b1 b2 + h2 b0 b1 b2)))) =
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * h1 b0 b1 b2))) +
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * h2 b0 b1 b2))) := by
    intro h1 h2
    rw [← sumFin_add]; apply sumFin_ext; intro b0
    rw [← sumFin_add]; apply sumFin_ext; intro b1
    rw [← sumFin_add]; apply sumFin_ext; intro b2; rw [Int.mul_add]
  have hsub : ∀ (h1 h2 : Fin 3 → Fin 3 → Fin 3 → Int),
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * (h1 b0 b1 b2 - h2 b0 b1 b2)))) =
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * h1 b0 b1 b2))) -
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * h2 b0 b1 b2))) := by
    intro h1 h2
    rw [← sumFin_sub]; apply sumFin_ext; intro b0
    rw [← sumFin_sub]; apply sumFin_ext; intro b1
    rw [← sumFin_sub]; apply sumFin_ext; intro b2; rw [Int.mul_sub]
  have hsc : ∀ (k : Int) (h : Fin 3 → Fin 3 → Fin 3 → Int),
      sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * (k * h b0 b1 b2)))) =
      k * sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * h b0 b1 b2))) := by
    intro k h
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b0
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left k]; apply sumFin_ext; intro b2
    rw [← Int.mul_assoc, Int.mul_comm (r0 b0 * r1 b1 * r2 b2) k, Int.mul_assoc]
  have hr0s : sumFin r0 = (n0 : Int) := by rw [sumFin3_eq]; exact hr0
  have hr1s : sumFin r1 = (n1 : Int) := by rw [sumFin3_eq]; exact hr1
  have hr2s : sumFin r2 = (n2 : Int) := by rw [sumFin3_eq]; exact hr2
  rw [sumFin_ext _ _ (fun b0 => sumFin_ext _ _ (fun b1 => sumFin_ext _ _ (fun b2 => by rw [hg2_decomp])))]
  rw [hsub, hlin, hlin, hlin, hsub, hsub, hsub, hsc 220, hsc 22, hsc 22, hsc 22, hsc 4, hsc 4, hsc 4]
  have hy_eval : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * y2Fn b0 b1 b2))) = sy_d := by
    dsimp only [sy_d]; simp [sumFin3_eq, y2Fn, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
  have hp_pair : ∀ (u v : Fin 3 → Int),
      sumFin (fun a => sumFin (fun b => u a * v b * p2Fn a b)) = pd (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
    intro u v; dsimp only [pd, p200, p211, p222, p201, p202, p212]; simp only [sumFin3_eq]
    have e00 : p2Fn 0 0 = ((c0 : Int) - 2) * vT c0 := rfl
    have e11 : p2Fn 1 1 = ((c1 : Int) - 2) * vT c1 := rfl
    have e22 : p2Fn 2 2 = ((c2 : Int) - 2) * vT c2 := rfl
    have e01 : p2Fn 0 1 = (c2 : Int) * 2 := rfl; have e10 : p2Fn 1 0 = (c2 : Int) * 2 := rfl
    have e02 : p2Fn 0 2 = (c1 : Int) * 2 := rfl; have e20 : p2Fn 2 0 = (c1 : Int) * 2 := rfl
    have e12 : p2Fn 1 2 = (c0 : Int) * 2 := rfl; have e21 : p2Fn 2 1 = (c0 : Int) * 2 := rfl
    rw [e00, e11, e22, e01, e10, e02, e20, e12, e21]; simp only [Int.add_mul]; omega
  have hp01 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * p2Fn b0 b1))) =
      sumFin (fun b0 => sumFin (fun b1 => r0 b0 * r1 b1 * p2Fn b0 b1)) * (n2 : Int) := by
    rw [← hr2s, ← sumFin_mul_right (sumFin r2)]; apply sumFin_ext; intro b0
    rw [← sumFin_mul_right (sumFin r2)]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left (r0 b0 * r1 b1 * p2Fn b0 b1)]; apply sumFin_ext; intro b2
    rw [Int.mul_assoc (r0 b0 * r1 b1), Int.mul_comm (r2 b2) (p2Fn b0 b1), ← Int.mul_assoc]
  have hp02 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * p2Fn b0 b2))) =
      sumFin (fun b0 => sumFin (fun b2 => r0 b0 * r2 b2 * p2Fn b0 b2)) * (n1 : Int) := by
    rw [← hr1s, ← sumFin_mul_right (sumFin r1)]; apply sumFin_ext; intro b0
    rw [sumFin_swap, ← sumFin_mul_right (sumFin r1)]; apply sumFin_ext; intro b2
    rw [← sumFin_mul_left (r0 b0 * r2 b2 * p2Fn b0 b2)]; apply sumFin_ext; intro b1
    have hc : r0 b0 * r1 b1 * r2 b2 = r0 b0 * r2 b2 * r1 b1 := by
      rw [Int.mul_assoc, Int.mul_comm (r1 b1) (r2 b2), ← Int.mul_assoc]
    rw [hc, Int.mul_assoc (r0 b0 * r2 b2), Int.mul_comm (r1 b1) (p2Fn b0 b2), ← Int.mul_assoc]
  have hp12 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * p2Fn b1 b2))) =
      sumFin (fun b1 => sumFin (fun b2 => r1 b1 * r2 b2 * p2Fn b1 b2)) * (n0 : Int) := by
    rw [← hr0s, sumFin_swap]
    rw [sumFin_ext _ _ (fun b1 => sumFin_swap _)]
    rw [← sumFin_mul_right (sumFin r0)]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_right (sumFin r0)]; apply sumFin_ext; intro b2
    rw [← sumFin_mul_left (r1 b1 * r2 b2 * p2Fn b1 b2)]; apply sumFin_ext; intro b0
    rw [Int.mul_comm (r1 b1 * r2 b2 * p2Fn b1 b2) (r0 b0), ← Int.mul_assoc, ← Int.mul_assoc]
  have hd0 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * d2Fn b0))) =
      sumFin (fun b0 => r0 b0 * d2Fn b0) * (n1 : Int) * (n2 : Int) := by
    rw [← hr1s, ← hr2s, Int.mul_assoc, ← sumFin_mul_right (sumFin r1 * sumFin r2)]
    apply sumFin_ext; intro b0
    have hi : ∀ b1, sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * d2Fn b0) =
        r0 b0 * d2Fn b0 * (r1 b1 * sumFin r2) := by
      intro b1; rw [← sumFin_mul_left (r1 b1), ← sumFin_mul_left (r0 b0 * d2Fn b0)]
      apply sumFin_ext; intro b2
      rw [Int.mul_assoc (r0 b0), Int.mul_assoc (r0 b0), Int.mul_comm (r1 b1 * r2 b2) (d2Fn b0), ← Int.mul_assoc (r0 b0)]
    rw [sumFin_ext _ _ hi, sumFin_mul_left (r0 b0 * d2Fn b0), sumFin_mul_right (sumFin r2)]
  have hd1 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * d2Fn b1))) =
      sumFin (fun b1 => r1 b1 * d2Fn b1) * (n0 : Int) * (n2 : Int) := by
    rw [← hr0s, ← hr2s, sumFin_swap, Int.mul_assoc, ← sumFin_mul_right (sumFin r0 * sumFin r2)]
    apply sumFin_ext; intro b1
    have hi : ∀ b0, sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * d2Fn b1) =
        r1 b1 * d2Fn b1 * (r0 b0 * sumFin r2) := by
      intro b0; rw [← sumFin_mul_left (r0 b0), ← sumFin_mul_left (r1 b1 * d2Fn b1)]
      apply sumFin_ext; intro b2
      rw [Int.mul_comm (r0 b0) (r1 b1), Int.mul_assoc (r1 b1), Int.mul_assoc (r1 b1),
          Int.mul_comm (r0 b0 * r2 b2) (d2Fn b1), ← Int.mul_assoc (r1 b1)]
    rw [sumFin_ext _ _ hi, sumFin_mul_left (r1 b1 * d2Fn b1), sumFin_mul_right (sumFin r2)]
  have hd2 : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * d2Fn b2))) =
      sumFin (fun b2 => r2 b2 * d2Fn b2) * (n0 : Int) * (n1 : Int) := by
    rw [← hr0s, ← hr1s, sumFin_ext _ _ (fun b0 => sumFin_swap _), sumFin_swap]
    rw [Int.mul_assoc, ← sumFin_mul_right (sumFin r0 * sumFin r1)]
    apply sumFin_ext; intro b2
    have hi : ∀ b0, sumFin (fun b1 => r0 b0 * r1 b1 * r2 b2 * d2Fn b2) =
        r2 b2 * d2Fn b2 * (r0 b0 * sumFin r1) := by
      intro b0; rw [← sumFin_mul_left (r0 b0), ← sumFin_mul_left (r2 b2 * d2Fn b2)]
      apply sumFin_ext; intro b1
      rw [Int.mul_comm (r2 b2 * d2Fn b2), ← Int.mul_assoc]
    rw [sumFin_ext _ _ hi, sumFin_mul_left (r2 b2 * d2Fn b2), sumFin_mul_right (sumFin r1)]
  have hS : sumFin (fun b0 => sumFin (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2 * S2T))) =
      (n0 : Int) * (n1 : Int) * (n2 : Int) * S2T := by
    rw [← hr0s, ← hr1s, ← hr2s]
    rw [sumFin_ext _ _ (fun b0 => sumFin_ext _ _ (fun b1 => sumFin_mul_right S2T (fun b2 => r0 b0 * r1 b1 * r2 b2)))]
    rw [sumFin_ext _ _ (fun b0 => sumFin_mul_right S2T (fun b1 => sumFin (fun b2 => r0 b0 * r1 b1 * r2 b2)))]
    rw [sumFin_mul_right S2T]; congr 1
    rw [sumFin_ext _ _ (fun b0 => sumFin_ext _ _ (fun b1 => sumFin_mul_left (r0 b0 * r1 b1) r2))]
    rw [sumFin_ext _ _ (fun b0 => by rw [sumFin_mul_right (sumFin r2) (fun b1 => r0 b0 * r1 b1), sumFin_mul_left (r0 b0) r1])]
    rw [sumFin_mul_right (sumFin r2) (fun b0 => r0 b0 * sumFin r1), sumFin_mul_right (sumFin r1) r0]
  rw [hy_eval, hp01, hp02, hp12, hp_pair r0 r1, hp_pair r0 r2, hp_pair r1 r2,
      hd0, hd1, hd2, hS, sumFin3_eq, sumFin3_eq, sumFin3_eq]
  dsimp only [d2Fn, sp_d, sd_d]
  simp only [Int.mul_add]; omega

-- Standalone helper 1: Pair cross-contribution equals `pSum`
theorem crossPair_eq_pSum (M : Fin 9 → Nat) (hge : ∀ u : Fin 9, 1 ≤ M u)
    (hsum : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 = 14) :
    let n0 := M 0 + M 1 + M 2; let n1 := M 3 + M 4 + M 5; let n2 := M 6 + M 7 + M 8
    let c0 := M 0 + M 3 + M 6; let c1 := M 1 + M 4 + M 7; let c2 := M 2 + M 5 + M 8
    let vp0 := vP c0; let vp1 := vP c1; let vp2 := vP c2
    let d2P0 : Int := ((c0 : Int) - 1) * vp0
    let d2P1 : Int := ((c1 : Int) - 1) * vp1
    let d2P2 : Int := ((c2 : Int) - 1) * vp2
    let S2P : Int := ((c0 * (c0 - 1) / 2 : Nat) : Int) * vp0 +
                     ((c1 * (c1 - 1) / 2 : Nat) : Int) * vp1 +
                     ((c2 * (c2 - 1) / 2 : Nat) : Int) * vp2
    let pRow (a0 a1 a2 na : Nat) : Int :=
      let i0 : Int := a0; let i1 : Int := a1; let i2 : Int := a2; let ina : Int := na
      156 * vP na * (
        156 * (i0 * (i0 - 1) * vp0 + i1 * (i1 - 1) * vp1 + i2 * (i2 - 1) * vp2)
        - 26 * (ina - 1) * (i0 * d2P0 + i1 * d2P1 + i2 * d2P2)
        + 2 * ina * (ina - 1) * S2P)
    pairOp9 (fun u => (M u : Int))
      (fun u v => fPair n0 n1 n2 (cellA u) (cellA v) * fPair c0 c1 c2 (cellB u) (cellB v)) =
    pRow (M 0) (M 1) (M 2) n0 + pRow (M 3) (M 4) (M 5) n1 + pRow (M 6) (M 7) (M 8) n2 := by
  intro n0 n1 n2 c0 c1 c2 vp0 vp1 vp2 d2P0 d2P1 d2P2 S2P pRow
  have hc0 : 3 ≤ c0 := by have := hge 0; have := hge 3; have := hge 6; omega
  have hc1 : 3 ≤ c1 := by have := hge 1; have := hge 4; have := hge 7; omega
  have hc2 : 3 ≤ c2 := by have := hge 2; have := hge 5; have := hge 8; omega
  have hcs : c0 + c1 + c2 = 14 := by omega
  let mu (u : Fin 9) : Int := (M u : Int)
  let f2 (a b : Fin 3) : Int := fPair c0 c1 c2 a b
  have hf2_zero : ∀ u : Fin 9, sumFin (fun v : Fin 9 => mu v * f2 (cellB u) (cellB v)) - f2 (cellB u) (cellB u) = 0 := by
    intro u; rw [sumFin9_eq]; dsimp only [mu]
    have b0 : cellB 0 = 0 := rfl; have b1 : cellB 1 = 1 := rfl; have b2 : cellB 2 = 2 := rfl
    have b3 : cellB 3 = 0 := rfl; have b4 : cellB 4 = 1 := rfl; have b5 : cellB 5 = 2 := rfl
    have b6 : cellB 6 = 0 := rfl; have b7 : cellB 7 = 1 := rfl; have b8 : cellB 8 = 2 := rfl
    rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]
    have h0 := fPair_row_sum_zero c0 c1 c2 hc0 hc1 hc2 hcs (cellB u)
    dsimp only [f2]
    have ec0 : (c0 : Int) = (M 0 : Int) + (M 3 : Int) + (M 6 : Int) := by omega
    have ec1 : (c1 : Int) = (M 1 : Int) + (M 4 : Int) + (M 7 : Int) := by omega
    have ec2 : (c2 : Int) = (M 2 : Int) + (M 5 : Int) + (M 8 : Int) := by omega
    rw [ec0, ec1, ec2] at h0; simp only [Int.add_mul] at h0; omega
  let x1 (a b : Fin 3) : Int := if a == b then vP (szOf n0 n1 n2 a) else 0
  let d1P (a : Fin 3) : Int := ((szOf n0 n1 n2 a : Int) - 1) * vP (szOf n0 n1 n2 a)
  let S1P : Int := ((n0 * (n0 - 1) / 2 : Nat) : Int) * vP n0 +
                   ((n1 * (n1 - 1) / 2 : Nat) : Int) * vP n1 +
                   ((n2 * (n2 - 1) / 2 : Nat) : Int) * vP n2
  have hf1_eq : ∀ a b : Fin 3, fPair n0 n1 n2 a b = 156 * x1 a b - 13 * d1P a - 13 * d1P b + 2 * S1P := by
    intro a b; dsimp only [fPair, x1, d1P, S1P]
    match a, b with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => simp [szOf]; omega
  have hpair_orth : pairOp9 mu (fun u v => fPair n0 n1 n2 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) =
      156 * pairOp9 mu (fun u v => x1 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) := by
    have hrew : pairOp9 mu (fun u v => fPair n0 n1 n2 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) =
        pairOp9 mu (fun u v =>
          156 * (x1 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) -
          (13 * d1P (cellA u)) * f2 (cellB u) (cellB v) -
          (13 * d1P (cellA v)) * f2 (cellB u) (cellB v) +
          (2 * S1P) * f2 (cellB u) (cellB v)) := by
      apply pairOp9_ext; intro u v; rw [hf1_eq]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_assoc]
    rw [hrew, pairOp9_add, pairOp9_sub, pairOp9_sub, pairOp9_mul_left]
    have z1 : pairOp9 mu (fun u v => (13 * d1P (cellA u)) * f2 (cellB u) (cellB v)) = 0 :=
      pairOp9_kill_right mu (fun u => 13 * d1P (cellA u)) (fun u v => f2 (cellB u) (cellB v)) hf2_zero
    have z2 : pairOp9 mu (fun u v => (13 * d1P (cellA v)) * f2 (cellB u) (cellB v)) = 0 := by
      rw [← pairOp9_swap mu (fun u v => (13 * d1P (cellA v)) * f2 (cellB u) (cellB v))]
      have heq : pairOp9 mu (fun u v => (13 * d1P (cellA u)) * f2 (cellB v) (cellB u)) =
          pairOp9 mu (fun u v => (13 * d1P (cellA u)) * f2 (cellB u) (cellB v)) :=
        pairOp9_ext _ _ _ (fun u v => by dsimp only [f2]; rw [fPair_symm])
      rw [heq]; exact z1
    have z3 : pairOp9 mu (fun u v => (2 * S1P) * f2 (cellB u) (cellB v)) = 0 :=
      pairOp9_kill_right mu (fun _ => 2 * S1P) (fun u v => f2 (cellB u) (cellB v)) hf2_zero
    omega
  have hx_split : ∀ u v : Fin 9,
      x1 (cellA u) (cellA v) =
      (if cellA u == 0 && cellA v == 0 then vP n0 else 0) +
      (if cellA u == 1 && cellA v == 1 then vP n1 else 0) +
      (if cellA u == 2 && cellA v == 2 then vP n2 else 0) := by
    intro u v; dsimp only [x1]
    match cellA u, cellA v with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => simp [szOf]
  have hblk : ∀ (k : Fin 3) (vk : Int),
      pairOp9 mu (fun u v => (if cellA u == k && cellA v == k then vk else 0) * f2 (cellB u) (cellB v)) =
      vk * (sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * f2 a b)) -
        sumFin (fun a : Fin 3 => mu ⟨a.val + k.val * 3, by omega⟩ * f2 a a)) := by
    intro k vk
    have hfac : pairOp9 mu (fun u v => (if cellA u == k && cellA v == k then vk else 0) * f2 (cellB u) (cellB v)) =
        vk * pairOp9 mu (fun u v => if cellA u == k && cellA v == k then f2 (cellB u) (cellB v) else 0) := by
      rw [← pairOp9_mul_left vk]; apply pairOp9_ext; intro u v
      cases (cellA u == k && cellA v == k) <;> simp
    rw [hfac]; congr 1; unfold pairOp9; dsimp only
    have hcb : ∀ a : Fin 3, cellB ⟨a.val + k.val * 3, by omega⟩ = a := fun a => by
      apply Fin.ext; dsimp only [cellB]; have := a.isLt; omega
    have s1 : sumFin (fun u => sumFin (fun v => mu u * mu v * if cellA u == k && cellA v == k then f2 (cellB u) (cellB v) else 0)) =
        sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
          mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * f2 a b)) := by
      have e1 : ∀ u, sumFin (fun v => mu u * mu v * if cellA u == k && cellA v == k then f2 (cellB u) (cellB v) else 0) =
          if cellA u == k then
            sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * f2 (cellB u) b)
          else 0 := by
        intro u; cases hu : (cellA u == k)
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumFin_const]
        · simp only [Bool.true_and, ↓reduceIte]
          have e1' : sumFin (fun v => mu u * mu v * if cellA v == k then f2 (cellB u) (cellB v) else 0) =
              sumFin (fun v => if cellA v == k then mu u * mu v * f2 (cellB u) (cellB v) else 0) :=
            sumFin_ext _ _ (fun v => by cases cellA v == k <;> simp [Int.mul_zero])
          rw [e1', sumFin9_row_filt k (fun v => mu u * mu v * f2 (cellB u) (cellB v))]
          apply sumFin_ext; intro b; rw [hcb b]
      rw [sumFin_ext _ _ e1, sumFin9_row_filt k (fun u => sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * f2 (cellB u) b))]
      apply sumFin_ext; intro a; apply sumFin_ext; intro b; rw [hcb a]
    have s2 : sumFin (fun u => mu u * if cellA u == k && cellA u == k then f2 (cellB u) (cellB u) else 0) =
        sumFin (fun a : Fin 3 => mu ⟨a.val + k.val * 3, by omega⟩ * f2 a a) := by
      have e2 : sumFin (fun u => mu u * if cellA u == k && cellA u == k then f2 (cellB u) (cellB u) else 0) =
          sumFin (fun u => if cellA u == k then mu u * f2 (cellB u) (cellB u) else 0) :=
        sumFin_ext _ _ (fun u => by cases cellA u == k <;> simp [Int.mul_zero])
      rw [e2, sumFin9_row_filt k (fun u => mu u * f2 (cellB u) (cellB u))]
      apply sumFin_ext; intro a; rw [hcb a]
    rw [s1, s2]
  have hsp : pairOp9 mu (fun u v => x1 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) =
      pairOp9 mu (fun u v => (if cellA u == 0 && cellA v == 0 then vP n0 else 0) * f2 (cellB u) (cellB v)) +
      pairOp9 mu (fun u v => (if cellA u == 1 && cellA v == 1 then vP n1 else 0) * f2 (cellB u) (cellB v)) +
      pairOp9 mu (fun u v => (if cellA u == 2 && cellA v == 2 then vP n2 else 0) * f2 (cellB u) (cellB v)) := by
    rw [← pairOp9_add, ← pairOp9_add]; apply pairOp9_ext; intro u v
    rw [hx_split u v, Int.add_mul, Int.add_mul]
  change pairOp9 mu (fun u v => fPair n0 n1 n2 (cellA u) (cellA v) * f2 (cellB u) (cellB v)) = _
  rw [hpair_orth, hsp, hblk 0 (vP n0), hblk 1 (vP n1), hblk 2 (vP n2)]
  have hf2_form : ∀ u v : Fin 3, f2 u v =
      156 * (if u == v then (match u with | ⟨0,_⟩ => vp0 | ⟨1,_⟩ => vp1 | ⟨2,_⟩ => vp2) else 0) -
      13 * ((match u with | ⟨0,_⟩ => d2P0 | ⟨1,_⟩ => d2P1 | ⟨2,_⟩ => d2P2) +
            (match v with | ⟨0,_⟩ => d2P0 | ⟨1,_⟩ => d2P1 | ⟨2,_⟩ => d2P2)) + 2 * S2P := by
    intro u v; match u, v with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
  have hrow_eval : ∀ (k : Fin 3) (a0 a1 a2 na : Nat),
      mu ⟨0 + k.val * 3, by omega⟩ = a0 → mu ⟨1 + k.val * 3, by omega⟩ = a1 → mu ⟨2 + k.val * 3, by omega⟩ = a2 →
      (na : Int) = (a0 : Int) + (a1 : Int) + (a2 : Int) →
      sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * f2 a b)) -
      sumFin (fun a : Fin 3 => mu ⟨a.val + k.val * 3, by omega⟩ * f2 a a) =
      156 * ((a0 : Int) * ((a0 : Int) - 1) * vp0 + (a1 : Int) * ((a1 : Int) - 1) * vp1 +
             (a2 : Int) * ((a2 : Int) - 1) * vp2) -
      26 * ((na : Int) - 1) * ((a0 : Int) * d2P0 + (a1 : Int) * d2P1 + (a2 : Int) * d2P2) +
      2 * (na : Int) * ((na : Int) - 1) * S2P := by
    intro k a0 a1 a2 na e0 e1 e2 ena
    have hb := pairBlock_eq a0 a1 a2 vp0 vp1 vp2 d2P0 d2P1 d2P2 S2P
    rw [ena, ← hb]
    have hm : ∀ a : Fin 3, mu ⟨a.val + k.val * 3, by omega⟩ =
        match a with | ⟨0,_⟩ => (a0 : Int) | ⟨1,_⟩ => (a1 : Int) | ⟨2,_⟩ => (a2 : Int) := fun a => by
      match a with | ⟨0,_⟩ => exact e0 | ⟨1,_⟩ => exact e1 | ⟨2,_⟩ => exact e2
    congr 1
    · apply sumFin_ext; intro a; apply sumFin_ext; intro b; rw [hm a, hm b, hf2_form a b]
    · apply sumFin_ext; intro a; rw [hm a, hf2_form a a]
  rw [hrow_eval 0 (M 0) (M 1) (M 2) n0 rfl rfl rfl (by omega),
      hrow_eval 1 (M 3) (M 4) (M 5) n1 rfl rfl rfl (by omega),
      hrow_eval 2 (M 6) (M 7) (M 8) n2 rfl rfl rfl (by omega)]
  dsimp only [pRow]
  simp only [Int.mul_add, Int.mul_assoc]

-- Standalone helper 2a: Single row block of `triOp9`
theorem triOp9_row_blk (mu : Fin 9 → Int) (g2 : Fin 3 → Fin 3 → Fin 3 → Int) (k : Fin 3) (vk : Int) :
    triOp9 mu (fun u v w => (if cellA u == k && cellA v == k && cellA w == k then vk else 0) * g2 (cellB u) (cellB v) (cellB w)) =
    vk * triBlock3 (fun a => mu ⟨a.val + k.val * 3, by omega⟩) g2 := by
  have hfactor : triOp9 mu (fun u v w => (if cellA u == k && cellA v == k && cellA w == k then vk else 0) * g2 (cellB u) (cellB v) (cellB w)) =
      vk * triOp9 mu (fun u v w => if cellA u == k && cellA v == k && cellA w == k then g2 (cellB u) (cellB v) (cellB w) else 0) := by
    rw [← triOp9_mul_left vk]; apply triOp9_ext; intro u v w
    cases (cellA u == k && cellA v == k && cellA w == k) <;> simp
  rw [hfactor]; apply congrArg (vk * ·)
  unfold triOp9 triBlock3; dsimp only
  have hcb : ∀ a : Fin 3, cellB ⟨a.val + k.val * 3, by omega⟩ = a := fun a => by
    apply Fin.ext; dsimp only [cellB]; have := a.isLt; omega
  have s0 : sumFin (fun u => sumFin (fun v => sumFin (fun w =>
      mu u * mu v * mu w * if cellA u == k && cellA v == k && cellA w == k then g2 (cellB u) (cellB v) (cellB w) else 0))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * mu ⟨c.val + k.val * 3, by omega⟩ * g2 a b c))) := by
    have e1 : ∀ u v, sumFin (fun w => mu u * mu v * mu w * if cellA u == k && cellA v == k && cellA w == k then g2 (cellB u) (cellB v) (cellB w) else 0) =
        if cellA u == k && cellA v == k then
          sumFin (fun c : Fin 3 => mu u * mu v * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) (cellB v) c)
        else 0 := by
      intro u v; cases hu : (cellA u == k && cellA v == k)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumFin_const]
      · simp only [Bool.true_and, ↓reduceIte]
        have e1' : sumFin (fun w => mu u * mu v * mu w * if cellA w == k then g2 (cellB u) (cellB v) (cellB w) else 0) =
            sumFin (fun w => if cellA w == k then mu u * mu v * mu w * g2 (cellB u) (cellB v) (cellB w) else 0) :=
          sumFin_ext _ _ (fun w => by cases cellA w == k <;> simp [Int.mul_zero])
        rw [e1', sumFin9_row_filt k (fun w => mu u * mu v * mu w * g2 (cellB u) (cellB v) (cellB w))]
        apply sumFin_ext; intro c; rw [hcb c]
    rw [sumFin_ext _ _ (fun u => sumFin_ext _ _ (fun v => e1 u v))]
    have e2 : ∀ u, sumFin (fun v => if cellA u == k && cellA v == k then
          sumFin (fun c : Fin 3 => mu u * mu v * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) (cellB v) c) else 0) =
        if cellA u == k then
          sumFin (fun b : Fin 3 => sumFin (fun c : Fin 3 =>
            mu u * mu ⟨b.val + k.val * 3, by omega⟩ * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) b c))
        else 0 := by
      intro u; cases hu : (cellA u == k)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_const]; rfl
      · simp only [Bool.true_and, ↓reduceIte]
        rw [sumFin9_row_filt k (fun v => sumFin (fun c : Fin 3 => mu u * mu v * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) (cellB v) c))]
        apply sumFin_ext; intro b; apply sumFin_ext; intro c; rw [hcb b]
    rw [sumFin_ext _ _ e2, sumFin9_row_filt k (fun u => sumFin (fun b : Fin 3 => sumFin (fun c : Fin 3 =>
      mu u * mu ⟨b.val + k.val * 3, by omega⟩ * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) b c)))]
    apply sumFin_ext; intro a; apply sumFin_ext; intro b; apply sumFin_ext; intro c; rw [hcb a]
  have s1 : sumFin (fun u => sumFin (fun w =>
      mu u * mu w * if cellA u == k && cellA u == k && cellA w == k then g2 (cellB u) (cellB u) (cellB w) else 0)) =
      sumFin (fun a => sumFin (fun c =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨c.val + k.val * 3, by omega⟩ * g2 a a c)) := by
    have e1 : ∀ u, sumFin (fun w => mu u * mu w * if cellA u == k && cellA u == k && cellA w == k then g2 (cellB u) (cellB u) (cellB w) else 0) =
        if cellA u == k then
          sumFin (fun c : Fin 3 => mu u * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) (cellB u) c)
        else 0 := by
      intro u; cases hu : (cellA u == k)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumFin_const]
      · simp only [Bool.true_and, ↓reduceIte]
        have e1' : sumFin (fun w => mu u * mu w * if cellA w == k then g2 (cellB u) (cellB u) (cellB w) else 0) =
            sumFin (fun w => if cellA w == k then mu u * mu w * g2 (cellB u) (cellB u) (cellB w) else 0) :=
          sumFin_ext _ _ (fun w => by cases cellA w == k <;> simp [Int.mul_zero])
        rw [e1', sumFin9_row_filt k (fun w => mu u * mu w * g2 (cellB u) (cellB u) (cellB w))]
        apply sumFin_ext; intro c; rw [hcb c]
    rw [sumFin_ext _ _ e1, sumFin9_row_filt k (fun u => sumFin (fun c : Fin 3 => mu u * mu ⟨c.val + k.val * 3, by omega⟩ * g2 (cellB u) (cellB u) c))]
    apply sumFin_ext; intro a; apply sumFin_ext; intro c; rw [hcb a]
  have s2 : sumFin (fun u => sumFin (fun v =>
      mu u * mu v * if cellA u == k && cellA v == k && cellA u == k then g2 (cellB u) (cellB v) (cellB u) else 0)) =
      sumFin (fun a => sumFin (fun b =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * g2 a b a)) := by
    have e1 : ∀ u, sumFin (fun v => mu u * mu v * if cellA u == k && cellA v == k && cellA u == k then g2 (cellB u) (cellB v) (cellB u) else 0) =
        if cellA u == k then
          sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * g2 (cellB u) b (cellB u))
        else 0 := by
      intro u; cases hu : (cellA u == k)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumFin_const]
      · simp only [Bool.true_and, Bool.and_true, ↓reduceIte]
        have e1' : sumFin (fun v => mu u * mu v * if cellA v == k then g2 (cellB u) (cellB v) (cellB u) else 0) =
            sumFin (fun v => if cellA v == k then mu u * mu v * g2 (cellB u) (cellB v) (cellB u) else 0) :=
          sumFin_ext _ _ (fun v => by cases cellA v == k <;> simp [Int.mul_zero])
        rw [e1', sumFin9_row_filt k (fun v => mu u * mu v * g2 (cellB u) (cellB v) (cellB u))]
        apply sumFin_ext; intro b; rw [hcb b]
    rw [sumFin_ext _ _ e1, sumFin9_row_filt k (fun u => sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * g2 (cellB u) b (cellB u)))]
    apply sumFin_ext; intro a; apply sumFin_ext; intro b; rw [hcb a]
  have s3 : sumFin (fun u => sumFin (fun v =>
      mu u * mu v * if cellA u == k && cellA v == k && cellA v == k then g2 (cellB u) (cellB v) (cellB v) else 0)) =
      sumFin (fun a => sumFin (fun b =>
        mu ⟨a.val + k.val * 3, by omega⟩ * mu ⟨b.val + k.val * 3, by omega⟩ * g2 a b b)) := by
    have e1 : ∀ u, sumFin (fun v => mu u * mu v * if cellA u == k && cellA v == k && cellA v == k then g2 (cellB u) (cellB v) (cellB v) else 0) =
        if cellA u == k then
          sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * g2 (cellB u) b b)
        else 0 := by
      intro u; cases hu : (cellA u == k)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumFin_const]
      · simp only [Bool.true_and, Bool.and_self, ↓reduceIte]
        have e1' : sumFin (fun v => mu u * mu v * if cellA v == k then g2 (cellB u) (cellB v) (cellB v) else 0) =
            sumFin (fun v => if cellA v == k then mu u * mu v * g2 (cellB u) (cellB v) (cellB v) else 0) :=
          sumFin_ext _ _ (fun v => by cases cellA v == k <;> simp [Int.mul_zero])
        rw [e1', sumFin9_row_filt k (fun v => mu u * mu v * g2 (cellB u) (cellB v) (cellB v))]
        apply sumFin_ext; intro b; rw [hcb b]
    rw [sumFin_ext _ _ e1, sumFin9_row_filt k (fun u => sumFin (fun b : Fin 3 => mu u * mu ⟨b.val + k.val * 3, by omega⟩ * g2 (cellB u) b b))]
    apply sumFin_ext; intro a; apply sumFin_ext; intro b; rw [hcb a]
  have s4 : sumFin (fun u => mu u * if cellA u == k && cellA u == k && cellA u == k then g2 (cellB u) (cellB u) (cellB u) else 0) =
      sumFin (fun a => mu ⟨a.val + k.val * 3, by omega⟩ * g2 a a a) := by
    have e4 : sumFin (fun u => mu u * if cellA u == k && cellA u == k && cellA u == k then g2 (cellB u) (cellB u) (cellB u) else 0) =
        sumFin (fun u => if cellA u == k then mu u * g2 (cellB u) (cellB u) (cellB u) else 0) :=
      sumFin_ext _ _ (fun u => by cases cellA u == k <;> simp [Int.mul_zero])
    rw [e4, sumFin9_row_filt k (fun u => mu u * g2 (cellB u) (cellB u) (cellB u))]
    apply sumFin_ext; intro a; rw [hcb a]
  rw [s0, s1, s2, s3, s4]

-- Standalone helper 2b: Triple same-row blocks split
theorem triOp9_same_rows (mu : Fin 9 → Int) (n0 n1 n2 : Nat) (g2 : Fin 3 → Fin 3 → Fin 3 → Int) :
    let y1_same (a b c : Fin 3) : Int := if a == b && b == c then vT (szOf n0 n1 n2 a) else 0
    triOp9 mu (fun u v w => y1_same (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
    vT n0 * triBlock3 (fun a => mu ⟨a.val, by omega⟩) g2 +
    vT n1 * triBlock3 (fun a => mu ⟨a.val + 3, by omega⟩) g2 +
    vT n2 * triBlock3 (fun a => mu ⟨a.val + 6, by omega⟩) g2 := by
  intro y1_same
  have h0 : ∀ (u v w : Fin 9),
      y1_same (cellA u) (cellA v) (cellA w) =
      (if cellA u == 0 && cellA v == 0 && cellA w == 0 then vT n0 else 0) +
      (if cellA u == 1 && cellA v == 1 && cellA w == 1 then vT n1 else 0) +
      (if cellA u == 2 && cellA v == 2 && cellA w == 2 then vT n2 else 0) := by
    intro u v w; dsimp only [y1_same]
    match cellA u, cellA v, cellA w with
    | ⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨2,_⟩ => simp [szOf]
  have hsplit : triOp9 mu (fun u v w => y1_same (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
      triOp9 mu (fun u v w => (if cellA u == 0 && cellA v == 0 && cellA w == 0 then vT n0 else 0) * g2 (cellB u) (cellB v) (cellB w)) +
      triOp9 mu (fun u v w => (if cellA u == 1 && cellA v == 1 && cellA w == 1 then vT n1 else 0) * g2 (cellB u) (cellB v) (cellB w)) +
      triOp9 mu (fun u v w => (if cellA u == 2 && cellA v == 2 && cellA w == 2 then vT n2 else 0) * g2 (cellB u) (cellB v) (cellB w)) := by
    rw [← triOp9_add, ← triOp9_add]; apply triOp9_ext; intro u v w
    rw [h0 u v w, Int.add_mul, Int.add_mul]
  rw [hsplit, triOp9_row_blk mu g2 0 (vT n0), triOp9_row_blk mu g2 1 (vT n1), triOp9_row_blk mu g2 2 (vT n2)]
  have hf0 : (fun a : Fin 3 => mu ⟨a.val + (0 : Fin 3).val * 3, by omega⟩) = (fun a : Fin 3 => mu ⟨a.val, by omega⟩) :=
    funext (fun a => congrArg mu (fin9_row0 a))
  have hf1 : (fun a : Fin 3 => mu ⟨a.val + (1 : Fin 3).val * 3, by omega⟩) = (fun a : Fin 3 => mu ⟨a.val + 3, by omega⟩) :=
    funext (fun a => congrArg mu (fin9_row1 a))
  have hf2 : (fun a : Fin 3 => mu ⟨a.val + (2 : Fin 3).val * 3, by omega⟩) = (fun a : Fin 3 => mu ⟨a.val + 6, by omega⟩) :=
    funext (fun a => congrArg mu (fin9_row2 a))
  rw [hf0, hf1, hf2]

-- Standalone helper 3: Triple distinct-row reduction (`6 × 2 = 12` times single `(0,1,2)` block)
theorem triOp9_dist_rows (mu : Fin 9 → Int) (g2 : Fin 3 → Fin 3 → Fin 3 → Int)
    (h12 : ∀ a b c, g2 a b c = g2 b a c) (h23 : ∀ a b c, g2 a b c = g2 a c b) :
    let y1_dist (a b c : Fin 3) : Int := if a != b && a != c && b != c then vT_diff else 0
    triOp9 mu (fun u v w => y1_dist (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
    12 * sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
      mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ * g2 b0 b1 b2))) := by
  intro y1_dist
  unfold triOp9; dsimp only
  have z12 : sumFin (fun u => sumFin (fun w => mu u * mu w * (y1_dist (cellA u) (cellA u) (cellA w) * g2 (cellB u) (cellB u) (cellB w)))) = 0 := by
    have h0 : ∀ u w, y1_dist (cellA u) (cellA u) (cellA w) = 0 := fun u w => by simp [y1_dist]
    simp only [h0, Int.zero_mul, Int.mul_zero, sumFin_const]
  have z13 : sumFin (fun u => sumFin (fun v => mu u * mu v * (y1_dist (cellA u) (cellA v) (cellA u) * g2 (cellB u) (cellB v) (cellB u)))) = 0 := by
    have h0 : ∀ u v, y1_dist (cellA u) (cellA v) (cellA u) = 0 := fun u v => by simp [y1_dist]
    simp only [h0, Int.zero_mul, Int.mul_zero, sumFin_const]
  have z23 : sumFin (fun u => sumFin (fun v => mu u * mu v * (y1_dist (cellA u) (cellA v) (cellA v) * g2 (cellB u) (cellB v) (cellB v)))) = 0 := by
    have h0 : ∀ u v, y1_dist (cellA u) (cellA v) (cellA v) = 0 := fun u v => by simp [y1_dist]
    simp only [h0, Int.zero_mul, Int.mul_zero, sumFin_const]
  have zall : sumFin (fun u => mu u * (y1_dist (cellA u) (cellA u) (cellA u) * g2 (cellB u) (cellB u) (cellB u))) = 0 := by
    have h0 : ∀ u, y1_dist (cellA u) (cellA u) (cellA u) = 0 := fun u => by simp [y1_dist]
    simp only [h0, Int.zero_mul, Int.mul_zero, sumFin_const]
  rw [z12, z13, z23, zall]
  have hsplit9 : ∀ (F : Fin 9 → Int),
      sumFin F =
      sumFin (fun k : Fin 3 => sumFin (fun b : Fin 3 => F ⟨b.val + k.val * 3, by omega⟩)) := by
    intro F; simp only [sumFin9_eq, sumFin3_eq]
    rw [fin9_row0, fin9_row0, fin9_row0, fin9_row1, fin9_row1, fin9_row1, fin9_row2, fin9_row2, fin9_row2,
        fin9_idx_0, fin9_idx_1, fin9_idx_2, fin9_idx_3, fin9_idx_4, fin9_idx_5, fin9_idx_6, fin9_idx_7, fin9_idx_8]
    omega
  let B (k0 k1 k2 : Fin 3) : Int :=
    sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
      mu ⟨b0.val + k0.val * 3, by omega⟩ * mu ⟨b1.val + k1.val * 3, by omega⟩ *
      mu ⟨b2.val + k2.val * 3, by omega⟩ * (y1_dist k0 k1 k2 * g2 b0 b1 b2))))
  have hA : ∀ (k : Fin 3) (b : Fin 3), cellA ⟨b.val + k.val * 3, by omega⟩ = k := fun k b => by
    apply Fin.ext; dsimp only [cellA]; have := b.isLt; omega
  have hB : ∀ (k : Fin 3) (b : Fin 3), cellB ⟨b.val + k.val * 3, by omega⟩ = b := fun k b => by
    apply Fin.ext; dsimp only [cellB]; have := b.isLt; omega
  have hstep : ∀ (F : Fin 9 → Fin 9 → Fin 9 → Int),
      sumFin (fun u => sumFin (fun v => sumFin (fun w => F u v w))) =
      sumFin (fun k0 : Fin 3 => sumFin (fun k1 : Fin 3 => sumFin (fun k2 : Fin 3 =>
        sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
          F ⟨b0.val + k0.val * 3, by omega⟩ ⟨b1.val + k1.val * 3, by omega⟩ ⟨b2.val + k2.val * 3, by omega⟩)))))) := by
    intro F
    rw [hsplit9 (fun u => sumFin (fun v => sumFin (fun w => F u v w)))]
    apply sumFin_ext; intro k0
    have h2 : ∀ b0 : Fin 3, sumFin (fun v => sumFin (fun w => F ⟨b0.val + k0.val * 3, by omega⟩ v w)) =
        sumFin (fun k1 : Fin 3 => sumFin (fun k2 : Fin 3 =>
          sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
            F ⟨b0.val + k0.val * 3, by omega⟩ ⟨b1.val + k1.val * 3, by omega⟩ ⟨b2.val + k2.val * 3, by omega⟩)))) := by
      intro b0
      rw [hsplit9 (fun v => sumFin (fun w => F ⟨b0.val + k0.val * 3, by omega⟩ v w))]
      apply sumFin_ext; intro k1
      rw [sumFin_ext _ _ (fun b1 => hsplit9 (fun w => F ⟨b0.val + k0.val * 3, by omega⟩ ⟨b1.val + k1.val * 3, by omega⟩ w))]
      rw [sumFin_swap]
    rw [sumFin_ext _ _ h2, sumFin_swap]
    apply sumFin_ext; intro k1; rw [sumFin_swap]
  have hfull : sumFin (fun u => sumFin (fun v => sumFin (fun w =>
      mu u * mu v * mu w * (y1_dist (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w))))) =
      B 0 1 2 + B 0 2 1 + B 1 0 2 + B 1 2 0 + B 2 0 1 + B 2 1 0 := by
    rw [hstep]
    have hrewB : ∀ k0 k1 k2 : Fin 3,
        sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
          mu ⟨b0.val + k0.val * 3, by omega⟩ * mu ⟨b1.val + k1.val * 3, by omega⟩ *
          mu ⟨b2.val + k2.val * 3, by omega⟩ *
          (y1_dist (cellA ⟨b0.val + k0.val * 3, by omega⟩) (cellA ⟨b1.val + k1.val * 3, by omega⟩)
                   (cellA ⟨b2.val + k2.val * 3, by omega⟩) *
           g2 (cellB ⟨b0.val + k0.val * 3, by omega⟩) (cellB ⟨b1.val + k1.val * 3, by omega⟩)
              (cellB ⟨b2.val + k2.val * 3, by omega⟩))))) = B k0 k1 k2 := by
      intro k0 k1 k2; dsimp only [B]
      apply sumFin_ext; intro b0; apply sumFin_ext; intro b1; apply sumFin_ext; intro b2
      rw [hA k0 b0, hA k1 b1, hA k2 b2, hB k0 b0, hB k1 b1, hB k2 b2]
    rw [sumFin_ext _ _ (fun k0 => sumFin_ext _ _ (fun k1 => sumFin_ext _ _ (fun k2 => hrewB k0 k1 k2)))]
    simp only [sumFin3_eq]
    have z : ∀ k0 k1 k2 : Fin 3, (k0 != k1 && k0 != k2 && k1 != k2) = false → B k0 k1 k2 = 0 := by
      intro k0 k1 k2 hf; dsimp only [B, y1_dist]; simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, sumFin_const]
    rw [z 0 0 0 rfl, z 0 0 1 rfl, z 0 0 2 rfl, z 0 1 0 rfl, z 0 1 1 rfl, z 0 2 0 rfl, z 0 2 2 rfl,
        z 1 0 0 rfl, z 1 0 1 rfl, z 1 1 0 rfl, z 1 1 1 rfl, z 1 1 2 rfl, z 1 2 1 rfl, z 1 2 2 rfl,
        z 2 0 0 rfl, z 2 0 2 rfl, z 2 1 1 rfl, z 2 1 2 rfl, z 2 2 0 rfl, z 2 2 1 rfl, z 2 2 2 rfl]
    omega
  rw [hfull]
  let S0 := sumFin (fun b0 : Fin 3 => sumFin (fun b1 : Fin 3 => sumFin (fun b2 : Fin 3 =>
    mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ * g2 b0 b1 b2)))
  have hy_val : ∀ k0 k1 k2 : Fin 3, (k0 != k1 && k0 != k2 && k1 != k2) = true → y1_dist k0 k1 k2 = 2 := by
    intro k0 k1 k2 ht; dsimp only [y1_dist, vT_diff]; simp [ht]
  have e012 : B 0 1 2 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 0 1 2 rfl]
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]; rfl
  have e021 : B 0 2 1 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 0 2 1 rfl]
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [sumFin_swap, ← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [h23 b0 b2 b1, fin9_row0 b0, fin9_row1 b1, fin9_row2 b2]
    have hcomm : mu ⟨b0.val, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ =
        mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ := by
      rw [Int.mul_assoc, Int.mul_comm (mu ⟨b2.val + 6, by omega⟩) (mu ⟨b1.val + 3, by omega⟩), ← Int.mul_assoc]
    rw [hcomm, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
  have e102 : B 1 0 2 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 1 0 2 rfl]
    rw [sumFin_swap, ← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [h12 b1 b0 b2, fin9_row0 b0, fin9_row1 b1, fin9_row2 b2]
    have hcomm : mu ⟨b1.val + 3, by omega⟩ * mu ⟨b0.val, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ =
        mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ := by
      rw [Int.mul_comm (mu ⟨b1.val + 3, by omega⟩) (mu ⟨b0.val, by omega⟩)]
    rw [hcomm, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
  have e120 : B 1 2 0 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 1 2 0 rfl]
    rw [sumFin_ext _ _ (fun b1 => sumFin_swap _), sumFin_swap]
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [h23 b1 b2 b0, h12 b1 b0 b2, fin9_row0 b0, fin9_row1 b1, fin9_row2 b2]
    have hcomm : mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ * mu ⟨b0.val, by omega⟩ =
        mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ := by
      rw [Int.mul_comm (mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩), ← Int.mul_assoc]
    rw [hcomm, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
  have e201 : B 2 0 1 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 2 0 1 rfl]
    rw [sumFin_swap, ← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [sumFin_swap, ← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [h12 b2 b0 b1, h23 b0 b2 b1, fin9_row0 b0, fin9_row1 b1, fin9_row2 b2]
    have hcomm : mu ⟨b2.val + 6, by omega⟩ * mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ =
        mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ := by
      rw [Int.mul_comm (mu ⟨b2.val + 6, by omega⟩) (mu ⟨b0.val, by omega⟩),
          Int.mul_assoc, Int.mul_comm (mu ⟨b2.val + 6, by omega⟩), ← Int.mul_assoc]
    rw [hcomm, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
  have e210 : B 2 1 0 = 2 * S0 := by
    dsimp only [B, S0]; rw [hy_val 2 1 0 rfl]
    rw [sumFin_ext _ _ (fun b2 => sumFin_swap _), sumFin_swap]
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b0
    rw [sumFin_swap, ← sumFin_mul_left 2]; apply sumFin_ext; intro b1
    rw [← sumFin_mul_left 2]; apply sumFin_ext; intro b2
    rw [h12 b2 b1 b0, h23 b1 b2 b0, h12 b1 b0 b2, fin9_row0 b0, fin9_row1 b1, fin9_row2 b2]
    have hcomm : mu ⟨b2.val + 6, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b0.val, by omega⟩ =
        mu ⟨b0.val, by omega⟩ * mu ⟨b1.val + 3, by omega⟩ * mu ⟨b2.val + 6, by omega⟩ := by
      rw [Int.mul_comm (mu ⟨b2.val + 6, by omega⟩) (mu ⟨b1.val + 3, by omega⟩),
          Int.mul_comm _ (mu ⟨b0.val, by omega⟩), ← Int.mul_assoc]
    rw [hcomm, ← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc]
  rw [e012, e021, e102, e120, e201, e210]; omega

/-- Master harmonic-orthogonality identity: `crossVal M = crossFast (M 0) ... (M 8)`. -/
theorem crossVal_eq_crossFast (M : Fin 9 → Nat) (hge : ∀ u : Fin 9, 1 ≤ M u)
    (hsum : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 = 14) :
    crossVal M = crossFast (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) (M 7) (M 8) := by
  let n0 := M 0 + M 1 + M 2; let n1 := M 3 + M 4 + M 5; let n2 := M 6 + M 7 + M 8
  let c0 := M 0 + M 3 + M 6; let c1 := M 1 + M 4 + M 7; let c2 := M 2 + M 5 + M 8
  have hc0 : 3 ≤ c0 := by have := hge 0; have := hge 3; have := hge 6; omega
  have hc1 : 3 ≤ c1 := by have := hge 1; have := hge 4; have := hge 7; omega
  have hc2 : 3 ≤ c2 := by have := hge 2; have := hge 5; have := hge 8; omega
  have hcs : c0 + c1 + c2 = 14 := by omega
  let mu (u : Fin 9) : Int := (M u : Int)
  let g2 (a b c : Fin 3) : Int := gTriple c0 c1 c2 a b c
  have hg2_zero : ∀ u v : Fin 9,
      sumFin (fun w : Fin 9 => mu w * g2 (cellB u) (cellB v) (cellB w)) -
      g2 (cellB u) (cellB v) (cellB u) - g2 (cellB u) (cellB v) (cellB v) = 0 := by
    intro u v; rw [sumFin9_eq]; dsimp only [mu]
    have b0 : cellB 0 = 0 := rfl; have b1 : cellB 1 = 1 := rfl; have b2 : cellB 2 = 2 := rfl
    have b3 : cellB 3 = 0 := rfl; have b4 : cellB 4 = 1 := rfl; have b5 : cellB 5 = 2 := rfl
    have b6 : cellB 6 = 0 := rfl; have b7 : cellB 7 = 1 := rfl; have b8 : cellB 8 = 2 := rfl
    rw [b0, b1, b2, b3, b4, b5, b6, b7, b8]
    have h0 := gTriple_pair_sum_zero c0 c1 c2 hc0 hc1 hc2 hcs (cellB u) (cellB v)
    dsimp only [g2]
    have ec0 : (c0 : Int) = (M 0 : Int) + (M 3 : Int) + (M 6 : Int) := by omega
    have ec1 : (c1 : Int) = (M 1 : Int) + (M 4 : Int) + (M 7 : Int) := by omega
    have ec2 : (c2 : Int) = (M 2 : Int) + (M 5 : Int) + (M 8 : Int) := by omega
    rw [ec0, ec1, ec2] at h0; simp only [Int.add_mul] at h0; omega
  let p1 (a b : Fin 3) : Int :=
    if a == b then ((szOf n0 n1 n2 a : Int) - 2) * vT (szOf n0 n1 n2 a)
    else
      let other : Nat :=
        if (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) then n2
        else if (a.val == 0 && b.val == 2) || (a.val == 2 && b.val == 0) then n1
        else n0
      (other : Int) * vT_diff
  let d1T (a : Fin 3) : Int :=
    match a with
    | ⟨0,_⟩ => (((n0 - 1) * (n0 - 2) / 2 : Nat) : Int) * vT n0 + (n1 * n2 : Nat) * vT_diff
    | ⟨1,_⟩ => (((n1 - 1) * (n1 - 2) / 2 : Nat) : Int) * vT n1 + (n2 * n0 : Nat) * vT_diff
    | ⟨2,_⟩ => (((n2 - 1) * (n2 - 2) / 2 : Nat) : Int) * vT n2 + (n0 * n1 : Nat) * vT_diff
  let S1T : Int := ((n0 * (n0 - 1) * (n0 - 2) / 6 : Nat) : Int) * vT n0 +
                   ((n1 * (n1 - 1) * (n1 - 2) / 6 : Nat) : Int) * vT n1 +
                   ((n2 * (n2 - 1) * (n2 - 2) / 6 : Nat) : Int) * vT n2 +
                   ((n0 * n1 * n2 : Nat) : Int) * vT_diff
  let y1 (a b c : Fin 3) : Int :=
    if a == b && b == c then vT (szOf n0 n1 n2 a)
    else if a != b && a != c && b != c then vT_diff
    else 0
  let y1_same (a b c : Fin 3) : Int := if a == b && b == c then vT (szOf n0 n1 n2 a) else 0
  let y1_dist (a b c : Fin 3) : Int := if a != b && a != c && b != c then vT_diff else 0
  have hg1_eq : ∀ a b c : Fin 3,
      gTriple n0 n1 n2 a b c = 220 * y1 a b c - (22 * p1 a b - 4 * d1T a - 4 * d1T b + S1T) -
                 (22 * p1 a c - 4 * d1T c) - 22 * p1 b c := by
    intro a b c; dsimp only [gTriple, y1, p1, d1T, S1T]; omega
  have htri_orth : triOp9 mu (fun u v w => gTriple n0 n1 n2 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
      220 * triOp9 mu (fun u v w => y1 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) := by
    have hrew : triOp9 mu (fun u v w => gTriple n0 n1 n2 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
        triOp9 mu (fun u v w =>
          220 * (y1 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) -
          (22 * p1 (cellA u) (cellA v) - 4 * d1T (cellA u) - 4 * d1T (cellA v) + S1T) * g2 (cellB u) (cellB v) (cellB w) -
          (22 * p1 (cellA u) (cellA w) - 4 * d1T (cellA w)) * g2 (cellB u) (cellB v) (cellB w) -
          (22 * p1 (cellA v) (cellA w)) * g2 (cellB u) (cellB v) (cellB w)) := by
      apply triOp9_ext; intro u v w; rw [hg1_eq]; simp only [Int.sub_mul, Int.mul_assoc]
    rw [hrew, triOp9_sub, triOp9_sub, triOp9_sub, triOp9_mul_left]
    have z1 : triOp9 mu (fun u v w =>
        (22 * p1 (cellA u) (cellA v) - 4 * d1T (cellA u) - 4 * d1T (cellA v) + S1T) *
        g2 (cellB u) (cellB v) (cellB w)) = 0 :=
      triOp9_kill_third mu _ (fun u v w => g2 (cellB u) (cellB v) (cellB w)) hg2_zero
    have z2 : triOp9 mu (fun u v w =>
        (22 * p1 (cellA u) (cellA w) - 4 * d1T (cellA w)) * g2 (cellB u) (cellB v) (cellB w)) = 0 := by
      rw [← triOp9_swap23 mu (fun u v w => (22 * p1 (cellA u) (cellA w) - 4 * d1T (cellA w)) * g2 (cellB u) (cellB v) (cellB w))]
      have heq : triOp9 mu (fun u v w => (22 * p1 (cellA u) (cellA v) - 4 * d1T (cellA v)) * g2 (cellB u) (cellB w) (cellB v)) =
          triOp9 mu (fun u v w => (22 * p1 (cellA u) (cellA v) - 4 * d1T (cellA v)) * g2 (cellB u) (cellB v) (cellB w)) :=
        triOp9_ext _ _ _ (fun u v w => by dsimp only [g2]; rw [gTriple_symm23])
      rw [heq]; exact triOp9_kill_third mu _ (fun u v w => g2 (cellB u) (cellB v) (cellB w)) hg2_zero
    have z3 : triOp9 mu (fun u v w => (22 * p1 (cellA v) (cellA w)) * g2 (cellB u) (cellB v) (cellB w)) = 0 := by
      rw [← triOp9_swap12 mu (fun u v w => (22 * p1 (cellA v) (cellA w)) * g2 (cellB u) (cellB v) (cellB w))]
      rw [← triOp9_swap23 mu (fun u v w => (22 * p1 (cellA u) (cellA w)) * g2 (cellB v) (cellB u) (cellB w))]
      have heq : triOp9 mu (fun u v w => (22 * p1 (cellA u) (cellA v)) * g2 (cellB w) (cellB u) (cellB v)) =
          triOp9 mu (fun u v w => (22 * p1 (cellA u) (cellA v)) * g2 (cellB u) (cellB v) (cellB w)) :=
        triOp9_ext _ _ _ (fun u v w => by dsimp only [g2]; rw [gTriple_symm12, gTriple_symm23, gTriple_symm12])
      rw [heq]; exact triOp9_kill_third mu _ (fun u v w => g2 (cellB u) (cellB v) (cellB w)) hg2_zero
    omega
  have hy1_split : ∀ a b c : Fin 3, y1 a b c = y1_same a b c + y1_dist a b c := by
    intro a b c; dsimp only [y1, y1_same, y1_dist]
    match a, b, c with
    | ⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩
    | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨2,_⟩ => simp
  have htri_split :
      triOp9 mu (fun u v w => y1 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) =
      triOp9 mu (fun u v w => y1_same (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) +
      triOp9 mu (fun u v w => y1_dist (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) := by
    rw [← triOp9_add]; apply triOp9_ext; intro u v w; rw [hy1_split, Int.add_mul]
  have hcross_as_ops : crossVal M =
      3 * pairOp9 mu (fun u v => fPair n0 n1 n2 (cellA u) (cellA v) * fPair c0 c1 c2 (cellB u) (cellB v)) +
      triOp9 mu (fun u v w => gTriple n0 n1 n2 (cellA u) (cellA v) (cellA w) * g2 (cellB u) (cellB v) (cellB w)) := rfl
  rw [hcross_as_ops, crossPair_eq_pSum M hge hsum, htri_orth, htri_split]
  rw [triOp9_same_rows mu n0 n1 n2 g2,
      triOp9_dist_rows mu g2 (gTriple_symm12 c0 c1 c2) (gTriple_symm23 c0 c1 c2)]
  have hn0' : (n0 : Int) = mu ⟨(0 : Fin 3).val, by omega⟩ + mu ⟨(1 : Fin 3).val, by omega⟩ + mu ⟨(2 : Fin 3).val, by omega⟩ := by
    rw [fin9_idx_0, fin9_idx_1, fin9_idx_2]; dsimp only [mu, n0]; omega
  have hn1' : (n1 : Int) = mu ⟨(0 : Fin 3).val + 3, by omega⟩ + mu ⟨(1 : Fin 3).val + 3, by omega⟩ + mu ⟨(2 : Fin 3).val + 3, by omega⟩ := by
    rw [fin9_idx_3, fin9_idx_4, fin9_idx_5]; dsimp only [mu, n1]; omega
  have hn2' : (n2 : Int) = mu ⟨(0 : Fin 3).val + 6, by omega⟩ + mu ⟨(1 : Fin 3).val + 6, by omega⟩ + mu ⟨(2 : Fin 3).val + 6, by omega⟩ := by
    rw [fin9_idx_6, fin9_idx_7, fin9_idx_8]; dsimp only [mu, n2]; omega
  rw [triBlock3_gTriple c0 c1 c2 (fun a => mu ⟨a.val, by omega⟩) n0 hn0',
      triBlock3_gTriple c0 c1 c2 (fun a => mu ⟨a.val + 3, by omega⟩) n1 hn1',
      triBlock3_gTriple c0 c1 c2 (fun a => mu ⟨a.val + 6, by omega⟩) n2 hn2',
      triDist_eval c0 c1 c2 n0 n1 n2 (fun a => mu ⟨a.val, by omega⟩) (fun a => mu ⟨a.val + 3, by omega⟩)
        (fun a => mu ⟨a.val + 6, by omega⟩) hn0'.symm hn1'.symm hn2'.symm]
  simp only [fin9_idx_0, fin9_idx_1, fin9_idx_2, fin9_idx_3, fin9_idx_4, fin9_idx_5, fin9_idx_6, fin9_idx_7, fin9_idx_8]
  unfold crossFast
  dsimp only [mu, n0, n1, n2, c0, c1, c2]
  simp only [Int.mul_add, Int.mul_assoc]
  omega

theorem crossVal_le (M : Fin 9 → Nat) (hge : ∀ u : Fin 9, 1 ≤ M u)
    (hsum : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 = 14) :
    crossVal M ≤ -6953328 := by
  rw [crossVal_eq_crossFast M hge hsum]
  exact crossFast_le M hge hsum


-- ============================================================================
-- 4. Master Lower Bound (`15 ≤ score a`) & Optimality Theorem
-- ============================================================================

def charToFin3 (c : Char) : Fin 3 :=
  if c == 'X' then 0 else if c == 'Y' then 1 else 2

def fin3ToChar (x : Fin 3) : Char :=
  match x with | ⟨0, _⟩ => 'X' | ⟨1, _⟩ => 'Y' | ⟨2, _⟩ => 'Z'

theorem charToFin3_fin3ToChar (x : Fin 3) : charToFin3 (fin3ToChar x) = x := by
  match x with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

def cntNat (col : Fin 14 → Fin 3) (a : Fin 3) : Nat :=
  sumFinNat (fun r : Fin 14 => if col r == a then 1 else 0)

def pairCntNat (c1 c2 : Fin 14 → Fin 3) (u : Fin 9) : Nat :=
  sumFinNat (fun r : Fin 14 => if c1 r == cellA u && c2 r == cellB u then 1 else 0)

theorem foldl_nat_add_init {α : Type} (l : List α) (f : α → Nat) (z : Nat) :
    l.foldl (fun acc x => acc + f x) z = z + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (z + f x), ih (f x), Nat.add_assoc]

theorem foldl_nat_add_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    (x :: xs).foldl (fun acc y => acc + f y) 0 = f x + xs.foldl (fun acc y => acc + f y) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_nat_add_init xs f (f x)

theorem sumFinNat_to_int {n : Nat} (f : Fin n → Nat) :
    (sumFinNat f : Int) = sumFin (fun x => (f x : Int)) := by
  unfold sumFinNat sumFin
  have hgen : ∀ (l : List (Fin n)),
      ((l.foldl (fun acc x => acc + f x) 0 : Nat) : Int) =
      l.foldl (fun acc x => acc + (f x : Int)) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [foldl_nat_add_cons, foldl_int_add_cons, ← ih]; omega
  exact hgen _

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun x => f x + g x) = sumFinNat f + sumFinNat g := by
  have h := sumFin_add (fun x => (f x : Int)) (fun x => (g x : Int))
  have h1 := sumFinNat_to_int (fun x => f x + g x)
  have h2 := sumFinNat_to_int f
  have h3 := sumFinNat_to_int g
  have heq : sumFin (fun x => ((f x + g x : Nat) : Int)) = sumFin (fun x => (f x : Int) + (g x : Int)) :=
    sumFin_ext _ _ (fun x => by omega)
  omega

theorem sumFinNat_ext {n : Nat} (f g : Fin n → Nat) (h : ∀ x, f x = g x) :
    sumFinNat f = sumFinNat g := by
  have h1 := sumFinNat_to_int f; have h2 := sumFinNat_to_int g
  have h3 : sumFin (fun x => (f x : Int)) = sumFin (fun x => (g x : Int)) :=
    sumFin_ext _ _ (fun x => by rw [h x])
  omega

theorem sumFinNat_const {n : Nat} (c : Nat) :
    sumFinNat (n := n) (fun _ => c) = n * c := by
  have h1 := sumFinNat_to_int (n := n) (fun _ => c)
  have h2 := sumFin_const (n := n) (c : Int)
  rw [h2] at h1; omega

theorem sumFinNat_ge_of_mem {n : Nat} (f : Fin n → Nat) (r : Fin n) :
    f r ≤ sumFinNat f := by
  have hgen : ∀ (l : List (Fin n)), r ∈ l → f r ≤ l.foldl (fun acc x => acc + f x) 0 := by
    intro l; induction l with
    | nil => intro hm; simp at hm
    | cons x xs ih =>
      intro hm; rw [foldl_nat_add_cons]
      rcases List.mem_cons.mp hm with rfl | hxs
      · omega
      · have := ih hxs; omega
  exact hgen _ (List.mem_finRange r)

theorem sumFinNat_ge_of_three {n : Nat} (P : Fin n → Bool) (r0 r1 r2 : Fin n)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (p0 : P r0 = true) (p1 : P r1 = true) (p2 : P r2 = true) :
    3 ≤ sumFinNat (fun r => if P r then 1 else 0) := by
  have hle : ∀ r : Fin n,
      (if r == r0 then (1 : Int) else 0) + (if r == r1 then 1 else 0) + (if r == r2 then 1 else 0) ≤
      (if P r then 1 else 0) := by
    intro r
    by_cases e0 : r = r0
    · subst e0; simp [p0, beq_false_of_ne h01, beq_false_of_ne h02]
    · by_cases e1 : r = r1
      · subst e1; simp [p1, beq_false_of_ne (Ne.symm h01), beq_false_of_ne h12]
      · by_cases e2 : r = r2
        · subst e2; simp [p2, beq_false_of_ne (Ne.symm h02), beq_false_of_ne (Ne.symm h12)]
        · simp [beq_false_of_ne e0, beq_false_of_ne e1, beq_false_of_ne e2]; cases P r <;> decide
  have hsum := sumFin_le _ _ hle
  simp only [sumFin_add, sumFin_indicator] at hsum
  have hnat := sumFinNat_to_int (fun r => if P r then 1 else 0)
  have heq : sumFin (fun r => ((if P r then 1 else 0 : Nat) : Int)) =
      sumFin (fun r => if P r then (1 : Int) else 0) :=
    sumFin_ext _ _ (fun r => by cases P r <;> rfl)
  omega

/-- No `14 × 20` strength-2 covering array over `{0, 1, 2}` exists (`k ≤ 17 < 20`). -/
theorem no_ca_14_20 (M : Fin 20 → Fin 14 → Fin 3)
    (hcov : ∀ c1 c2 : Fin 20, c1 ≠ c2 → ∀ a b : Fin 3, ∃ r : Fin 14, M c1 r = a ∧ M c2 r = b) :
    False := by
  let n0 (c : Fin 20) := cntNat (M c) 0
  let n1 (c : Fin 20) := cntNat (M c) 1
  let n2 (c : Fin 20) := cntNat (M c) 2
  have hcnt_ge3 : ∀ (c : Fin 20) (a : Fin 3), 3 ≤ cntNat (M c) a := by
    intro c a
    let c' : Fin 20 := if c.val == 0 then 1 else 0
    have hne : c ≠ c' := by
      intro he; dsimp only [c'] at he
      by_cases h0 : c.val = 0
      · simp [h0] at he; have := congrArg Fin.val he; omega
      · have hb : (c.val == 0) = false := beq_false_of_ne h0
        simp [hb] at he; have := congrArg Fin.val he; omega
    rcases hcov c c' hne a 0 with ⟨r0, ha0, hb0⟩
    rcases hcov c c' hne a 1 with ⟨r1, ha1, hb1⟩
    rcases hcov c c' hne a 2 with ⟨r2, ha2, hb2⟩
    have h01 : r0 ≠ r1 := fun e => by rw [e, hb1] at hb0; cases hb0
    have h02 : r0 ≠ r2 := fun e => by rw [e, hb2] at hb0; cases hb0
    have h12 : r1 ≠ r2 := fun e => by rw [e, hb2] at hb1; cases hb1
    exact sumFinNat_ge_of_three (fun r => M c r == a) r0 r1 r2 h01 h02 h12
      (beq_iff_eq.mpr ha0) (beq_iff_eq.mpr ha1) (beq_iff_eq.mpr ha2)
  have hcnt_sum : ∀ c : Fin 20, n0 c + n1 c + n2 c = 14 := by
    intro c; dsimp only [n0, n1, n2, cntNat]
    rw [← sumFinNat_add, ← sumFinNat_add]
    have hpt : ∀ r : Fin 14,
        (if M c r == 0 then 1 else 0) + (if M c r == 1 then 1 else 0) + (if M c r == 2 then 1 else 0) = 1 := by
      intro r; match M c r with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    rw [sumFinNat_ext _ _ hpt, sumFinNat_const]

  let F (c : Fin 20) (r s : Fin 14) : Int := fPair (n0 c) (n1 c) (n2 c) (M c r) (M c s)
  let G (c : Fin 20) (r s t : Fin 14) : Int := gTriple (n0 c) (n1 c) (n2 c) (M c r) (M c s) (M c t)

  let SOS_P : Int := sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 =>
    if r != s then sumFin (fun c => F c r s) * sumFin (fun c => F c r s) else 0))
  let SOS_T : Int := sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => sumFin (fun t : Fin 14 =>
    if r != s && r != t && s != t then
      sumFin (fun c => G c r s t) * sumFin (fun c => G c r s t)
    else 0)))
  have hSOS_nonneg : 0 ≤ 3 * SOS_P + SOS_T := by
    have hp : 0 ≤ SOS_P := sumFin_nonneg _ (fun r => sumFin_nonneg _ (fun s => by
      cases r != s
      · simp
      · simp only [↓reduceIte]; exact int_sq_nonneg _))
    have ht : 0 ≤ SOS_T := sumFin_nonneg _ (fun r => sumFin_nonneg _ (fun s => sumFin_nonneg _ (fun t => by
      cases (r != s && r != t && s != t)
      · simp
      · simp only [↓reduceIte]; exact int_sq_nonneg _)))
    omega

  let Inner (c1 c2 : Fin 20) : Int :=
    3 * sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 =>
      if r != s then F c1 r s * F c2 r s else 0)) +
    sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => sumFin (fun t : Fin 14 =>
      if r != s && r != t && s != t then G c1 r s t * G c2 r s t else 0)))

  have hSOS_eq : 3 * SOS_P + SOS_T = sumFin (fun c1 => sumFin (fun c2 => Inner c1 c2)) := by
    have hp_exp : SOS_P = sumFin (fun c1 => sumFin (fun c2 =>
        sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 =>
          if r != s then F c1 r s * F c2 r s else 0)))) := by
      dsimp only [SOS_P]
      have h1 : ∀ r s : Fin 14,
          (if r != s then sumFin (fun c => F c r s) * sumFin (fun c => F c r s) else 0) =
          sumFin (fun c1 => sumFin (fun c2 => if r != s then F c1 r s * F c2 r s else 0)) := by
        intro r s; cases r != s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp [sumFin_const]
        · simp only [↓reduceIte]; exact sumFin_sq (fun c => F c r s)
      rw [sumFin_ext _ _ (fun r => sumFin_ext _ _ (fun s => h1 r s))]
      rw [sumFin_ext _ _ (fun r => sumFin_swap _), sumFin_swap]
      apply sumFin_ext; intro c1
      rw [sumFin_ext _ _ (fun r => sumFin_swap _), sumFin_swap]
    have ht_exp : SOS_T = sumFin (fun c1 => sumFin (fun c2 =>
        sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => sumFin (fun t : Fin 14 =>
          if r != s && r != t && s != t then G c1 r s t * G c2 r s t else 0))))) := by
      dsimp only [SOS_T]
      have h1 : ∀ r s t : Fin 14,
          (if r != s && r != t && s != t then sumFin (fun c => G c r s t) * sumFin (fun c => G c r s t) else 0) =
          sumFin (fun c1 => sumFin (fun c2 => if r != s && r != t && s != t then G c1 r s t * G c2 r s t else 0)) := by
        intro r s t; cases (r != s && r != t && s != t)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp [sumFin_const]
        · simp only [↓reduceIte]; exact sumFin_sq (fun c => G c r s t)
      rw [sumFin_ext _ _ (fun r => sumFin_ext _ _ (fun s => sumFin_ext _ _ (fun t => h1 r s t)))]
      rw [sumFin_ext _ _ (fun r => sumFin_ext _ _ (fun s => sumFin_swap _))]
      rw [sumFin_ext _ _ (fun r => sumFin_swap _), sumFin_swap]
      apply sumFin_ext; intro c1
      rw [sumFin_ext _ _ (fun r => sumFin_ext _ _ (fun s => sumFin_swap _))]
      rw [sumFin_ext _ _ (fun r => sumFin_swap _), sumFin_swap]
    rw [hp_exp, ht_exp, ← sumFin_mul_left 3]
    rw [sumFin_ext _ _ (fun c1 => (sumFin_mul_left 3 _).symm)]
    rw [← sumFin_add]; apply sumFin_ext; intro c1
    rw [← sumFin_add]

  have hInner_self : ∀ c : Fin 20, Inner c c = selfVal (n0 c) (n1 c) (n2 c) := by
    intro c; dsimp only [Inner, selfVal, F, G]
    rw [sumFin_split_diag, sumFin_split_distinct3]
    have hcnt_eq : ∀ a : Fin 3, sumFin (fun r : Fin 14 => if M c r == a then (1 : Int) else 0) =
        (szOf (n0 c) (n1 c) (n2 c) a : Int) := by
      intro a
      have h1 := sumFinNat_to_int (fun r : Fin 14 => if M c r == a then 1 else 0)
      have h2 : sumFin (fun r : Fin 14 => ((if M c r == a then 1 else 0 : Nat) : Int)) =
          sumFin (fun r : Fin 14 => if M c r == a then (1 : Int) else 0) :=
        sumFin_ext _ _ (fun r => by cases M c r == a <;> rfl)
      rw [← h2, ← h1]
      match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    have hgrp1 : ∀ val : Fin 3 → Int,
        sumFin (fun r : Fin 14 => val (M c r)) =
        sumFin (fun a : Fin 3 => (szOf (n0 c) (n1 c) (n2 c) a : Int) * val a) := fun val => by
      rw [sumFin_group (M c) val]; apply sumFin_ext; intro a; rw [hcnt_eq a]
    have hgrp2 : ∀ val : Fin 3 → Fin 3 → Int,
        sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => val (M c r) (M c s))) =
        sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 =>
          (szOf (n0 c) (n1 c) (n2 c) a : Int) * (szOf (n0 c) (n1 c) (n2 c) b : Int) * val a b)) := by
      intro val
      rw [sumFin_ext _ _ (fun r => hgrp1 (fun b => val (M c r) b))]
      rw [hgrp1 (fun a => sumFin (fun b => (szOf (n0 c) (n1 c) (n2 c) b : Int) * val a b))]
      apply sumFin_ext; intro a; rw [← sumFin_mul_left]
      apply sumFin_ext; intro b; simp only [Int.mul_assoc]
    have hgrp3 : ∀ val : Fin 3 → Fin 3 → Fin 3 → Int,
        sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => sumFin (fun t : Fin 14 => val (M c r) (M c s) (M c t)))) =
        sumFin (fun a : Fin 3 => sumFin (fun b : Fin 3 => sumFin (fun d : Fin 3 =>
          (szOf (n0 c) (n1 c) (n2 c) a : Int) * (szOf (n0 c) (n1 c) (n2 c) b : Int) * (szOf (n0 c) (n1 c) (n2 c) d : Int) * val a b d))) := by
      intro val
      rw [sumFin_ext _ _ (fun r => hgrp2 (fun b d => val (M c r) b d))]
      rw [hgrp1 (fun a => sumFin (fun b => sumFin (fun d =>
        (szOf (n0 c) (n1 c) (n2 c) b : Int) * (szOf (n0 c) (n1 c) (n2 c) d : Int) * val a b d)))]
      apply sumFin_ext; intro a; rw [← sumFin_mul_left]
      apply sumFin_ext; intro b; rw [← sumFin_mul_left]
      apply sumFin_ext; intro d; simp only [Int.mul_assoc]
    rw [hgrp2 (fun a b => fPair (n0 c) (n1 c) (n2 c) a b * fPair (n0 c) (n1 c) (n2 c) a b),
        hgrp1 (fun a => fPair (n0 c) (n1 c) (n2 c) a a * fPair (n0 c) (n1 c) (n2 c) a a),
        hgrp3 (fun a b d => gTriple (n0 c) (n1 c) (n2 c) a b d * gTriple (n0 c) (n1 c) (n2 c) a b d),
        hgrp2 (fun a d => gTriple (n0 c) (n1 c) (n2 c) a a d * gTriple (n0 c) (n1 c) (n2 c) a a d),
        hgrp2 (fun a b => gTriple (n0 c) (n1 c) (n2 c) a b a * gTriple (n0 c) (n1 c) (n2 c) a b a),
        hgrp2 (fun a b => gTriple (n0 c) (n1 c) (n2 c) a b b * gTriple (n0 c) (n1 c) (n2 c) a b b),
        hgrp1 (fun a => gTriple (n0 c) (n1 c) (n2 c) a a a * gTriple (n0 c) (n1 c) (n2 c) a a a)]

  have hInner_cross : ∀ c1 c2 : Fin 20, c1 ≠ c2 → Inner c1 c2 ≤ -6953328 := by
    intro c1 c2 hne
    let T := pairCntNat (M c1) (M c2)
    let tag (r : Fin 14) : Fin 9 := ⟨(M c1 r).val * 3 + (M c2 r).val, by have := (M c1 r).isLt; have := (M c2 r).isLt; omega⟩
    have htagA : ∀ r, cellA (tag r) = M c1 r := fun r => by
      apply Fin.ext; dsimp only [cellA, tag]; have := (M c2 r).isLt; omega
    have htagB : ∀ r, cellB (tag r) = M c2 r := fun r => by
      apply Fin.ext; dsimp only [cellB, tag]; have := (M c2 r).isLt; omega
    have htag_eq : ∀ r u, (tag r == u) = (M c1 r == cellA u && M c2 r == cellB u) := by
      intro r u
      by_cases h1 : M c1 r = cellA u <;> by_cases h2 : M c2 r = cellB u
      · have he : tag r = u := by
          apply Fin.ext; dsimp only [tag]
          have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
          dsimp only [cellA, cellB] at e1 e2; omega
        simp [h1, h2, he]
      · have hne' : tag r ≠ u := fun he => h2 (by rw [← htagB r, he])
        simp [beq_false_of_ne hne', beq_false_of_ne h2]
      · have hne' : tag r ≠ u := fun he => h1 (by rw [← htagA r, he])
        simp [beq_false_of_ne hne', beq_false_of_ne h1]
      · have hne' : tag r ≠ u := fun he => h1 (by rw [← htagA r, he])
        simp [beq_false_of_ne hne', beq_false_of_ne h1]
    have hT_ge1 : ∀ u : Fin 9, 1 ≤ T u := by
      intro u
      rcases hcov c1 c2 hne (cellA u) (cellB u) with ⟨r, hr1, hr2⟩
      have h1 : (if M c1 r == cellA u && M c2 r == cellB u then 1 else 0) = 1 := by
        simp [hr1, hr2]
      have hle := sumFinNat_ge_of_mem (fun r' : Fin 14 => if M c1 r' == cellA u && M c2 r' == cellB u then 1 else 0) r
      dsimp only [T, pairCntNat]; omega
    have hrow : ∀ a : Fin 3, T ⟨a.val * 3, by omega⟩ + T ⟨a.val * 3 + 1, by omega⟩ + T ⟨a.val * 3 + 2, by omega⟩ =
        cntNat (M c1) a := by
      intro a; dsimp only [T, pairCntNat, cntNat]
      rw [← sumFinNat_add, ← sumFinNat_add]
      apply sumFinNat_ext; intro r
      match a, M c1 r, M c2 r with
      | ⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨2,_⟩ => simp [cellA, cellB]
    have hcol : ∀ b : Fin 3, T ⟨b.val, by omega⟩ + T ⟨b.val + 3, by omega⟩ + T ⟨b.val + 6, by omega⟩ =
        cntNat (M c2) b := by
      intro b; dsimp only [T, pairCntNat, cntNat]
      rw [← sumFinNat_add, ← sumFinNat_add]
      apply sumFinNat_ext; intro r
      match b, M c1 r, M c2 r with
      | ⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨0,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨0,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨1,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨0,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨0,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨1,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨1,_⟩, ⟨2,_⟩
      | ⟨2,_⟩, ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩, ⟨2,_⟩ => simp [cellA, cellB]
    have hr0 : T 0 + T 1 + T 2 = n0 c1 := hrow 0
    have hr1 : T 3 + T 4 + T 5 = n1 c1 := hrow 1
    have hr2 : T 6 + T 7 + T 8 = n2 c1 := hrow 2
    have hc0 : T 0 + T 3 + T 6 = n0 c2 := hcol 0
    have hc1 : T 1 + T 4 + T 7 = n1 c2 := hcol 1
    have hc2 : T 2 + T 5 + T 8 = n2 c2 := hcol 2
    have hT_sum : T 0 + T 1 + T 2 + T 3 + T 4 + T 5 + T 6 + T 7 + T 8 = 14 := by
      have hs := hcnt_sum c1; omega
    have hInner_eq : Inner c1 c2 = crossVal T := by
      dsimp only [Inner, crossVal, F, G]
      rw [hr0, hr1, hr2, hc0, hc1, hc2, sumFin_split_diag, sumFin_split_distinct3]
      have hT_int : ∀ u : Fin 9, sumFin (fun r : Fin 14 => if tag r == u then (1 : Int) else 0) = (T u : Int) := by
        intro u
        have h1 := sumFinNat_to_int (fun r : Fin 14 => if M c1 r == cellA u && M c2 r == cellB u then 1 else 0)
        have h2 : sumFin (fun r : Fin 14 => ((if M c1 r == cellA u && M c2 r == cellB u then 1 else 0 : Nat) : Int)) =
            sumFin (fun r : Fin 14 => if tag r == u then (1 : Int) else 0) :=
          sumFin_ext _ _ (fun r => by rw [htag_eq r u]; cases (M c1 r == cellA u && M c2 r == cellB u) <;> rfl)
        rw [← h2, ← h1]; rfl
      have hgrp1 : ∀ val : Fin 9 → Int,
          sumFin (fun r : Fin 14 => val (tag r)) = sumFin (fun u : Fin 9 => (T u : Int) * val u) := fun val => by
        rw [sumFin_group tag val]; apply sumFin_ext; intro u; rw [hT_int u]
      have hgrp2 : ∀ val : Fin 9 → Fin 9 → Int,
          sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => val (tag r) (tag s))) =
          sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => (T u : Int) * (T v : Int) * val u v)) := by
        intro val
        rw [sumFin_ext _ _ (fun r => hgrp1 (fun v => val (tag r) v))]
        rw [hgrp1 (fun u => sumFin (fun v => (T v : Int) * val u v))]
        apply sumFin_ext; intro u; rw [← sumFin_mul_left]
        apply sumFin_ext; intro v; simp only [Int.mul_assoc]
      have hgrp3 : ∀ val : Fin 9 → Fin 9 → Fin 9 → Int,
          sumFin (fun r : Fin 14 => sumFin (fun s : Fin 14 => sumFin (fun t : Fin 14 => val (tag r) (tag s) (tag t)))) =
          sumFin (fun u : Fin 9 => sumFin (fun v : Fin 9 => sumFin (fun w : Fin 9 =>
            (T u : Int) * (T v : Int) * (T w : Int) * val u v w))) := by
        intro val
        rw [sumFin_ext _ _ (fun r => hgrp2 (fun v w => val (tag r) v w))]
        rw [hgrp1 (fun u => sumFin (fun v => sumFin (fun w => (T v : Int) * (T w : Int) * val u v w)))]
        apply sumFin_ext; intro u; rw [← sumFin_mul_left]
        apply sumFin_ext; intro v; rw [← sumFin_mul_left]
        apply sumFin_ext; intro w; simp only [Int.mul_assoc]
      have hrewF : ∀ r s,
          fPair (n0 c1) (n1 c1) (n2 c1) (M c1 r) (M c1 s) * fPair (n0 c2) (n1 c2) (n2 c2) (M c2 r) (M c2 s) =
          fPair (n0 c1) (n1 c1) (n2 c1) (cellA (tag r)) (cellA (tag s)) *
          fPair (n0 c2) (n1 c2) (n2 c2) (cellB (tag r)) (cellB (tag s)) := fun r s => by
        rw [htagA r, htagA s, htagB r, htagB s]
      have hrewG : ∀ r s t,
          gTriple (n0 c1) (n1 c1) (n2 c1) (M c1 r) (M c1 s) (M c1 t) *
          gTriple (n0 c2) (n1 c2) (n2 c2) (M c2 r) (M c2 s) (M c2 t) =
          gTriple (n0 c1) (n1 c1) (n2 c1) (cellA (tag r)) (cellA (tag s)) (cellA (tag t)) *
          gTriple (n0 c2) (n1 c2) (n2 c2) (cellB (tag r)) (cellB (tag s)) (cellB (tag t)) := fun r s t => by
        rw [htagA r, htagA s, htagA t, htagB r, htagB s, htagB t]
      simp only [hrewF, hrewG]
      rw [hgrp2 (fun u v => fPair (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA v) * fPair (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB v)),
          hgrp1 (fun u => fPair (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA u) * fPair (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB u)),
          hgrp3 (fun u v w => gTriple (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA v) (cellA w) * gTriple (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB v) (cellB w)),
          hgrp2 (fun u w => gTriple (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA u) (cellA w) * gTriple (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB u) (cellB w)),
          hgrp2 (fun u v => gTriple (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA v) (cellA u) * gTriple (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB v) (cellB u)),
          hgrp2 (fun u v => gTriple (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA v) (cellA v) * gTriple (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB v) (cellB v)),
          hgrp1 (fun u => gTriple (n0 c1) (n1 c1) (n2 c1) (cellA u) (cellA u) (cellA u) * gTriple (n0 c2) (n1 c2) (n2 c2) (cellB u) (cellB u) (cellB u))]
    rw [hInner_eq]
    exact crossVal_le T hT_ge1 hT_sum

  have hbound : sumFin (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => Inner c1 c2)) ≤ -279389760 := by
    have hsplit : sumFin (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => Inner c1 c2)) =
        sumFin (fun c : Fin 20 => Inner c c) +
        sumFin (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => if c1 != c2 then Inner c1 c2 else 0)) := by
      have := sumFin_split_diag Inner; omega
    rw [hsplit]
    have hdiag_le : sumFin (fun c : Fin 20 => Inner c c) ≤ 20 * 118143744 := by
      have hle := sumFin_le (fun c : Fin 20 => Inner c c) (fun _ => (118143744 : Int)) (fun c => by
        rw [hInner_self c]
        exact selfVal_le (n0 c) (n1 c) (n2 c) (hcnt_ge3 c 0) (hcnt_ge3 c 1) (hcnt_ge3 c 2) (hcnt_sum c))
      rw [sumFin_const] at hle; exact hle
    have hoff_le : sumFin (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => if c1 != c2 then Inner c1 c2 else 0)) ≤
        380 * (-6953328) := by
      have hle := sumFin_le
        (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => if c1 != c2 then Inner c1 c2 else 0))
        (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => if c1 != c2 then (-6953328 : Int) else 0))
        (fun c1 => sumFin_le _ _ (fun c2 => by
          by_cases e : c1 = c2
          · subst e; simp
          · simp only [bne_iff_ne.mpr e, ↓reduceIte]; exact hInner_cross c1 c2 e))
      have hconst : sumFin (fun c1 : Fin 20 => sumFin (fun c2 : Fin 20 => if c1 != c2 then (-6953328 : Int) else 0)) =
          380 * (-6953328) := by
        rw [sumFin_split_diag (fun (_ _ : Fin 20) => (-6953328 : Int))]
        simp only [sumFin_const]; decide
      omega
    omega
  omega

/-- Every accepted `pcover / pc2-n20` artifact uses at least `15` measurement settings. -/
theorem pcover20_lower (a : Artifact) (h : Accepted a) : 15 ≤ score a := by
  apply Classical.byContradiction; intro hlt
  have hlen : a.length ≤ 14 := by unfold score at hlt; omega
  have hne : a ≠ [] := by
    intro hemp
    rcases h.2 0 1 (by decide) 'X' (by decide) 'X' (by decide) with ⟨s, hs, _⟩
    rw [hemp] at hs; simp at hs
  let rowStr (r : Fin 14) : String := a.getD r.val (a.getD 0 "")
  let M : Fin 20 → Fin 14 → Fin 3 := fun c r => charToFin3 (charAtStr (rowStr r) c.val)
  apply no_ca_14_20 M
  intro c1 c2 hne_c p q
  have hex_s : ∃ s ∈ a, charAtStr s c1.val = fin3ToChar p ∧ charAtStr s c2.val = fin3ToChar q := by
    have hp : fin3ToChar p ∈ (['X', 'Y', 'Z'] : List Char) := by
      match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [fin3ToChar]
    have hq : fin3ToChar q ∈ (['X', 'Y', 'Z'] : List Char) := by
      match q with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [fin3ToChar]
    have hval_ne : c1.val ≠ c2.val := fun e => hne_c (Fin.ext e)
    by_cases hlt_c : c1.val < c2.val
    · rcases h.2 c1 c2 hlt_c (fin3ToChar p) hp (fin3ToChar q) hq with ⟨s, hs, hcov⟩
      unfold rowCoversPair at hcov
      simp only [Bool.and_eq_true, beq_iff_eq] at hcov
      exact ⟨s, hs, hcov.1, hcov.2⟩
    · have hgt_c : c2.val < c1.val := by omega
      rcases h.2 c2 c1 hgt_c (fin3ToChar q) hq (fin3ToChar p) hp with ⟨s, hs, hcov⟩
      unfold rowCoversPair at hcov
      simp only [Bool.and_eq_true, beq_iff_eq] at hcov
      exact ⟨s, hs, hcov.2, hcov.1⟩
  rcases hex_s with ⟨s, hs, h1, h2⟩
  have hmem_idx : ∀ (l : List String) (x : String), x ∈ l → ∃ i < l.length, l.getD i (a.getD 0 "") = x := by
    intro l x; induction l with
    | nil => intro hm; simp at hm
    | cons y ys ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hys
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · rcases ih hys with ⟨i, hi, heq⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
  rcases hmem_idx a s hs with ⟨idx, hidx_lt, hidx_eq⟩
  refine ⟨⟨idx, by omega⟩, ?_, ?_⟩
  · dsimp only [M, rowStr]; rw [hidx_eq, h1, charToFin3_fin3ToChar]
  · dsimp only [M, rowStr]; rw [hidx_eq, h2, charToFin3_fin3ToChar]

/-- Main Optimality Theorem for QArena `pcover / pc2-n20` (`M = 15`). -/
theorem pcover20_optimal :
    (Accepted witness15 ∧ score witness15 = 15) ∧
    (∀ a : Artifact, Accepted a → 15 ≤ score a) :=
  ⟨witness15_accepted, pcover20_lower⟩

#print axioms pcover20_optimal

end ClearSpring.PCover20
