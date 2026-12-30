/-
  ClearSpring Research Lab — AXIOM-OMEGA Formal Proof Certificate
  QArena Benchmark: tcount / mult-2 (GF(2^2) multiplication T-count)

  Main Theorem (`mult2_tcount_optimal`):
    1. Upper bound: There exists a valid 17-column CNOT+T parity list implementing
       the exact symmetric signature tensor of GF(2^2) multiplication mod (x^2 + x + 1).
    2. Lower bound: Every valid CNOT+T parity list (allowing repeated columns, forbidding
       the all-zero column, matching all 6^3 = 216 signature tensor entries mod 2) has
       length at least 17.

  Proof method (pure algebraic, Init-only Lean 4.36.0, zero Mathlib, zero native_decide):
    - Cancel duplicate columns mod 2 to obtain an even-weight Boolean function f : Fin 64 -> Bool
      with popcount(f) <= cols.length + 1 matching all degree 1, 2, 3 moments of targetTensor.
    - Subtract the explicit cubic f3 in RM(3,6) having the exact same signature tensor.
    - By exact Mobius inversion on F_2^6 (`anf(q, u) = XOR_{u <= w} M(q, 63 ^ w)`),
      all ANF coefficients of q = f XOR f3 of degree >= 3 vanish identically, so q in RM(2,6).
    - Restricting f = f3 XOR q to the four slices (c0, c1) in {0,1}^2 yields four 4-variable
      quadratic Boolean functions with quadratic parts Q XOR f3_slice_q(c).
    - Exhaustive kernel check over the 64 quadratic forms Q on F_2^4 proves
      sum_{c=0..3} minWtQuad4(Q XOR f3_slice_q(c)) >= 18, hence cols.length >= 17.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace ClearSpring.TCountMult2

-- ============================================================================
-- 1. Exact QArena tcount / mult-2 model
-- ============================================================================

def bit6 (v : Fin 64) (p : Fin 6) : Bool :=
  ((v.val >>> p.val) &&& 1) == 1

def sort3 (a b c : Fin 6) : Nat × Nat × Nat :=
  let x := a.val; let y := b.val; let z := c.val
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  let (y, z) := if y ≤ z then (y, z) else (z, y)
  let (x, y) := if x ≤ y then (x, y) else (y, x)
  (x, y, z)

/-- Exact symmetric signature tensor of GF(2^2) multiplication mod (x^2 + x + 1).
    Qubit order: a0=0, a1=1, b0=2, b1=3, c0=4, c1=5. -/
def targetTensor (a b c : Fin 6) : Bool :=
  match sort3 a b c with
  | (i, j, k) =>
    if i < 2 && 2 ≤ j && j < 4 && 4 ≤ k then
      let deg := i + (j - 2)
      let ck := k - 4
      if deg == 0 then ck == 0
      else if deg == 1 then ck == 1
      else true
    else false

/-- Signature tensor of a submission list of 6-bit columns over GF(2). -/
def sigTensorList (cols : List (Fin 64)) (a b c : Fin 6) : Bool :=
  cols.foldl (fun acc v => xor acc (bit6 v a && bit6 v b && bit6 v c)) false

/-- Valid QArena tcount/mult-2 submission: every column is nonzero and all 216 tensor entries match. -/
def ValidSubmission (cols : List (Fin 64)) : Prop :=
  (∀ v ∈ cols, v.val ≠ 0) ∧
  (∀ a b c : Fin 6, sigTensorList cols a b c = targetTensor a b c)

-- ============================================================================
-- 2. Bitwise Fin helpers & finite XOR / Nat sums
-- ============================================================================

theorem xor_lt_64 (a b : Fin 64) : a.val ^^^ b.val < 64 :=
  Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt

theorem xor_lt_32 (a b : Fin 32) : a.val ^^^ b.val < 32 :=
  Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt

def xorFin64 (a b : Fin 64) : Fin 64 := ⟨a.val ^^^ b.val, xor_lt_64 a b⟩
def xorFin32 (a b : Fin 32) : Fin 32 := ⟨a.val ^^^ b.val, xor_lt_32 a b⟩

theorem triple_lt_64 (a b c : Fin 6) :
    (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) < 64 := by
  revert a b c; decide

def tripleMask (a b c : Fin 6) : Fin 64 :=
  ⟨(1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val), triple_lt_64 a b c⟩

theorem tripleMask_ne_zero (a b c : Fin 6) : (tripleMask a b c).val ≠ 0 := by
  revert a b c; decide

def comp64 (w : Fin 64) : Fin 64 :=
  xorFin64 ⟨63, by decide⟩ w

def xorRange : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n (fun i => f i.castSucc)) (f (Fin.last n))

def sumRange : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n (fun i => f i.castSucc) + f (Fin.last n)

def pop64 (f : Fin 64 → Bool) : Nat :=
  sumRange 64 (fun v => if f v then 1 else 0)

theorem xorRange_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumRange_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumRange_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumRange_add_fn {n : Nat} (a b : Fin n → Nat) :
    sumRange n (fun i => a i + b i) = sumRange n a + sumRange n b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i => a i.castSucc) (fun i => b i.castSucc)]
    omega

theorem sumRange_split (m n : Nat) (f : Fin (m + n) → Nat) :
    sumRange (m + n) f =
      sumRange m (fun i => f ⟨i.val, by omega⟩) +
      sumRange n (fun j => f ⟨m + j.val, by omega⟩) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, sumRange]
    exact sumRange_congr (fun i => rfl)
  | succ k ih =>
    have h1 : sumRange (m + (k + 1)) f =
        sumRange (m + k) (fun i => f i.castSucc) + f (Fin.last (m + k)) := rfl
    rw [h1, ih (fun i => f i.castSucc)]
    simp only [sumRange]
    have hlast : (Fin.last (m + k) : Fin (m + (k + 1))) = ⟨m + (Fin.last k).val, by omega⟩ :=
      Fin.ext rfl
    rw [hlast]
    have hleft : sumRange m (fun i => f (⟨i.val, by omega⟩ : Fin (m + k)).castSucc) =
        sumRange m (fun i => f ⟨i.val, by omega⟩) :=
      sumRange_congr (fun i => rfl)
    have hright : sumRange k (fun j => f (⟨m + j.val, by omega⟩ : Fin (m + k)).castSucc) =
        sumRange k (fun j => f ⟨m + j.castSucc.val, by omega⟩) :=
      sumRange_congr (fun j => rfl)
    rw [hleft, hright]
    omega

theorem xorRange_false (n : Nat) : xorRange n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

theorem xorRange_xor {n : Nat} (f g : Fin n → Bool) :
    xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases xorRange k (fun i => f i.castSucc) <;> cases xorRange k (fun i => g i.castSucc) <;>
    cases f (Fin.last k) <;> cases g (Fin.last k) <;> rfl

theorem xorRange_and_const {n : Nat} (c : Bool) (f : Fin n → Bool) :
    xorRange n (fun i => c && f i) = (c && xorRange n f) := by
  cases c
  · simp [xorRange_false]
  · simp

theorem xorRange_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorRange m (fun i => xorRange n (fun j => f i j)) =
    xorRange n (fun j => xorRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [xorRange, xorRange_false]
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← xorRange_xor]

theorem xorRange_point {n : Nat} (p : Fin n) (b : Bool) :
    xorRange n (fun i => if i = p then b else false) = b := by
  induction n with
  | zero => exact p.elim0
  | succ k ih =>
    simp only [xorRange]
    by_cases hlast : p = Fin.last k
    · subst hlast
      have h0 : xorRange k (fun i : Fin k => if i.castSucc = Fin.last k then b else false) = false := by
        rw [xorRange_congr (g := fun _ => false)]
        · exact xorRange_false k
        · intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h; have hv := congrArg Fin.val h; simp at hv; omega
          simp [hne]
      rw [h0]; simp
    · have hlt : p.val < k := by
        have hle := Nat.le_of_lt_succ p.isLt
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso; exact hlast (Fin.ext h)
      let p' : Fin k := ⟨p.val, hlt⟩
      have hlast_ne : Fin.last k ≠ p := fun h => hlast h.symm
      have h1 : xorRange k (fun i : Fin k => if i.castSucc = p then b else false) =
                xorRange k (fun i : Fin k => if i = p' then b else false) := by
        apply xorRange_congr
        intro i
        have hiff : i.castSucc = p ↔ i = p' := by
          constructor
          · intro h; apply Fin.ext; simpa [p'] using congrArg Fin.val h
          · intro h; apply Fin.ext; simpa [p'] using congrArg Fin.val h
        simp only [hiff]
      rw [h1, ih p']
      simp [hlast_ne]

theorem sumRange_point_le {n : Nat} (p : Fin n) (f : Fin n → Bool) :
    sumRange n (fun i => if (if i = p then !(f i) else f i) then 1 else 0) ≤
    sumRange n (fun i => if f i then 1 else 0) + 1 := by
  induction n with
  | zero => exact p.elim0
  | succ k ih =>
    simp only [sumRange]
    by_cases hlast : p = Fin.last k
    · subst hlast
      have h0 : sumRange k (fun i : Fin k =>
                  if (if i.castSucc = Fin.last k then !(f i.castSucc) else f i.castSucc) then 1 else 0) =
                sumRange k (fun i : Fin k => if f i.castSucc then 1 else 0) := by
        apply sumRange_congr
        intro i
        have hne : i.castSucc ≠ Fin.last k := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp [hne]
      rw [h0]
      simp only [↓reduceIte]
      cases f (Fin.last k) <;> simp <;> omega
    · have hlt : p.val < k := by
        have hle := Nat.le_of_lt_succ p.isLt
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso; exact hlast (Fin.ext h)
      let p' : Fin k := ⟨p.val, hlt⟩
      have hlast_ne : Fin.last k ≠ p := fun h => hlast h.symm
      have h1 : sumRange k (fun i : Fin k =>
                  if (if i.castSucc = p then !(f i.castSucc) else f i.castSucc) then 1 else 0) =
                sumRange k (fun i : Fin k =>
                  if (if i = p' then !(f i.castSucc) else f i.castSucc) then 1 else 0) := by
        apply sumRange_congr
        intro i
        have hiff : i.castSucc = p ↔ i = p' := by
          constructor
          · intro h; apply Fin.ext; simpa [p'] using congrArg Fin.val h
          · intro h; apply Fin.ext; simpa [p'] using congrArg Fin.val h
        simp only [hiff]
      rw [h1]
      simp only [hlast_ne, ↓reduceIte]
      have hle := ih p' (fun i => f i.castSucc)
      omega

-- ============================================================================
-- 3. Parity indicator reduction: List (Fin 64) -> even-weight Boolean function
-- ============================================================================

def indRaw : List (Fin 64) → Fin 64 → Bool
  | [], _ => false
  | x :: xs, v => if v = x then !(indRaw xs v) else indRaw xs v

def zero64 : Fin 64 := ⟨0, by decide⟩

def indEven (cols : List (Fin 64)) (v : Fin 64) : Bool :=
  if v = zero64 then xorRange 64 (indRaw cols) else indRaw cols v

theorem indRaw_zero_false (cols : List (Fin 64)) (hnz : ∀ v ∈ cols, v.val ≠ 0) :
    indRaw cols zero64 = false := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    simp only [indRaw]
    have hx : x.val ≠ 0 := hnz x (List.mem_cons_self ..)
    have hne : zero64 ≠ x := fun h => hx (congrArg Fin.val h).symm
    simp only [hne, ↓reduceIte]
    exact ih (fun v hv => hnz v (List.mem_cons_of_mem x hv))

theorem pop64_indRaw_le (cols : List (Fin 64)) :
    pop64 (indRaw cols) ≤ cols.length := by
  induction cols with
  | nil =>
    have : pop64 (fun _ => false) = 0 := by decide
    exact Nat.le_of_eq this
  | cons x xs ih =>
    have h1 := sumRange_point_le x (indRaw xs)
    have hstep : pop64 (indRaw (x :: xs)) ≤ pop64 (indRaw xs) + 1 := h1
    simp only [List.length_cons]
    omega

theorem pop64_indEven_le (cols : List (Fin 64)) (hnz : ∀ v ∈ cols, v.val ≠ 0) :
    pop64 (indEven cols) ≤ cols.length + 1 := by
  have h0 : indRaw cols zero64 = false := indRaw_zero_false cols hnz
  have hsub : ∀ v : Fin 64,
      (if indEven cols v then 1 else 0) ≤
      (if indRaw cols v then 1 else 0) + (if v = zero64 then 1 else 0) := by
    intro v
    by_cases hv : v = zero64
    · subst hv
      simp only [indEven, h0, ↓reduceIte]
      cases xorRange 64 (indRaw cols) <;> decide
    · simp [indEven, hv]
  have hsum := sumRange_le hsub
  rw [sumRange_add_fn] at hsum
  have hone : sumRange 64 (fun v : Fin 64 => if v = zero64 then 1 else 0) = 1 := by decide
  have hraw := pop64_indRaw_le cols
  unfold pop64 at *
  omega

/-- Moment of f : Fin 64 -> Bool on a mask m : Fin 64. -/
def moment (f : Fin 64 → Bool) (m : Fin 64) : Bool :=
  xorRange 64 (fun v => if (v.val &&& m.val) == m.val then f v else false)

theorem moment_indEven_zero (cols : List (Fin 64)) (hnz : ∀ v ∈ cols, v.val ≠ 0) :
    moment (indEven cols) zero64 = false := by
  have h0 : indRaw cols zero64 = false := indRaw_zero_false cols hnz
  have heq : ∀ v : Fin 64,
      (if (v.val &&& zero64.val) == zero64.val then indEven cols v else false) =
      xor (indRaw cols v) (if v = zero64 then xorRange 64 (indRaw cols) else false) := by
    intro v
    have hz : ((v.val &&& zero64.val) == zero64.val) = true := by simp [zero64]
    rw [hz]; simp only [↓reduceIte, indEven]
    by_cases hv : v = zero64
    · subst hv; simp only [↓reduceIte, h0, Bool.false_xor]
    · simp only [hv, ↓reduceIte, Bool.xor_false]
  unfold moment
  rw [xorRange_congr heq, xorRange_xor, xorRange_point]
  cases xorRange 64 (indRaw cols) <;> rfl

theorem moment_indEven_eq_raw (cols : List (Fin 64)) (m : Fin 64) (hm : m.val ≠ 0) :
    moment (indEven cols) m = moment (indRaw cols) m := by
  unfold moment
  apply xorRange_congr
  intro v
  by_cases hv : v = zero64
  · subst hv
    have h1 : ((zero64.val &&& m.val) == m.val) = false := by
      simp only [zero64, Nat.zero_and, beq_eq_false_iff_ne, ne_eq]
      exact Ne.symm hm
    simp [h1]
  · simp [indEven, hv]

theorem bit_equiv_triple (v : Fin 64) (a b c : Fin 6) :
    (bit6 v a && bit6 v b && bit6 v c) =
    ((v.val &&& (tripleMask a b c).val) == (tripleMask a b c).val) := by
  revert v a b c; decide

theorem sigTensorList_eq_moment (cols : List (Fin 64)) (a b c : Fin 6) :
    sigTensorList cols a b c = moment (indRaw cols) (tripleMask a b c) := by
  let m := tripleMask a b c
  have hfold : ∀ (l : List (Fin 64)) (init : Bool),
      l.foldl (fun acc v => xor acc (bit6 v a && bit6 v b && bit6 v c)) init =
      xor init (moment (indRaw l) m) := by
    intro l
    induction l with
    | nil =>
      intro init
      have hz : moment (fun _ => false) m = false := by
        unfold moment
        rw [xorRange_congr (g := fun _ => false)]
        · exact xorRange_false 64
        · intro v; split <;> rfl
      simp [indRaw, hz]
    | cons x xs ih =>
      intro init
      simp only [List.foldl]
      rw [ih]
      have hstep : moment (indRaw (x :: xs)) m =
          xor (moment (indRaw xs) m) ((x.val &&& m.val) == m.val) := by
        unfold moment
        have hpoint : ∀ v : Fin 64,
            (if (v.val &&& m.val) == m.val then indRaw (x :: xs) v else false) =
            xor (if (v.val &&& m.val) == m.val then indRaw xs v else false)
                (if v = x then ((x.val &&& m.val) == m.val) else false) := by
          intro v
          by_cases hvx : v = x
          · subst hvx
            simp only [indRaw, ↓reduceIte]
            cases ((v.val &&& m.val) == m.val)
            · simp
            · cases indRaw xs v <;> simp
          · simp [indRaw, hvx]
        rw [xorRange_congr hpoint, xorRange_xor, xorRange_point]
      rw [hstep, bit_equiv_triple x a b c]
      cases init <;> cases moment (indRaw xs) m <;> cases ((x.val &&& m.val) == m.val) <;> rfl
  unfold sigTensorList
  rw [hfold cols false]
  simp [m]

-- ============================================================================
-- 4. Exact Mobius inversion on F_2^6 & RM(2,6) coset characterization
-- ============================================================================

def popcount6 (n : Nat) : Nat :=
  (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) +
  ((n >>> 3) &&& 1) + ((n >>> 4) &&& 1) + ((n >>> 5) &&& 1)

def anf (f : Fin 64 → Bool) (u : Fin 64) : Bool :=
  xorRange 64 (fun v => if (v.val &&& u.val) == v.val then f v else false)

/-- Pre-verify 64x64 Mobius kernels in pure kernel arithmetic via tail-recursive Bool fold. -/
def xorAll64 (g : Fin 64 → Bool) : Bool :=
  let rec go (i : Nat) (acc : Bool) : Bool :=
    match i with
    | 0 => acc
    | k + 1 =>
      if h : k < 64 then go k (xor acc (g ⟨k, h⟩)) else acc
  go 64 false

theorem xorAll64_eq_xorRange (g : Fin 64 → Bool) : xorAll64 g = xorRange 64 g := by
  have hgo : ∀ (k : Nat) (hk : k ≤ 64) (acc : Bool),
      xorAll64.go g k acc = xor acc (xorRange k (fun i => g ⟨i.val, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _ acc; simp [xorAll64.go, xorRange]
    | succ k ih =>
      intro hk acc
      have hlt : k < 64 := by omega
      simp only [xorAll64.go, hlt, ↓reduceDIte]
      rw [ih (by omega)]
      simp only [xorRange]
      have hlast : (⟨(Fin.last k).val, by omega⟩ : Fin 64) = ⟨k, hlt⟩ := rfl
      have hcast_eq : xorRange k (fun i : Fin k => g ⟨i.castSucc.val, by omega⟩) =
                      xorRange k (fun i : Fin k => g ⟨i.val, by omega⟩) :=
        xorRange_congr (fun i => rfl)
      rw [hlast, hcast_eq]
      cases acc <;> cases g ⟨k, hlt⟩ <;>
      cases xorRange k (fun i : Fin k => g ⟨i.val, by omega⟩) <;> rfl
  unfold xorAll64
  rw [hgo 64 (Nat.le_refl 64) false]
  simp only [Bool.false_xor]

/-- Fast 6-bit product factorization for xorRange 64: if f(u) factors over the 6 bits,
    xorRange 64 f = product over b=0..5 of (f_b 0 ^^ f_b 1)! -/
theorem xorRange_split2 (n : Nat) (f : Fin (n + n) → Bool) :
    xorRange (n + n) f =
      xor (xorRange n (fun i => f ⟨i.val, by omega⟩))
          (xorRange n (fun j => f ⟨n + j.val, by omega⟩)) := by
  have hgen : ∀ (m k : Nat) (g : Fin (m + k) → Bool),
      xorRange (m + k) g =
        xor (xorRange m (fun i => g ⟨i.val, by omega⟩))
            (xorRange k (fun j => g ⟨m + j.val, by omega⟩)) := by
    intro m k
    induction k with
    | zero =>
      intro g
      simp only [Nat.add_zero, xorRange, Bool.xor_false]
      exact xorRange_congr (fun i => rfl)
    | succ r ih =>
      intro g
      have h1 : xorRange (m + (r + 1)) g =
          xor (xorRange (m + r) (fun i => g i.castSucc)) (g (Fin.last (m + r))) := rfl
      rw [h1, ih (fun i => g i.castSucc)]
      simp only [xorRange]
      have hlast : (Fin.last (m + r) : Fin (m + (r + 1))) = ⟨m + (Fin.last r).val, by omega⟩ :=
        Fin.ext rfl
      rw [hlast]
      have hl : xorRange m (fun i => g (⟨i.val, by omega⟩ : Fin (m + r)).castSucc) =
                xorRange m (fun i => g ⟨i.val, by omega⟩) := xorRange_congr (fun _ => rfl)
      have hr : xorRange r (fun j => g (⟨m + j.val, by omega⟩ : Fin (m + r)).castSucc) =
                xorRange r (fun j => g ⟨m + j.castSucc.val, by omega⟩) := xorRange_congr (fun _ => rfl)
      rw [hl, hr]
      cases xorRange m (fun i => g ⟨i.val, by omega⟩) <;>
      cases xorRange r (fun j => g ⟨m + j.castSucc.val, by omega⟩) <;>
      cases g ⟨m + (Fin.last r).val, by omega⟩ <;> rfl
  exact hgen n n f

theorem xorRange64_bit_factor (b0 b1 b2 b3 b4 b5 : Bool → Bool) :
    xorRange 64 (fun u =>
      b0 ((u.val &&& 1) == 1) &&
      b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) &&
      b3 (((u.val >>> 3) &&& 1) == 1) &&
      b4 (((u.val >>> 4) &&& 1) == 1) &&
      b5 (((u.val >>> 5) &&& 1) == 1)) =
    (xor (b0 false) (b0 true) &&
     xor (b1 false) (b1 true) &&
     xor (b2 false) (b2 true) &&
     xor (b3 false) (b3 true) &&
     xor (b4 false) (b4 true) &&
     xor (b5 false) (b5 true)) := by
  have step : ∀ (k : Nat) (hk : k < 6) (tail : Fin (2 ^ k) → Bool) (hbit : Bool → Bool),
      xorRange (2 ^ k + 2 ^ k) (fun u =>
        tail ⟨u.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ &&
        hbit (((u.val >>> k) &&& 1) == 1)) =
      (xorRange (2 ^ k) tail && xor (hbit false) (hbit true)) := by
    intro k hk tail hbit
    rw [xorRange_split2]
    have hlo : ∀ i : Fin (2 ^ k),
        (tail ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ &&
         hbit (((i.val >>> k) &&& 1) == 1)) =
        (hbit false && tail i) := by
      intro i
      have hmod : i.val % 2 ^ k = i.val := Nat.mod_eq_of_lt i.isLt
      have hdiv : i.val >>> k = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt i.isLt
      simp [hmod, hdiv, Bool.and_comm]
    have hhi : ∀ j : Fin (2 ^ k),
        (tail ⟨(2 ^ k + j.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ &&
         hbit ((((2 ^ k + j.val) >>> k) &&& 1) == 1)) =
        (hbit true && tail j) := by
      intro j
      have hmod : (2 ^ k + j.val) % 2 ^ k = j.val := by
        rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt j.isLt
      have hdiv : (2 ^ k + j.val) >>> k = 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos k), Nat.div_eq_of_lt j.isLt]
      simp [hmod, hdiv, Bool.and_comm]
    rw [xorRange_congr hlo, xorRange_congr hhi, xorRange_and_const, xorRange_and_const]
    cases xorRange (2 ^ k) tail <;> cases hbit false <;> cases hbit true <;> rfl
  -- Direct 6-step peeling: 64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1!
  have h5 := step 5 (by decide) (fun u =>
      b0 ((u.val &&& 1) == 1) &&
      b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) &&
      b3 (((u.val >>> 3) &&& 1) == 1) &&
      b4 (((u.val >>> 4) &&& 1) == 1)) b5
  have h4 := step 4 (by decide) (fun u =>
      b0 ((u.val &&& 1) == 1) &&
      b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) &&
      b3 (((u.val >>> 3) &&& 1) == 1)) b4
  have h3 := step 3 (by decide) (fun u =>
      b0 ((u.val &&& 1) == 1) &&
      b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1)) b3
  have h2 := step 2 (by decide) (fun u =>
      b0 ((u.val &&& 1) == 1) &&
      b1 (((u.val >>> 1) &&& 1) == 1)) b2
  have h1 := step 1 (by decide) (fun u => b0 ((u.val &&& 1) == 1)) b1
  have h0 : xorRange 2 (fun u => b0 ((u.val &&& 1) == 1)) = xor (b0 false) (b0 true) := by
    simp [xorRange]
  have mod_bit : ∀ (x m k : Nat), k < m → (((x % 2 ^ m) >>> k) &&& 1) = ((x >>> k) &&& 1) := by
    intro x m k hkm
    have hm : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hkm)]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hd : (x % 2 ^ m) / 2 ^ k = (x / 2 ^ k) % 2 ^ (m - k) := by
      rw [hm, Nat.mod_mul_right_div_self]
    rw [hd]
    have h2 : 2 ∣ 2 ^ (m - k) := by
      have hpos : m - k ≥ 1 := by omega
      have : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        conv => lhs; rw [show m - k = (m - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      exact ⟨2 ^ (m - k - 1), this⟩
    exact Nat.mod_mod_of_dvd _ h2
  have mod_bit0 : ∀ (x m : Nat), 0 < m → ((x % 2 ^ m) &&& 1) = (x &&& 1) := by
    intro x m hm; simpa using mod_bit x m 0 hm
  have c5 : xorRange 64 (fun u =>
      b0 ((u.val &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) && b3 (((u.val >>> 3) &&& 1) == 1) &&
      b4 (((u.val >>> 4) &&& 1) == 1) && b5 (((u.val >>> 5) &&& 1) == 1)) =
      xorRange (2 ^ 5 + 2 ^ 5) (fun u =>
      (b0 (((u.val % 2 ^ 5) &&& 1) == 1) && b1 ((((u.val % 2 ^ 5) >>> 1) &&& 1) == 1) &&
       b2 ((((u.val % 2 ^ 5) >>> 2) &&& 1) == 1) && b3 ((((u.val % 2 ^ 5) >>> 3) &&& 1) == 1) &&
       b4 ((((u.val % 2 ^ 5) >>> 4) &&& 1) == 1)) && b5 (((u.val >>> 5) &&& 1) == 1)) :=
    xorRange_congr (fun u => by
      simp only [mod_bit0 _ 5 (by decide), mod_bit _ 5 1 (by decide), mod_bit _ 5 2 (by decide),
                 mod_bit _ 5 3 (by decide), mod_bit _ 5 4 (by decide)])
  have c4 : xorRange 32 (fun u =>
      b0 ((u.val &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) && b3 (((u.val >>> 3) &&& 1) == 1) &&
      b4 (((u.val >>> 4) &&& 1) == 1)) =
      xorRange (2 ^ 4 + 2 ^ 4) (fun u =>
      (b0 (((u.val % 2 ^ 4) &&& 1) == 1) && b1 ((((u.val % 2 ^ 4) >>> 1) &&& 1) == 1) &&
       b2 ((((u.val % 2 ^ 4) >>> 2) &&& 1) == 1) && b3 ((((u.val % 2 ^ 4) >>> 3) &&& 1) == 1)) &&
      b4 (((u.val >>> 4) &&& 1) == 1)) :=
    xorRange_congr (fun u => by
      simp only [mod_bit0 _ 4 (by decide), mod_bit _ 4 1 (by decide), mod_bit _ 4 2 (by decide),
                 mod_bit _ 4 3 (by decide)])
  have c3 : xorRange 16 (fun u =>
      b0 ((u.val &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1) && b3 (((u.val >>> 3) &&& 1) == 1)) =
      xorRange (2 ^ 3 + 2 ^ 3) (fun u =>
      (b0 (((u.val % 2 ^ 3) &&& 1) == 1) && b1 ((((u.val % 2 ^ 3) >>> 1) &&& 1) == 1) &&
       b2 ((((u.val % 2 ^ 3) >>> 2) &&& 1) == 1)) && b3 (((u.val >>> 3) &&& 1) == 1)) :=
    xorRange_congr (fun u => by
      simp only [mod_bit0 _ 3 (by decide), mod_bit _ 3 1 (by decide), mod_bit _ 3 2 (by decide)])
  have c2 : xorRange 8 (fun u =>
      b0 ((u.val &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1) &&
      b2 (((u.val >>> 2) &&& 1) == 1)) =
      xorRange (2 ^ 2 + 2 ^ 2) (fun u =>
      (b0 (((u.val % 2 ^ 2) &&& 1) == 1) && b1 ((((u.val % 2 ^ 2) >>> 1) &&& 1) == 1)) &&
      b2 (((u.val >>> 2) &&& 1) == 1)) :=
    xorRange_congr (fun u => by
      simp only [mod_bit0 _ 2 (by decide), mod_bit _ 2 1 (by decide)])
  have c1 : xorRange 4 (fun u =>
      b0 ((u.val &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1)) =
      xorRange (2 ^ 1 + 2 ^ 1) (fun u =>
      b0 (((u.val % 2 ^ 1) &&& 1) == 1) && b1 (((u.val >>> 1) &&& 1) == 1)) :=
    xorRange_congr (fun u => by simp only [mod_bit0 _ 1 (by decide)])
  rw [c5, h5, c4, h4, c3, h3, c2, h2, c1, h1, h0]

theorem mobius_inv_kernel :
    ∀ v y : Fin 64,
      xorRange 64 (fun u =>
        if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then true else false) =
      (y == v) := by
  intro v y
  have hfact : ∀ u : Fin 64,
      (if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then true else false) =
      (((!((u.val &&& 1) == 1) || bit6 v ⟨0, by decide⟩) && (!bit6 y ⟨0, by decide⟩ || ((u.val &&& 1) == 1))) &&
       ((!(((u.val >>> 1) &&& 1) == 1) || bit6 v ⟨1, by decide⟩) && (!bit6 y ⟨1, by decide⟩ || (((u.val >>> 1) &&& 1) == 1))) &&
       ((!(((u.val >>> 2) &&& 1) == 1) || bit6 v ⟨2, by decide⟩) && (!bit6 y ⟨2, by decide⟩ || (((u.val >>> 2) &&& 1) == 1))) &&
       ((!(((u.val >>> 3) &&& 1) == 1) || bit6 v ⟨3, by decide⟩) && (!bit6 y ⟨3, by decide⟩ || (((u.val >>> 3) &&& 1) == 1))) &&
       ((!(((u.val >>> 4) &&& 1) == 1) || bit6 v ⟨4, by decide⟩) && (!bit6 y ⟨4, by decide⟩ || (((u.val >>> 4) &&& 1) == 1))) &&
       ((!(((u.val >>> 5) &&& 1) == 1) || bit6 v ⟨5, by decide⟩) && (!bit6 y ⟨5, by decide⟩ || (((u.val >>> 5) &&& 1) == 1)))) := by
    intro u
    have hsub : ∀ a b : Fin 64, ((a.val &&& b.val) == a.val) =
        ((!bit6 a ⟨0, by decide⟩ || bit6 b ⟨0, by decide⟩) &&
         (!bit6 a ⟨1, by decide⟩ || bit6 b ⟨1, by decide⟩) &&
         (!bit6 a ⟨2, by decide⟩ || bit6 b ⟨2, by decide⟩) &&
         (!bit6 a ⟨3, by decide⟩ || bit6 b ⟨3, by decide⟩) &&
         (!bit6 a ⟨4, by decide⟩ || bit6 b ⟨4, by decide⟩) &&
         (!bit6 a ⟨5, by decide⟩ || bit6 b ⟨5, by decide⟩)) := by decide
    rw [hsub u v, hsub y u]
    have hrearr : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Bool),
        (if (a0 && a1 && a2 && a3 && a4 && a5) && (b0 && b1 && b2 && b3 && b4 && b5) then true else false) =
        ((a0 && b0) && (a1 && b1) && (a2 && b2) && (a3 && b3) && (a4 && b4) && (a5 && b5)) := by decide
    rw [hrearr]
    simp [bit6]
  rw [xorRange_congr hfact]
  rw [xorRange64_bit_factor
        (fun x => (!x || bit6 v ⟨0, by decide⟩) && (!bit6 y ⟨0, by decide⟩ || x))
        (fun x => (!x || bit6 v ⟨1, by decide⟩) && (!bit6 y ⟨1, by decide⟩ || x))
        (fun x => (!x || bit6 v ⟨2, by decide⟩) && (!bit6 y ⟨2, by decide⟩ || x))
        (fun x => (!x || bit6 v ⟨3, by decide⟩) && (!bit6 y ⟨3, by decide⟩ || x))
        (fun x => (!x || bit6 v ⟨4, by decide⟩) && (!bit6 y ⟨4, by decide⟩ || x))
        (fun x => (!x || bit6 v ⟨5, by decide⟩) && (!bit6 y ⟨5, by decide⟩ || x))]
  have h1bit : ∀ a b : Bool,
      xor ((!false || a) && (!b || false)) ((!true || a) && (!b || true)) = (b == a) := by decide
  simp only [h1bit]
  have heq6 : ∀ v y : Fin 64,
      ((bit6 y ⟨0, by decide⟩ == bit6 v ⟨0, by decide⟩) &&
       (bit6 y ⟨1, by decide⟩ == bit6 v ⟨1, by decide⟩) &&
       (bit6 y ⟨2, by decide⟩ == bit6 v ⟨2, by decide⟩) &&
       (bit6 y ⟨3, by decide⟩ == bit6 v ⟨3, by decide⟩) &&
       (bit6 y ⟨4, by decide⟩ == bit6 v ⟨4, by decide⟩) &&
       (bit6 y ⟨5, by decide⟩ == bit6 v ⟨5, by decide⟩)) = (y == v) := by decide
  exact heq6 v y

theorem mobius_comp_kernel :
    ∀ u v : Fin 64,
      xorRange 64 (fun w =>
        if (w.val &&& u.val) == u.val && (v.val &&& (comp64 w).val) == (comp64 w).val
        then true else false) =
      ((v.val &&& u.val) == v.val) := by
  intro u v
  have hfact : ∀ w : Fin 64,
      (if (w.val &&& u.val) == u.val && (v.val &&& (comp64 w).val) == (comp64 w).val then true else false) =
      (((!bit6 u ⟨0, by decide⟩ || ((w.val &&& 1) == 1)) && (((w.val &&& 1) == 1) || bit6 v ⟨0, by decide⟩)) &&
       ((!bit6 u ⟨1, by decide⟩ || (((w.val >>> 1) &&& 1) == 1)) && ((((w.val >>> 1) &&& 1) == 1) || bit6 v ⟨1, by decide⟩)) &&
       ((!bit6 u ⟨2, by decide⟩ || (((w.val >>> 2) &&& 1) == 1)) && ((((w.val >>> 2) &&& 1) == 1) || bit6 v ⟨2, by decide⟩)) &&
       ((!bit6 u ⟨3, by decide⟩ || (((w.val >>> 3) &&& 1) == 1)) && ((((w.val >>> 3) &&& 1) == 1) || bit6 v ⟨3, by decide⟩)) &&
       ((!bit6 u ⟨4, by decide⟩ || (((w.val >>> 4) &&& 1) == 1)) && ((((w.val >>> 4) &&& 1) == 1) || bit6 v ⟨4, by decide⟩)) &&
       ((!bit6 u ⟨5, by decide⟩ || (((w.val >>> 5) &&& 1) == 1)) && ((((w.val >>> 5) &&& 1) == 1) || bit6 v ⟨5, by decide⟩))) := by
    intro w
    have hsub : ∀ a b : Fin 64, ((a.val &&& b.val) == a.val) =
        ((!bit6 a ⟨0, by decide⟩ || bit6 b ⟨0, by decide⟩) &&
         (!bit6 a ⟨1, by decide⟩ || bit6 b ⟨1, by decide⟩) &&
         (!bit6 a ⟨2, by decide⟩ || bit6 b ⟨2, by decide⟩) &&
         (!bit6 a ⟨3, by decide⟩ || bit6 b ⟨3, by decide⟩) &&
         (!bit6 a ⟨4, by decide⟩ || bit6 b ⟨4, by decide⟩) &&
         (!bit6 a ⟨5, by decide⟩ || bit6 b ⟨5, by decide⟩)) := by decide
    have hcomp : ∀ (x : Fin 64) (p : Fin 6), bit6 (comp64 x) p = !(bit6 x p) := by decide
    rw [show ((w.val &&& u.val) == u.val) = ((u.val &&& w.val) == u.val) by rw [Nat.and_comm]]
    rw [show ((v.val &&& (comp64 w).val) == (comp64 w).val) = (((comp64 w).val &&& v.val) == (comp64 w).val) by rw [Nat.and_comm]]
    rw [hsub u w, hsub (comp64 w) v]
    simp only [hcomp, Bool.not_not]
    have hrearr : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Bool),
        (if (a0 && a1 && a2 && a3 && a4 && a5) && (b0 && b1 && b2 && b3 && b4 && b5) then true else false) =
        ((a0 && b0) && (a1 && b1) && (a2 && b2) && (a3 && b3) && (a4 && b4) && (a5 && b5)) := by decide
    rw [hrearr]
    simp [bit6]
  rw [xorRange_congr hfact]
  rw [xorRange64_bit_factor
        (fun x => (!bit6 u ⟨0, by decide⟩ || x) && (x || bit6 v ⟨0, by decide⟩))
        (fun x => (!bit6 u ⟨1, by decide⟩ || x) && (x || bit6 v ⟨1, by decide⟩))
        (fun x => (!bit6 u ⟨2, by decide⟩ || x) && (x || bit6 v ⟨2, by decide⟩))
        (fun x => (!bit6 u ⟨3, by decide⟩ || x) && (x || bit6 v ⟨3, by decide⟩))
        (fun x => (!bit6 u ⟨4, by decide⟩ || x) && (x || bit6 v ⟨4, by decide⟩))
        (fun x => (!bit6 u ⟨5, by decide⟩ || x) && (x || bit6 v ⟨5, by decide⟩))]
  have h1bit : ∀ a b : Bool,
      xor ((!a || false) && (false || b)) ((!a || true) && (true || b)) = (!b || a) := by decide
  simp only [h1bit]
  have hsub6 : ∀ u v : Fin 64,
      ((!bit6 v ⟨0, by decide⟩ || bit6 u ⟨0, by decide⟩) &&
       (!bit6 v ⟨1, by decide⟩ || bit6 u ⟨1, by decide⟩) &&
       (!bit6 v ⟨2, by decide⟩ || bit6 u ⟨2, by decide⟩) &&
       (!bit6 v ⟨3, by decide⟩ || bit6 u ⟨3, by decide⟩) &&
       (!bit6 v ⟨4, by decide⟩ || bit6 u ⟨4, by decide⟩) &&
       (!bit6 v ⟨5, by decide⟩ || bit6 u ⟨5, by decide⟩)) = ((v.val &&& u.val) == v.val) := by decide
  exact hsub6 u v

theorem anf_reconstruct (f : Fin 64 → Bool) (v : Fin 64) :
    xorRange 64 (fun u => if (u.val &&& v.val) == u.val then anf f u else false) = f v := by
  have h1 : ∀ u : Fin 64,
      (if (u.val &&& v.val) == u.val then anf f u else false) =
      xorRange 64 (fun y =>
        if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then f y else false) := by
    intro u
    by_cases hu : ((u.val &&& v.val) == u.val) = true
    · simp only [hu, ↓reduceIte, anf, Bool.true_and]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact (xorRange_false 64).symm
  rw [xorRange_congr h1, xorRange_swap]
  have h2 : ∀ y : Fin 64,
      xorRange 64 (fun u =>
        if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then f y else false) =
      (if y = v then f v else false) := by
    intro y
    have hfactor : ∀ u : Fin 64,
        (if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then f y else false) =
        (f y && (if (u.val &&& v.val) == u.val && (y.val &&& u.val) == y.val then true else false)) := by
      intro u; split <;> simp
    rw [xorRange_congr hfactor, xorRange_and_const, mobius_inv_kernel v y]
    by_cases hy : y = v
    · subst hy; simp
    · have hne : (y == v) = false := by simp [beq_eq_false_iff_ne, hy]
      simp [hy, hne]
  rw [xorRange_congr h2, xorRange_point]

theorem anf_eq_xor_comp_moment (f : Fin 64 → Bool) (u : Fin 64) :
    anf f u = xorRange 64 (fun w =>
      if (w.val &&& u.val) == u.val then moment f (comp64 w) else false) := by
  have h1 : ∀ w : Fin 64,
      (if (w.val &&& u.val) == u.val then moment f (comp64 w) else false) =
      xorRange 64 (fun v =>
        if (w.val &&& u.val) == u.val && (v.val &&& (comp64 w).val) == (comp64 w).val
        then f v else false) := by
    intro w
    by_cases hw : ((w.val &&& u.val) == u.val) = true
    · simp only [hw, ↓reduceIte, moment, Bool.true_and]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact (xorRange_false 64).symm
  rw [xorRange_congr h1, xorRange_swap]
  unfold anf
  apply xorRange_congr
  intro v
  have hfactor : ∀ w : Fin 64,
      (if (w.val &&& u.val) == u.val && (v.val &&& (comp64 w).val) == (comp64 w).val
       then f v else false) =
      (f v && (if (w.val &&& u.val) == u.val && (v.val &&& (comp64 w).val) == (comp64 w).val
               then true else false)) := by
    intro w; split <;> simp
  rw [xorRange_congr hfactor, xorRange_and_const, mobius_comp_kernel u v]
  cases ((v.val &&& u.val) == v.val) <;> simp

theorem mask_le3_from_triple :
    ∀ m : Fin 64, popcount6 m.val ≤ 3 →
      m = zero64 ∨ ∃ a b c : Fin 6, m = tripleMask a b c := by
  decide

theorem supermask_comp_popcount :
    ∀ u w : Fin 64, 3 ≤ popcount6 u.val → (w.val &&& u.val) == u.val →
      popcount6 (comp64 w).val ≤ 3 := by
  decide

theorem anf_deg_ge3_zero (q : Fin 64 → Bool)
    (hm : ∀ m : Fin 64, popcount6 m.val ≤ 3 → moment q m = false)
    (u : Fin 64) (hu : 3 ≤ popcount6 u.val) :
    anf q u = false := by
  rw [anf_eq_xor_comp_moment]
  rw [xorRange_congr (g := fun _ => false)]
  · exact xorRange_false 64
  · intro w
    by_cases hw : ((w.val &&& u.val) == u.val) = true
    · simp only [hw, ↓reduceIte]
      exact hm (comp64 w) (supermask_comp_popcount u w hu hw)
    · simp [hw]

-- ============================================================================
-- 5. Explicit cubic f3 in RM(3,6) and 4-slice Dickson weight lower bound
-- ============================================================================

def f3 (v : Fin 64) : Bool :=
  let a0 := bit6 v ⟨0, by decide⟩
  let a1 := bit6 v ⟨1, by decide⟩
  let b0 := bit6 v ⟨2, by decide⟩
  let b1 := bit6 v ⟨3, by decide⟩
  let c0 := bit6 v ⟨4, by decide⟩
  let c1 := bit6 v ⟨5, by decide⟩
  xor (xor (xor (xor (a1 && b1 && c1) (a1 && b0 && c0))
                     (a0 && b1 && c0))
                (a0 && b0 && c1))
           (a0 && b0 && c0)

theorem f3_moment_zero : moment f3 zero64 = false := by
  unfold moment; rw [← xorAll64_eq_xorRange]; decide

theorem f3_matches_target :
    ∀ a b c : Fin 6, moment f3 (tripleMask a b c) = targetTensor a b c := by
  intro a b c
  unfold moment; rw [← xorAll64_eq_xorRange]
  revert a b c; decide

def evalQuad4 (qm : Fin 64) (aff : Fin 32) (u : Fin 16) : Bool :=
  let b0 := (u.val &&& 1) == 1
  let b1 := ((u.val >>> 1) &&& 1) == 1
  let b2 := ((u.val >>> 2) &&& 1) == 1
  let b3 := ((u.val >>> 3) &&& 1) == 1
  let a0 := (aff.val &&& 1) == 1
  let a1 := ((aff.val >>> 1) &&& 1) == 1
  let a2 := ((aff.val >>> 2) &&& 1) == 1
  let a3 := ((aff.val >>> 3) &&& 1) == 1
  let ac := ((aff.val >>> 4) &&& 1) == 1
  let q0 := (qm.val &&& 1) == 1
  let q1 := ((qm.val >>> 1) &&& 1) == 1
  let q2 := ((qm.val >>> 2) &&& 1) == 1
  let q3 := ((qm.val >>> 3) &&& 1) == 1
  let q4 := ((qm.val >>> 4) &&& 1) == 1
  let q5 := ((qm.val >>> 5) &&& 1) == 1
  xor ac
    (xor (a0 && b0)
    (xor (a1 && b1)
    (xor (a2 && b2)
    (xor (a3 && b3)
    (xor (q0 && b0 && b1)
    (xor (q1 && b0 && b2)
    (xor (q2 && b0 && b3)
    (xor (q3 && b1 && b2)
    (xor (q4 && b1 && b3)
         (q5 && b2 && b3))))))))))

def wtQuad4 (qm : Fin 64) (aff : Fin 32) : Nat :=
  sumRange 16 (fun u => if evalQuad4 qm aff u then 1 else 0)

/-- Closed-form minimum weight of any 4-variable quadratic form qm in Fin 64 (Dickson's theorem):
    0 if qm = 0, 6 if qm has symplectic rank 4 (bent: q0*q5 ^ q1*q4 ^ q2*q3 = 1), else 4! -/
def minWtQuad4 (qm : Fin 64) : Nat :=
  if qm.val == 0 then 0
  else
    let q0 := (qm.val &&& 1) == 1
    let q1 := ((qm.val >>> 1) &&& 1) == 1
    let q2 := ((qm.val >>> 2) &&& 1) == 1
    let q3 := ((qm.val >>> 3) &&& 1) == 1
    let q4 := ((qm.val >>> 4) &&& 1) == 1
    let q5 := ((qm.val >>> 5) &&& 1) == 1
    if xor (q0 && q5) (xor (q1 && q4) (q2 && q3)) then 6 else 4

theorem minWtQuad4_le : ∀ (qm : Fin 64) (aff : Fin 32), minWtQuad4 qm ≤ wtQuad4 qm aff := by
  decide

def f3SliceQ (c : Fin 4) : Fin 64 :=
  match c.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨14, by decide⟩
  | 2 => ⟨18, by decide⟩
  | _ => ⟨28, by decide⟩

theorem four_slice_sum_ge_18 :
    ∀ Q : Fin 64,
      minWtQuad4 (xorFin64 Q (f3SliceQ ⟨0, by decide⟩)) +
      minWtQuad4 (xorFin64 Q (f3SliceQ ⟨1, by decide⟩)) +
      minWtQuad4 (xorFin64 Q (f3SliceQ ⟨2, by decide⟩)) +
      minWtQuad4 (xorFin64 Q (f3SliceQ ⟨3, by decide⟩)) ≥ 18 := by
  decide

def extractQ (c_anf : Fin 64 → Bool) : Fin 64 :=
  let b (mask : Nat) (h : mask < 64) : Nat := if c_anf ⟨mask, h⟩ then 1 else 0
  let v :=
    b 3 (by decide) +
    2 * b 5 (by decide) +
    4 * b 9 (by decide) +
    8 * b 6 (by decide) +
    16 * b 10 (by decide) +
    32 * b 12 (by decide)
  ⟨v, by
    have h0 : b 3 (by decide) ≤ 1 := by simp [b]; split <;> decide
    have h1 : b 5 (by decide) ≤ 1 := by simp [b]; split <;> decide
    have h2 : b 9 (by decide) ≤ 1 := by simp [b]; split <;> decide
    have h3 : b 6 (by decide) ≤ 1 := by simp [b]; split <;> decide
    have h4 : b 10 (by decide) ≤ 1 := by simp [b]; split <;> decide
    have h5 : b 12 (by decide) ≤ 1 := by simp [b]; split <;> decide
    omega⟩

def extractAff (c_anf : Fin 64 → Bool) (c : Fin 4) : Fin 32 :=
  let c0 := (c.val &&& 1) == 1
  let c1 := ((c.val >>> 1) &&& 1) == 1
  let get (m : Nat) (h : m < 64) : Bool := c_anf ⟨m, h⟩
  let a0 := xor (get 1 (by decide)) (xor (c0 && get 17 (by decide)) (c1 && get 33 (by decide)))
  let a1 := xor (get 2 (by decide)) (xor (c0 && get 18 (by decide)) (c1 && get 34 (by decide)))
  let a2 := xor (get 4 (by decide)) (xor (c0 && get 20 (by decide)) (c1 && get 36 (by decide)))
  let a3 := xor (get 8 (by decide)) (xor (c0 && get 24 (by decide)) (c1 && get 40 (by decide)))
  let ac := xor (get 0 (by decide))
            (xor (c0 && get 16 (by decide))
            (xor (c1 && get 32 (by decide))
                 (c0 && c1 && get 48 (by decide))))
  let toN (x : Bool) : Nat := if x then 1 else 0
  let v := toN a0 + 2 * toN a1 + 4 * toN a2 + 8 * toN a3 + 16 * toN ac
  ⟨v, by
    have h0 : toN a0 ≤ 1 := by simp [toN]; split <;> decide
    have h1 : toN a1 ≤ 1 := by simp [toN]; split <;> decide
    have h2 : toN a2 ≤ 1 := by simp [toN]; split <;> decide
    have h3 : toN a3 ≤ 1 := by simp [toN]; split <;> decide
    have h4 : toN ac ≤ 1 := by simp [toN]; split <;> decide
    omega⟩

def sliceIdx (c : Fin 4) (u : Fin 16) : Fin 64 :=
  ⟨u.val + 16 * c.val, by have := u.isLt; have := c.isLt; omega⟩

theorem evalQuad4_affine_lin (q1 q2 s : Fin 64) (a1 a2 : Fin 32) (u : Fin 16) :
    evalQuad4 (xorFin64 (xorFin64 q1 q2) s) (xorFin32 a1 a2) u =
    xor (xor (evalQuad4 (xorFin64 q1 s) a1 u)
             (evalQuad4 (xorFin64 q2 s) a2 u))
        (evalQuad4 (xorFin64 zero64 s) ⟨0, by decide⟩ u) := by
  have hbit_xor : ∀ (x y k : Nat),
      ((((x ^^^ y) >>> k) &&& 1) == 1) = xor (((x >>> k) &&& 1) == 1) (((y >>> k) &&& 1) == 1) := by
    intro x y k
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
    have hx : (x >>> k) &&& 1 ≤ 1 := Nat.and_le_right
    have hy : (y >>> k) &&& 1 ≤ 1 := Nat.and_le_right
    have : ∀ p q : Nat, p ≤ 1 → q ≤ 1 → ((p ^^^ q) == 1) = xor (p == 1) (q == 1) := by
      intro p q hp hq
      match p, q with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
    exact this _ _ hx hy
  have hbit0_xor : ∀ (x y : Nat),
      (((x ^^^ y) &&& 1) == 1) = xor ((x &&& 1) == 1) ((y &&& 1) == 1) := by
    intro x y; simpa using hbit_xor x y 0
  have hterm2 : ∀ (p q m : Bool), (xor p q && m) = xor (p && m) (q && m) := by decide
  have hzero_b : (((0 : Nat) &&& 1) == 1) = false := rfl
  have hzero_k : ∀ k : Nat, ((((0 : Nat) >>> k) &&& 1) == 1) = false := by intro k; simp
  have hxor11 : ∀ (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c5 a6 b6 c6 a7 b7 c7 a8 b8 c8 a9 b9 c9 a10 b10 c10 : Bool),
      xor (xor a0 b0) (xor (xor a1 b1) (xor (xor a2 b2) (xor (xor a3 b3) (xor (xor a4 b4)
      (xor (xor (xor a5 b5) c5) (xor (xor (xor a6 b6) c6) (xor (xor (xor a7 b7) c7)
      (xor (xor (xor a8 b8) c8) (xor (xor (xor a9 b9) c9) (xor (xor a10 b10) c10)))))))))) =
      xor (xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor (xor a5 c5) (xor (xor a6 c6) (xor (xor a7 c7) (xor (xor a8 c8) (xor (xor a9 c9) (xor a10 c10)))))))))))
               (xor b0 (xor b1 (xor b2 (xor b3 (xor b4 (xor (xor b5 c5) (xor (xor b6 c6) (xor (xor b7 c7) (xor (xor b8 c8) (xor (xor b9 c9) (xor b10 c10))))))))))))
          (xor c5 (xor c6 (xor c7 (xor c8 (xor c9 c10))))) := by
    intro a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c5 a6 b6 c6 a7 b7 c7 a8 b8 c8 a9 b9 c9 a10 b10 c10
    have base : ∀ x y z : Bool, xor (xor x y) z = xor (xor (xor x z) (xor y z)) z := by decide
    have step2 : ∀ x y z u v w : Bool,
        xor (xor (xor x y) z) (xor (xor u v) w) =
        xor (xor (xor (xor x z) u) (xor (xor y z) v)) (xor z w) := by decide
    have step3 : ∀ x y u v w : Bool,
        xor (xor x y) (xor (xor u v) w) = xor (xor (xor x u) (xor y v)) w := by decide
    rw [base a10 b10 c10]
    rw [step2 a9 b9 c9]
    rw [step2 a8 b8 c8]
    rw [step2 a7 b7 c7]
    rw [step2 a6 b6 c6]
    rw [step2 a5 b5 c5]
    rw [step3 a4 b4]
    rw [step3 a3 b3]
    rw [step3 a2 b2]
    rw [step3 a1 b1]
    rw [step3 a0 b0]
  unfold evalQuad4 xorFin64 xorFin32 zero64
  dsimp only
  simp only [hbit_xor, hbit0_xor, Nat.zero_xor, hzero_b, hzero_k,
             Bool.false_and, Bool.false_xor, hterm2]
  exact hxor11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem extractQ_xor (a b : Fin 64 → Bool) :
    extractQ (fun i => xor (a i) (b i)) = xorFin64 (extractQ a) (extractQ b) := by
  have helper : ∀ (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Bool),
      let toN (x : Bool) : Nat := if x then 1 else 0
      toN (xor x0 y0) + 2 * toN (xor x1 y1) + 4 * toN (xor x2 y2) +
        8 * toN (xor x3 y3) + 16 * toN (xor x4 y4) + 32 * toN (xor x5 y5) =
      (toN x0 + 2 * toN x1 + 4 * toN x2 + 8 * toN x3 + 16 * toN x4 + 32 * toN x5) ^^^
      (toN y0 + 2 * toN y1 + 4 * toN y2 + 8 * toN y3 + 16 * toN y4 + 32 * toN y5) := by
    decide
  apply Fin.ext
  unfold extractQ xorFin64
  dsimp only
  exact helper _ _ _ _ _ _ _ _ _ _ _ _

theorem extractAff_xor (a b : Fin 64 → Bool) (c : Fin 4) :
    extractAff (fun i => xor (a i) (b i)) c = xorFin32 (extractAff a c) (extractAff b c) := by
  have helper : ∀ (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Bool),
      let toN (x : Bool) : Nat := if x then 1 else 0
      toN (xor x0 y0) + 2 * toN (xor x1 y1) + 4 * toN (xor x2 y2) +
        8 * toN (xor x3 y3) + 16 * toN (xor x4 y4) =
      (toN x0 + 2 * toN x1 + 4 * toN x2 + 8 * toN x3 + 16 * toN x4) ^^^
      (toN y0 + 2 * toN y1 + 4 * toN y2 + 8 * toN y3 + 16 * toN y4) := by
    decide
  have hlin3 : ∀ (c0 c1 a0 b0 a1 b1 a2 b2 : Bool),
      xor (xor a0 b0) (xor (c0 && xor a1 b1) (c1 && xor a2 b2)) =
      xor (xor a0 (xor (c0 && a1) (c1 && a2))) (xor b0 (xor (c0 && b1) (c1 && b2))) := by
    decide
  have hlin4 : ∀ (c0 c1 a0 b0 a1 b1 a2 b2 a3 b3 : Bool),
      xor (xor a0 b0) (xor (c0 && xor a1 b1) (xor (c1 && xor a2 b2) (c0 && c1 && xor a3 b3))) =
      xor (xor a0 (xor (c0 && a1) (xor (c1 && a2) (c0 && c1 && a3))))
          (xor b0 (xor (c0 && b1) (xor (c1 && b2) (c0 && c1 && b3)))) := by
    decide
  apply Fin.ext
  unfold extractAff xorFin32
  dsimp only
  rw [hlin3, hlin3, hlin3, hlin3, hlin4]
  exact helper _ _ _ _ _ _ _ _ _ _

theorem slice_eval_zero (c : Fin 4) (u : Fin 16) :
    xor (f3 (sliceIdx c u)) false =
    evalQuad4 (xorFin64 (extractQ (fun _ => false)) (f3SliceQ c)) (extractAff (fun _ => false) c) u := by
  revert c u; decide

theorem slice_eval_basis (k : Fin 64) (c : Fin 4) (u : Fin 16) :
    let g : Fin 64 → Bool := fun i => i == k
    let v := sliceIdx c u
    xor (f3 v) (popcount6 k.val ≤ 2 && ((k.val &&& v.val) == k.val)) =
    evalQuad4 (xorFin64 (extractQ g) (f3SliceQ c)) (extractAff g c) u := by
  revert k c u; decide

theorem slice_eval_eq (c_anf : Fin 64 → Bool)
    (hdeg : ∀ u : Fin 64, 3 ≤ popcount6 u.val → c_anf u = false)
    (c : Fin 4) (u : Fin 16) :
    xor (f3 (sliceIdx c u))
        (xorRange 64 (fun m => if (m.val &&& (sliceIdx c u).val) == m.val then c_anf m else false)) =
    evalQuad4 (xorFin64 (extractQ c_anf) (f3SliceQ c)) (extractAff c_anf c) u := by
  let v := sliceIdx c u
  have h22 : xorRange 64 (fun m => if (m.val &&& v.val) == m.val then c_anf m else false) =
      xorRange 64 (fun m =>
        if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then c_anf m else false) := by
    apply xorRange_congr
    intro m
    by_cases hle : popcount6 m.val ≤ 2
    · simp [hle]
    · have hge : 3 ≤ popcount6 m.val := by omega
      have hfalse : c_anf m = false := hdeg m hge
      have hnot : (decide (popcount6 m.val ≤ 2)) = false := by simp [hle]
      simp [hfalse, hnot]
  rw [h22]
  -- Affine basis decomposition over the 64 Boolean coordinates of c_anf
  let LHS (g : Fin 64 → Bool) : Bool :=
    xor (f3 v) (xorRange 64 (fun m =>
      if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then g m else false))
  let RHS (g : Fin 64 → Bool) : Bool :=
    evalQuad4 (xorFin64 (extractQ g) (f3SliceQ c)) (extractAff g c) u
  have h0_sum : xorRange 64 (fun m =>
      if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then false else false) = false := by
    rw [xorRange_congr (g := fun _ => false)]
    · exact xorRange_false 64
    · intro m; split <;> rfl
  have h0 : LHS (fun _ => false) = RHS (fun _ => false) := by
    dsimp only [LHS, RHS]
    rw [h0_sum]
    exact slice_eval_zero c u
  have hlinL : ∀ a b : Fin 64 → Bool,
      LHS (fun i => xor (a i) (b i)) = xor (xor (LHS a) (LHS b)) (LHS (fun _ => false)) := by
    intro a b
    dsimp only [LHS]
    have hsp : ∀ m : Fin 64,
        (if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then xor (a m) (b m) else false) =
        xor (if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then a m else false)
            (if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then b m else false) := by
      intro m; split <;> rfl
    rw [xorRange_congr hsp, xorRange_xor, h0_sum]
    cases f3 v <;>
    cases xorRange 64 (fun m => if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then a m else false) <;>
    cases xorRange 64 (fun m => if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then b m else false) <;> rfl
  have hlinR : ∀ a b : Fin 64 → Bool,
      RHS (fun i => xor (a i) (b i)) = xor (xor (RHS a) (RHS b)) (RHS (fun _ => false)) := by
    intro a b
    dsimp only [RHS]
    have hQ0 : extractQ (fun _ => false) = zero64 := by decide
    have hA0 : ∀ c' : Fin 4, extractAff (fun _ => false) c' = ⟨0, by decide⟩ := by decide
    rw [extractQ_xor, extractAff_xor, hQ0, hA0 c]
    exact evalQuad4_affine_lin (extractQ a) (extractQ b) (f3SliceQ c) (extractAff a c) (extractAff b c) u
  have hbasis : ∀ k : Fin 64, LHS (fun i => i == k) = RHS (fun i => i == k) := by
    intro k
    dsimp only [LHS, RHS]
    have hpt : xorRange 64 (fun m =>
        if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then (m == k) else false) =
        (popcount6 k.val ≤ 2 && ((k.val &&& v.val) == k.val)) := by
      have heq : ∀ m : Fin 64,
          (if popcount6 m.val ≤ 2 && ((m.val &&& v.val) == m.val) then (m == k) else false) =
          (if m = k then (popcount6 k.val ≤ 2 && ((k.val &&& v.val) == k.val)) else false) := by
        intro m
        by_cases hmk : m = k
        · subst hmk
          simp only [beq_self_eq_true, ↓reduceIte]
          cases (decide (popcount6 m.val ≤ 2) && ((m.val &&& v.val) == m.val)) <;> rfl
        · have hne : (m == k) = false := by simp [beq_eq_false_iff_ne, hmk]
          simp only [hmk, hne, ↓reduceIte]
          cases (decide (popcount6 m.val ≤ 2) && ((m.val &&& v.val) == m.val)) <;> rfl
      rw [xorRange_congr heq, xorRange_point]
    rw [hpt]
    exact slice_eval_basis k c u
  let pref (n : Nat) : Fin 64 → Bool := fun i => if i.val < n then c_anf i else false
  have hpref : ∀ n ≤ 64, LHS (pref n) = RHS (pref n) := by
    intro n hn
    induction n with
    | zero =>
      have hz : pref 0 = fun _ => false := by funext i; simp [pref]
      rw [hz]; exact h0
    | succ k ih =>
      have hk : k < 64 := by omega
      let kf : Fin 64 := ⟨k, hk⟩
      have hstep : pref (k + 1) =
          fun i => xor (pref k i) (if c_anf kf then (i == kf) else false) := by
        funext i
        simp only [pref]
        by_cases hik : i.val < k
        · have hik1 : i.val < k + 1 := by omega
          have hne : (i == kf) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Fin.ext_iff, kf]; omega
          simp [hik, hik1, hne]
        · by_cases heq : i.val = k
          · have hik1 : i.val < k + 1 := by omega
            have hieq : i = kf := Fin.ext heq
            subst hieq
            simp [hik, hik1]
          · have hnot1 : ¬ (i.val < k + 1) := by omega
            have hne : (i == kf) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, Fin.ext_iff, kf]; exact heq
            simp [hik, hnot1, hne]
      rw [hstep, hlinL, hlinR, ih (by omega), h0]
      cases c_anf kf
      · simp [h0]
      · simp [hbasis kf]
  have hfull : pref 64 = c_anf := by funext i; simp [pref, i.isLt]
  change LHS c_anf = RHS c_anf
  rw [← hfull]
  exact hpref 64 (Nat.le_refl 64)

theorem pop64_eq_sum4 (f : Fin 64 → Bool) :
    pop64 f =
      sumRange 16 (fun u => if f (sliceIdx ⟨0, by decide⟩ u) then 1 else 0) +
      sumRange 16 (fun u => if f (sliceIdx ⟨1, by decide⟩ u) then 1 else 0) +
      sumRange 16 (fun u => if f (sliceIdx ⟨2, by decide⟩ u) then 1 else 0) +
      sumRange 16 (fun u => if f (sliceIdx ⟨3, by decide⟩ u) then 1 else 0) := by
  unfold pop64
  have h1 := sumRange_split 48 16 (fun v => if f v then 1 else 0)
  have h2 := sumRange_split 32 16 (fun v => if f ⟨v.val, by omega⟩ then 1 else 0)
  have h3 := sumRange_split 16 16 (fun v => if f ⟨v.val, by omega⟩ then 1 else 0)
  rw [h1, h2, h3]
  have c0 : sumRange 16 (fun i => if f ⟨i.val, by omega⟩ then 1 else 0) =
            sumRange 16 (fun u => if f (sliceIdx ⟨0, by decide⟩ u) then 1 else 0) :=
    sumRange_congr (fun u => by
      have : (⟨u.val, by omega⟩ : Fin 64) = sliceIdx ⟨0, by decide⟩ u := by
        apply Fin.ext; simp [sliceIdx]
      rw [this])
  have c1 : sumRange 16 (fun j => if f ⟨16 + j.val, by omega⟩ then 1 else 0) =
            sumRange 16 (fun u => if f (sliceIdx ⟨1, by decide⟩ u) then 1 else 0) :=
    sumRange_congr (fun u => by
      have : (⟨16 + u.val, by omega⟩ : Fin 64) = sliceIdx ⟨1, by decide⟩ u := by
        apply Fin.ext; simp [sliceIdx]; omega
      rw [this])
  have c2 : sumRange 16 (fun j => if f ⟨32 + j.val, by omega⟩ then 1 else 0) =
            sumRange 16 (fun u => if f (sliceIdx ⟨2, by decide⟩ u) then 1 else 0) :=
    sumRange_congr (fun u => by
      have : (⟨32 + u.val, by omega⟩ : Fin 64) = sliceIdx ⟨2, by decide⟩ u := by
        apply Fin.ext; simp [sliceIdx]; omega
      rw [this])
  have c3 : sumRange 16 (fun j => if f ⟨48 + j.val, by omega⟩ then 1 else 0) =
            sumRange 16 (fun u => if f (sliceIdx ⟨3, by decide⟩ u) then 1 else 0) :=
    sumRange_congr (fun u => by
      have : (⟨48 + u.val, by omega⟩ : Fin 64) = sliceIdx ⟨3, by decide⟩ u := by
        apply Fin.ext; simp [sliceIdx]; omega
      rw [this])
  rw [c0, c1, c2, c3]

-- ============================================================================
-- 6. MAIN LOWER BOUND THEOREM: Every valid mult-2 circuit has >= 17 T gates!
-- ============================================================================

theorem mult2_tcount_lower_bound (cols : List (Fin 64)) (hvalid : ValidSubmission cols) :
    17 ≤ cols.length := by
  rcases hvalid with ⟨hnz, hsig⟩
  let f := indEven cols
  let q : Fin 64 → Bool := fun v => xor (f v) (f3 v)
  have hqm : ∀ m : Fin 64, popcount6 m.val ≤ 3 → moment q m = false := by
    intro m hm
    have hsplit : moment q m = xor (moment f m) (moment f3 m) := by
      unfold moment q
      have hcongr : ∀ v : Fin 64,
          (if (v.val &&& m.val) == m.val then xor (f v) (f3 v) else false) =
          xor (if (v.val &&& m.val) == m.val then f v else false)
              (if (v.val &&& m.val) == m.val then f3 v else false) := by
        intro v; split <;> rfl
      rw [xorRange_congr hcongr, xorRange_xor]
    rw [hsplit]
    rcases mask_le3_from_triple m hm with hm0 | ⟨a, b, c, htr⟩
    · rw [hm0, moment_indEven_zero cols hnz, f3_moment_zero]; rfl
    · rw [htr, moment_indEven_eq_raw cols (tripleMask a b c) (tripleMask_ne_zero a b c)]
      rw [← sigTensorList_eq_moment cols a b c, hsig a b c, f3_matches_target a b c]
      cases targetTensor a b c <;> rfl
  have hqdeg : ∀ u : Fin 64, 3 ≤ popcount6 u.val → anf q u = false :=
    anf_deg_ge3_zero q hqm
  have hslice : ∀ (c : Fin 4) (u : Fin 16),
      f (sliceIdx c u) =
      evalQuad4 (xorFin64 (extractQ (anf q)) (f3SliceQ c)) (extractAff (anf q) c) u := by
    intro c u
    let v := sliceIdx c u
    have hfv : f v = xor (f3 v) (q v) := by
      dsimp only [q]
      cases f v <;> cases f3 v <;> rfl
    rw [hfv, ← anf_reconstruct q v]
    exact slice_eval_eq (anf q) hqdeg c u
  have hpop : 18 ≤ pop64 f := by
    rw [pop64_eq_sum4 f]
    have h0 : minWtQuad4 (xorFin64 (extractQ (anf q)) (f3SliceQ ⟨0, by decide⟩)) ≤
        sumRange 16 (fun u => if f (sliceIdx ⟨0, by decide⟩ u) then 1 else 0) := by
      rw [sumRange_congr (fun u => by rw [hslice ⟨0, by decide⟩ u])]
      exact minWtQuad4_le _ _
    have h1 : minWtQuad4 (xorFin64 (extractQ (anf q)) (f3SliceQ ⟨1, by decide⟩)) ≤
        sumRange 16 (fun u => if f (sliceIdx ⟨1, by decide⟩ u) then 1 else 0) := by
      rw [sumRange_congr (fun u => by rw [hslice ⟨1, by decide⟩ u])]
      exact minWtQuad4_le _ _
    have h2 : minWtQuad4 (xorFin64 (extractQ (anf q)) (f3SliceQ ⟨2, by decide⟩)) ≤
        sumRange 16 (fun u => if f (sliceIdx ⟨2, by decide⟩ u) then 1 else 0) := by
      rw [sumRange_congr (fun u => by rw [hslice ⟨2, by decide⟩ u])]
      exact minWtQuad4_le _ _
    have h3 : minWtQuad4 (xorFin64 (extractQ (anf q)) (f3SliceQ ⟨3, by decide⟩)) ≤
        sumRange 16 (fun u => if f (sliceIdx ⟨3, by decide⟩ u) then 1 else 0) := by
      rw [sumRange_congr (fun u => by rw [hslice ⟨3, by decide⟩ u])]
      exact minWtQuad4_le _ _
    have hsum18 := four_slice_sum_ge_18 (extractQ (anf q))
    omega
  have hle : pop64 f ≤ cols.length + 1 := pop64_indEven_le cols hnz
  omega

-- ============================================================================
-- 7. EXPLICIT 17-COLUMN WITNESS (QArena tcount#28) & OPTIMALITY THEOREM
-- ============================================================================

def witness17 : List (Fin 64) :=
  [ ⟨18, by decide⟩, ⟨22, by decide⟩, ⟨34, by decide⟩, ⟨23, by decide⟩,
    ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨9, by decide⟩,  ⟨17, by decide⟩,
    ⟨11, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨12, by decide⟩,
    ⟨32, by decide⟩, ⟨15, by decide⟩, ⟨44, by decide⟩, ⟨47, by decide⟩,
    ⟨1, by decide⟩ ]

theorem witness17_valid : ValidSubmission witness17 := by
  constructor
  · intro v hv
    have : ∀ x ∈ witness17, x.val ≠ 0 := by decide
    exact this v hv
  · decide

theorem witness17_length : witness17.length = 17 := rfl

theorem mult2_tcount_optimal :
    (∃ cols : List (Fin 64), ValidSubmission cols ∧ cols.length = 17) ∧
    (∀ cols : List (Fin 64), ValidSubmission cols → 17 ≤ cols.length) :=
  ⟨⟨witness17, witness17_valid, witness17_length⟩, mult2_tcount_lower_bound⟩

#print axioms mult2_tcount_optimal

end ClearSpring.TCountMult2
