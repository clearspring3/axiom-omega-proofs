/-
  ClearSpring Research Lab — AXIOM-OMEGA
  QArena /b/leanfactor Submission: Lehman's Deterministic O(N^{1/3}) Integer Factoring Algorithm (1974)

  Proves `QArena.Factor.PolyBound QArenaSubmission.algo 100000 1 9 3`:
    - Exponent: e = a / D = 1 / 3  (first formally verified sub-sqrt(N) factoring bound on QArena)
    - Log power: k = b / D = 3     (cost <= 100000 * N^(1/3) * (len N)^3 bit-ops for every N >= 2)
    - Self-contained: imports ONLY `QArenaFactor.Model` (uses zero Mathlib tactics or heavy libraries).
    - Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

  Algorithm outline (exact register-machine AST `QArenaSubmission.algo : Stmt`):
    1. Phase 0 (`cbrtStmt`): exact binary-search integer cube root `B = floor(N^(1/3))` in O((len N)^3) bit-ops.
    2. Phase 1 (`trialDivStmt`): trial division over `d = 2 .. max(2, B)` in O(N^(1/3) * (len N)^2) bit-ops.
    3. Phase 2 (`lehmanPhaseStmt`): for `k = 1 .. B`, scans `a = ceilSqrt(4*k*N) + t` for
       `0 <= t <= floor(sqrt(N / (16*k*B^2)))`, checking `a^2 - 4*k*N = b^2` via binary-search `isqrtStmt`
       and extracting a nontrivial factor via Euclidean `gcdStmt (a + b) N`.
       Exact pure-Nat Stern-Brocot unimodular descent guarantees a factor for every composite N passing Phase 1,
       and exact pure-Nat hyperbola double-counting proves total inner iterations <= 4*B, giving O(N^(1/3) * (len N)^3).
-/
import QArenaFactor.Model

namespace QArenaSubmission
open QArena.Factor

/-- Elementary primality predicate (equivalent to Mathlib's `Nat.Prime` via `Nat.prime_def`). -/
def NatPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

-- ============================================================================
-- 1. Init-only Bit-Length & Primitive Cost Bounds
-- ============================================================================

theorem one_le_len (n : Nat) : 1 ≤ len n := Nat.le_add_left 1 _

theorem two_le_len {n : Nat} (hn : 2 ≤ n) : 2 ≤ len n := by
  unfold len
  have h1 : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  omega

theorem len_zero : len 0 = 1 := by decide
theorem len_one : len 1 = 1 := by decide
theorem len_two : len 2 = 2 := by decide
theorem len_four : len 4 = 3 := by decide
theorem len_16 : len 16 = 5 := by decide

theorem lt_two_pow_len (n : Nat) : n < 2 ^ len n := by
  unfold len
  by_cases hn : n = 0
  · subst hn; decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self n.log2)

theorem two_pow_log2_le {n : Nat} (hn : n ≠ 0) : 2 ^ n.log2 ≤ n :=
  (Nat.le_log2 hn).mp (Nat.le_refl _)

theorem len_mono {a b : Nat} (h : a ≤ b) : len a ≤ len b := by
  unfold len
  by_cases ha : a = 0
  · subst ha; rw [Nat.log2_zero]; exact Nat.add_le_add_right (Nat.zero_le _) 1
  · have hb : b ≠ 0 := by omega
    have hpow : 2 ^ a.log2 ≤ b := Nat.le_trans (two_pow_log2_le ha) h
    have hle : a.log2 ≤ b.log2 := (Nat.le_log2 hb).mpr hpow
    omega

theorem len_mul_le (a b : Nat) : len (a * b) ≤ len a + len b := by
  by_cases hab : a * b = 0
  · rw [hab, len_zero]; have := one_le_len a; omega
  · have ha : a < 2 ^ len a := lt_two_pow_len a
    have hb : b < 2 ^ len b := lt_two_pow_len b
    have hprod : a * b < 2 ^ (len a + len b) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ha hb
    have hlt : (a * b).log2 < len a + len b := (Nat.log2_lt hab).mpr hprod
    change (a * b).log2 + 1 ≤ len a + len b
    omega

theorem len_add_one_le (a : Nat) : len (a + 1) ≤ len a + 1 := by
  have h : a + 1 ≤ 2 * (a + 1) := by omega
  by_cases ha : a = 0
  · subst ha; decide
  · have hle : a + 1 ≤ 2 * a := by omega
    have h1 := len_mono hle
    have h2 : len (2 * a) ≤ len 2 + len a := len_mul_le 2 a
    have hpow : a + 1 < 2 ^ (len a + 1) := by
      have ha' := lt_two_pow_len a
      rw [Nat.pow_succ]; omega
    have hlt := (Nat.log2_lt (by omega : a + 1 ≠ 0)).mpr hpow
    unfold len at *; omega

theorem len_add_le (a b : Nat) : len (a + b) ≤ max (len a) (len b) + 1 := by
  by_cases hab : a + b = 0
  · rw [hab, len_zero]; have := one_le_len a; omega
  · have ha : a < 2 ^ max (len a) (len b) :=
      Nat.lt_of_lt_of_le (lt_two_pow_len a) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    have hb : b < 2 ^ max (len a) (len b) :=
      Nat.lt_of_lt_of_le (lt_two_pow_len b) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    have hsum : a + b < 2 ^ (max (len a) (len b) + 1) := by
      rw [Nat.pow_succ]; omega
    have hlt := (Nat.log2_lt hab).mpr hsum
    change (a + b).log2 + 1 ≤ max (len a) (len b) + 1
    omega

/-- Universal upper bound on the cost of any single primitive with operands/result of length ≤ W. -/
def U (W : Nat) : Nat := W * W + 3 * W + 1

theorem cost_const_le {k W : Nat} (hk : len k ≤ W) : 1 + len k ≤ U W := by
  unfold U; omega

theorem cost_copy_le {v W : Nat} (hv : len v ≤ W) : 1 + 2 * len v ≤ U W := by
  unfold U; omega

theorem cost_cond_le {a b W : Nat} (ha : len a ≤ W) (hb : len b ≤ W) :
    1 + len a + len b ≤ U W := by
  unfold U; omega

theorem cost_bin_le {op : BinOp} {a b W : Nat}
    (ha : len a ≤ W) (hb : len b ≤ W) (hr : len (op.eval a b) ≤ W) :
    op.cost a b ≤ U W := by
  unfold BinOp.cost U
  have hmul : len a * len b ≤ W * W := Nat.mul_le_mul ha hb
  cases op <;> dsimp only <;> omega

-- ============================================================================
-- 2. State Bookkeeping & Generic Loop Rule
-- ============================================================================

@[simp] theorem tick_reg (σ : State) (c : Nat) : (σ.tick c).reg = σ.reg := rfl
@[simp] theorem tick_cost (σ : State) (c : Nat) : (σ.tick c).cost = σ.cost + c := rfl
@[simp] theorem write_reg (σ : State) (r v i : Nat) :
    (σ.write r v).reg i = if i = r then v else σ.reg i := rfl
@[simp] theorem write_cost (σ : State) (r v : Nat) : (σ.write r v).cost = σ.cost := rfl

theorem loop_rule (c : Cond) (s : Stmt) (I : State → Prop) (V : State → Nat)
    (h : ∀ σ, I σ → c.eval σ = true →
      ∃ σ', Exec s (σ.tick (c.cost σ)) σ' ∧ I σ' ∧ V σ' < V σ) :
    ∀ σ, I σ → ∃ τ, I τ ∧ c.eval τ = false ∧ Exec (.loop c s) σ (τ.tick (c.cost τ)) := by
  suffices H : ∀ n σ, V σ = n → I σ →
      ∃ τ, I τ ∧ c.eval τ = false ∧ Exec (.loop c s) σ (τ.tick (c.cost τ)) from
    fun σ hI => H _ σ rfl hI
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ σ, V σ = n → I σ →
      ∃ τ, I τ ∧ c.eval τ = false ∧ Exec (.loop c s) σ (τ.tick (c.cost τ))) n ?_
  intro n ih σ hv hI
  cases hc : c.eval σ with
  | false => exact ⟨σ, hI, hc, Exec.loopF hc⟩
  | true =>
    obtain ⟨σ', hs, hI', hV⟩ := h σ hI hc
    obtain ⟨τ, hτ, hτc, hτe⟩ := ih (V σ') (hv ▸ hV) σ' rfl hI'
    exact ⟨τ, hτ, hτc, Exec.loopT hc hs hτe⟩

-- ============================================================================
-- 3. Reusable Subroutines: isqrtStmt, cbrtStmt, gcdStmt
-- ============================================================================

/-
  Register discipline:
    Fixed constants: 0 = N, 20 = 0, 21 = 1, 22 = 2, 23 = 4, 24 = 16
    Main state:      1..15, 26..29
    Subroutine scratch ONLY: 16, 17, 18, 19, 25
-/

def isScratch (r : Nat) : Prop :=
  r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 25

/-- Binary-search integer square root: computes `reg res := Nat.sqrt (reg arg)`.
    Requires: `reg 21 = 1`, `reg 22 = 2`, `arg` and `res` are not scratch, `arg ≠ res`,
    `res ≠ 21`, `res ≠ 22`. -/
def isqrtStmt (arg res : Nat) : Stmt :=
  .seq (.const 16 0)
  (.seq (.bin .add 17 arg 21)
  (.seq (.bin .add 25 16 21)
  (.seq (.loop (.lt 25 17)
    (.seq (.bin .add 18 16 17)
    (.seq (.bin .div 18 18 22)
    (.seq (.bin .mul 19 18 18)
    (.seq (.ite (.lt arg 19) (.copy 17 18) (.copy 16 18))
          (.bin .add 25 16 21))))))
    (.copy res 16))))

/-- Binary-search integer cube root: computes `reg 2 := cbrt (reg 0)`.
    Requires: `reg 21 = 1`, `reg 22 = 2`. -/
def cbrtStmt : Stmt :=
  .seq (.const 16 0)
  (.seq (.bin .add 17 0 21)
  (.seq (.bin .add 25 16 21)
  (.seq (.loop (.lt 25 17)
    (.seq (.bin .add 18 16 17)
    (.seq (.bin .div 18 18 22)
    (.seq (.bin .mul 19 18 18)
    (.seq (.bin .mul 19 19 18)
    (.seq (.ite (.lt 0 19) (.copy 17 18) (.copy 16 18))
          (.bin .add 25 16 21)))))))
    (.copy 2 16))))

/-- Euclidean GCD: computes `reg res := Nat.gcd (reg aReg) (reg bReg)`.
    Requires: `reg 20 = 0`, `aReg`, `bReg`, `res` are not in `{16, 17, 18}`, `res ≠ 20`. -/
def gcdStmt (aReg bReg res : Nat) : Stmt :=
  .seq (.copy 16 aReg)
  (.seq (.copy 17 bReg)
  (.seq (.loop (.lt 20 17)
    (.seq (.bin .mod 18 16 17)
    (.seq (.copy 16 17)
          (.copy 17 18))))
    (.copy res 16)))

-- Helper: halving step count bound for binary search on `[lo, hi)`
theorem bsearch_steps_dec {lo hi : Nat} (hlt : lo + 1 < hi) :
    let mid := (lo + hi) / 2
    2 * (hi - mid - 1) ≤ hi - lo - 1 ∧
    2 * (mid - lo - 1) ≤ hi - lo - 1 ∧
    lo < mid ∧ mid < hi := by
  dsimp only
  omega

theorem len_halving_dec {d d' : Nat} (hd : 0 < d) (h2 : 2 * d' ≤ d) :
    d' = 0 ∨ len d' + 1 ≤ len d := by
  by_cases h0 : d' = 0
  · left; exact h0
  · right
    have hpow : 2 ^ (d'.log2 + 1) ≤ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
      have hle := two_pow_log2_le h0
      omega
    have hlog : d'.log2 + 1 ≤ d.log2 := (Nat.le_log2 (by omega)).mpr hpow
    unfold len; omega

/-- Helper: `isqrtStmt` specification and exact `O((len X)^3)` cost bound. -/
theorem isqrtStmt_spec (arg res W : Nat) (σ : State)
    (harg_ns : ¬ isScratch arg) (_hres_ns : ¬ isScratch res)
    (_hne : arg ≠ res) (_hres21 : res ≠ 21) (_hres22 : res ≠ 22)
    (hr21 : σ.reg 21 = 1) (hr22 : σ.reg 22 = 2)
    (hW : 2 ≤ W)
    (hXlen : len (σ.reg arg + 1) ≤ W) :
    ∃ σ', Exec (isqrtStmt arg res) σ σ' ∧
      σ'.reg res = Nat.sqrt (σ.reg arg) ∧
      (∀ r, r ≠ res → ¬ isScratch r → σ'.reg r = σ.reg r) ∧
      σ'.cost ≤ σ.cost + (7 * W + 12) * U (2 * W + 2) := by
  let X := σ.reg arg
  let W2 := 2 * W + 2
  have h1W2 : 1 ≤ W2 := by omega
  have h2W2 : 2 ≤ W2 := by omega
  have hlenX : len X ≤ W := Nat.le_trans (len_mono (by omega : X ≤ X + 1)) hXlen
  have hlenX1 : len (X + 1) ≤ W := hXlen
  have hlenX_W2 : len X ≤ W2 := by omega
  have hlen0_W2 : len 0 ≤ W2 := by rw [len_zero]; omega
  have hlen1_W2 : len 1 ≤ W2 := by rw [len_one]; omega
  have hlen2_W2 : len 2 ≤ W2 := by rw [len_two]; omega
  -- Helper: any value ≤ 2 * (X + 1) has len ≤ W + 1 ≤ W2; any square of ≤ X+1 has len ≤ 2*W ≤ W2
  have hlen_le_W2 : ∀ v : Nat, v ≤ 2 * (X + 1) → len v ≤ W2 := by
    intro v hv
    have h1 := len_mono hv
    have h2 := len_mul_le 2 (X + 1)
    rw [len_two] at h2
    omega
  have hlen_sq_W2 : ∀ v : Nat, v ≤ X + 1 → len (v * v) ≤ W2 := by
    intro v hv
    have h1 := len_mul_le v v
    have h2 := len_mono hv
    omega
  -- Loop invariant
  let Inv : State → Prop := fun s =>
    s.reg arg = X ∧ s.reg 21 = 1 ∧ s.reg 22 = 2 ∧
    (∀ r, ¬ isScratch r → s.reg r = σ.reg r) ∧
    s.reg 16 < s.reg 17 ∧
    s.reg 17 ≤ X + 1 ∧
    s.reg 25 = s.reg 16 + 1 ∧
    s.reg 16 * s.reg 16 ≤ X ∧
    X < s.reg 17 * s.reg 17 ∧
    s.cost + (if s.reg 17 - s.reg 16 - 1 = 0 then 0 else len (s.reg 17 - s.reg 16 - 1)) * (7 * U W2)
      ≤ σ.cost + 3 * U W2 + W * (7 * U W2)
  let V : State → Nat := fun s => s.reg 17 - s.reg 16
  -- Init 3 instructions
  have hinit_exec : Exec (.seq (.const 16 0) (.seq (.bin .add 17 arg 21) (.bin .add 25 16 21))) σ
      ((((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1)).write 25 1).tick (BinOp.add.cost 0 1)) := by
    have h1 : Exec (.const 16 0) σ ((σ.write 16 0).tick (1 + len 0)) := Exec.const 16 0 σ
    have harg16 : arg ≠ 16 := fun h => harg_ns (Or.inl h)
    have h2 : Exec (.bin .add 17 arg 21) ((σ.write 16 0).tick (1 + len 0))
        ((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1)) := by
      have := Exec.bin .add 17 arg 21 ((σ.write 16 0).tick (1 + len 0))
      simpa [BinOp.eval, harg16, hr21, X] using this
    have h3 : Exec (.bin .add 25 16 21)
        ((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1))
        ((((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1)).write 25 1).tick (BinOp.add.cost 0 1)) := by
      have := Exec.bin .add 25 16 21 ((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1))
      simpa [BinOp.eval, hr21] using this
    exact Exec.seq h1 (Exec.seq h2 h3)
  let σ0 := (((((σ.write 16 0).tick (1 + len 0)).write 17 (X + 1)).tick (BinOp.add.cost X 1)).write 25 1).tick (BinOp.add.cost 0 1)
  have hInv0 : Inv σ0 := by
    have harg16 : arg ≠ 16 := fun h => harg_ns (Or.inl h)
    have harg17 : arg ≠ 17 := fun h => harg_ns (Or.inr (Or.inl h))
    have harg25 : arg ≠ 25 := fun h => harg_ns (Or.inr (Or.inr (Or.inr (Or.inr h))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σ0, harg16, harg17, harg25, X]
    · simp [σ0, hr21]
    · simp [σ0, hr22]
    · intro r hr
      have h16 : r ≠ 16 := fun h => hr (Or.inl h)
      have h17 : r ≠ 17 := fun h => hr (Or.inr (Or.inl h))
      have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp [σ0, h16, h17, h25]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
      have hsq : X + 1 ≤ (X + 1) * (X + 1) := Nat.le_mul_self (X + 1)
      omega
    · simp only [σ0, write_reg, tick_reg, write_cost, tick_cost]
      simp only [show (17 : Nat) ≠ 25 by decide, show (16 : Nat) ≠ 25 by decide,
                 show (16 : Nat) ≠ 17 by decide, ↓reduceIte]
      have hc1 : 1 + len 0 ≤ U W2 := cost_const_le hlen0_W2
      have hc2 : BinOp.add.cost X 1 ≤ U W2 := cost_bin_le hlenX_W2 hlen1_W2 (by simp [BinOp.eval]; omega)
      have hc3 : BinOp.add.cost 0 1 ≤ U W2 := cost_bin_le hlen0_W2 hlen1_W2 (by simp [BinOp.eval]; exact hlen1_W2)
      have hlen_rem : (if X + 1 - 0 - 1 = 0 then 0 else len (X + 1 - 0 - 1)) ≤ W := by
        split
        · exact Nat.zero_le W
        · have : X + 1 - 0 - 1 = X := by omega
          rw [this]; exact hlenX
      have hmul_rem := Nat.mul_le_mul_right (7 * U W2) hlen_rem
      omega
  -- Loop body step
  have hstep : ∀ s, Inv s → (Cond.lt 25 17).eval s = true →
      ∃ s', Exec (.seq (.bin .add 18 16 17)
                  (.seq (.bin .div 18 18 22)
                  (.seq (.bin .mul 19 18 18)
                  (.seq (.ite (.lt arg 19) (.copy 17 18) (.copy 16 18))
                        (.bin .add 25 16 21))))) (s.tick ((Cond.lt 25 17).cost s)) s' ∧
            Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨harg, h21, h22, hpres, hlo_lt_hi, hhi_le, hr25, hlo_sq, hhi_sq, hcost⟩
    simp only [Cond.eval, decide_eq_true_eq] at hc
    let lo := s.reg 16
    let hi := s.reg 17
    have hlt : lo + 1 < hi := by omega
    have hdec := bsearch_steps_dec hlt
    let mid := (lo + hi) / 2
    have hmid_lo : lo < mid := hdec.2.2.1
    have hmid_hi : mid < hi := hdec.2.2.2
    have hmid_le : mid ≤ X + 1 := by omega
    have harg18 : arg ≠ 18 := fun h => harg_ns (Or.inr (Or.inr (Or.inl h)))
    have harg19 : arg ≠ 19 := fun h => harg_ns (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have harg16 : arg ≠ 16 := fun h => harg_ns (Or.inl h)
    have harg17 : arg ≠ 17 := fun h => harg_ns (Or.inr (Or.inl h))
    have harg25 : arg ≠ 25 := fun h => harg_ns (Or.inr (Or.inr (Or.inr (Or.inr h))))
    -- Cost bounds for the 7 primitives
    have hct_loop : (Cond.lt 25 17).cost s ≤ U W2 := by
      unfold Cond.cost
      exact cost_cond_le (by rw [hr25]; exact hlen_le_W2 _ (by omega)) (hlen_le_W2 _ (by omega))
    have hc_add : BinOp.add.cost lo hi ≤ U W2 :=
      cost_bin_le (hlen_le_W2 _ (by omega)) (hlen_le_W2 _ (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 _ (by omega))
    have hc_div : BinOp.div.cost (lo + hi) 2 ≤ U W2 :=
      cost_bin_le (hlen_le_W2 _ (by omega)) hlen2_W2 (by simp [BinOp.eval]; exact hlen_le_W2 _ (by omega))
    have hc_mul : BinOp.mul.cost mid mid ≤ U W2 :=
      cost_bin_le (hlen_le_W2 _ (by omega)) (hlen_le_W2 _ (by omega)) (by simp [BinOp.eval]; exact hlen_sq_W2 mid hmid_le)
    have hc_ite : 1 + len X + len (mid * mid) ≤ U W2 :=
      cost_cond_le hlenX_W2 (hlen_sq_W2 mid hmid_le)
    have hc_copy : 1 + 2 * len mid ≤ U W2 :=
      cost_copy_le (hlen_le_W2 _ (by omega))
    -- Progress on remaining length
    have hd_pos : 0 < hi - lo - 1 := by omega
    have hrem_ne : hi - lo - 1 ≠ 0 := by omega
    -- First 3 arithmetic ops
    let s1 := s.tick ((Cond.lt 25 17).cost s)
    let s2 := (s1.write 18 (lo + hi)).tick (BinOp.add.cost lo hi)
    let s3 := (s2.write 18 mid).tick (BinOp.div.cost (lo + hi) 2)
    let s4 := (s3.write 19 (mid * mid)).tick (BinOp.mul.cost mid mid)
    have he1 : Exec (.bin .add 18 16 17) s1 s2 := by
      have := Exec.bin .add 18 16 17 s1; simpa [s1, s2, BinOp.eval, lo, hi] using this
    have he2 : Exec (.bin .div 18 18 22) s2 s3 := by
      have := Exec.bin .div 18 18 22 s2; simpa [s1, s2, s3, BinOp.eval, h22, mid] using this
    have he3 : Exec (.bin .mul 19 18 18) s3 s4 := by
      have := Exec.bin .mul 19 18 18 s3; simpa [s1, s2, s3, s4, BinOp.eval] using this
    by_cases hcmp : X < mid * mid
    · -- Branch: hi := mid
      let s5 := ((s4.tick ((Cond.lt arg 19).cost s4)).write 17 mid).tick (1 + 2 * len mid)
      let s6 := (s5.write 25 (lo + 1)).tick (BinOp.add.cost lo 1)
      have he4 : Exec (.ite (.lt arg 19) (.copy 17 18) (.copy 16 18)) s4 s5 := by
        apply Exec.iteT
        · simp [s4, s3, s2, s1, Cond.eval, harg, harg18, harg19, hcmp]
        · have := Exec.copy 17 18 (s4.tick ((Cond.lt arg 19).cost s4))
          simpa [s5, s4, s3, s2, s1] using this
      have he5 : Exec (.bin .add 25 16 21) s5 s6 := by
        have := Exec.bin .add 25 16 21 s5
        simpa [s6, s5, s4, s3, s2, s1, BinOp.eval, h21, lo] using this
      have hc_add25 : BinOp.add.cost lo 1 ≤ U W2 :=
        cost_bin_le (hlen_le_W2 _ (by omega)) hlen1_W2 (by simp [BinOp.eval]; exact hlen_le_W2 _ (by omega))
      have hlen_drop : (if mid - lo - 1 = 0 then 0 else len (mid - lo - 1)) + 1 ≤
                       (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) := by
        simp only [hrem_ne, ↓reduceIte]
        rcases len_halving_dec hd_pos hdec.2.1 with h0 | hle
        · simp [mid, h0]; have := one_le_len (hi - lo - 1); omega
        · by_cases h0 : mid - lo - 1 = 0
          · simp [h0]; have := one_le_len (hi - lo - 1); omega
          · simp [h0]; exact hle
      refine ⟨s6, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he4 he5))), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s6, s5, s4, s3, s2, s1, harg, harg17, harg18, harg19, harg25]
        · simp [s6, s5, s4, s3, s2, s1, h21]
        · simp [s6, s5, s4, s3, s2, s1, h22]
        · intro r hr
          have h17 : r ≠ 17 := fun h => hr (Or.inr (Or.inl h))
          have h18 : r ≠ 18 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
          have h19 : r ≠ 19 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          simp [s6, s5, s4, s3, s2, s1, h17, h18, h19, h25, hpres r hr]
        · simp [s6, s5, s4, s3, s2, s1, lo]; omega
        · simp [s6, s5, s4, s3, s2, s1]; omega
        · simp [s6, s5, s4, s3, s2, s1, lo]
        · have h16 : s6.reg 16 = s.reg 16 := by simp [s6, s5, s4, s3, s2, s1, lo]
          rw [h16]; exact hlo_sq
        · simp [s6, s5, s4, s3, s2, s1]; exact hcmp
        · have hite_cost : (Cond.lt arg 19).cost s4 = 1 + len X + len (mid * mid) := by
            simp [Cond.cost, s4, s3, s2, s1, harg, harg18, harg19]
          have hreg16 : s6.reg 16 = lo := by simp [s6, s5, s4, s3, s2, s1, lo]
          have hreg17 : s6.reg 17 = mid := by simp [s6, s5, s4, s3, s2, s1]
          have hcost_s6 : s6.cost = s.cost + (Cond.lt 25 17).cost s + BinOp.add.cost lo hi +
              BinOp.div.cost (lo + hi) 2 + BinOp.mul.cost mid mid + (Cond.lt arg 19).cost s4 +
              (1 + 2 * len mid) + BinOp.add.cost lo 1 := by
            simp [s6, s5, s4, s3, s2, s1]
          rw [hreg16, hreg17, hcost_s6, hite_cost]
          have hcost' : s.cost + (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (7 * U W2) ≤
              σ.cost + 3 * U W2 + W * (7 * U W2) := hcost
          have hstep_drop : (if mid - lo - 1 = 0 then 0 else len (mid - lo - 1)) * (7 * U W2) + 7 * U W2 ≤
              (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (7 * U W2) := by
            have := Nat.mul_le_mul_right (7 * U W2) hlen_drop
            rw [Nat.add_mul, Nat.one_mul] at this
            exact this
          omega
      · simp [V, s6, s5, s4, s3, s2, s1, lo, hi]; omega
    · -- Branch: lo := mid
      have hmid_sq : mid * mid ≤ X := Nat.le_of_not_lt hcmp
      let s5 := ((s4.tick ((Cond.lt arg 19).cost s4)).write 16 mid).tick (1 + 2 * len mid)
      let s6 := (s5.write 25 (mid + 1)).tick (BinOp.add.cost mid 1)
      have he4 : Exec (.ite (.lt arg 19) (.copy 17 18) (.copy 16 18)) s4 s5 := by
        apply Exec.iteF
        · simp [s4, s3, s2, s1, Cond.eval, harg, harg18, harg19, hcmp]
        · have := Exec.copy 16 18 (s4.tick ((Cond.lt arg 19).cost s4))
          simpa [s5, s4, s3, s2, s1] using this
      have he5 : Exec (.bin .add 25 16 21) s5 s6 := by
        have := Exec.bin .add 25 16 21 s5
        simpa [s6, s5, s4, s3, s2, s1, BinOp.eval, h21] using this
      have hc_add25 : BinOp.add.cost mid 1 ≤ U W2 :=
        cost_bin_le (hlen_le_W2 _ (by omega)) hlen1_W2 (by simp [BinOp.eval]; exact hlen_le_W2 _ (by omega))
      have hlen_drop : (if hi - mid - 1 = 0 then 0 else len (hi - mid - 1)) + 1 ≤
                       (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) := by
        simp only [hrem_ne, ↓reduceIte]
        rcases len_halving_dec hd_pos hdec.1 with h0 | hle
        · simp [mid, h0]; have := one_le_len (hi - lo - 1); omega
        · by_cases h0 : hi - mid - 1 = 0
          · simp [h0]; have := one_le_len (hi - lo - 1); omega
          · simp [h0]; exact hle
      refine ⟨s6, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he4 he5))), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s6, s5, s4, s3, s2, s1, harg, harg16, harg18, harg19, harg25]
        · simp [s6, s5, s4, s3, s2, s1, h21]
        · simp [s6, s5, s4, s3, s2, s1, h22]
        · intro r hr
          have h16 : r ≠ 16 := fun h => hr (Or.inl h)
          have h18 : r ≠ 18 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
          have h19 : r ≠ 19 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          simp [s6, s5, s4, s3, s2, s1, h16, h18, h19, h25, hpres r hr]
        · simp [s6, s5, s4, s3, s2, s1, hi]; omega
        · simp [s6, s5, s4, s3, s2, s1, hi]; omega
        · simp [s6, s5, s4, s3, s2, s1]
        · simp [s6, s5, s4, s3, s2, s1]; exact hmid_sq
        · have h17 : s6.reg 17 = s.reg 17 := by simp [s6, s5, s4, s3, s2, s1, hi]
          rw [h17]; exact hhi_sq
        · have hite_cost : (Cond.lt arg 19).cost s4 = 1 + len X + len (mid * mid) := by
            simp [Cond.cost, s4, s3, s2, s1, harg, harg18, harg19]
          have hreg16 : s6.reg 16 = mid := by simp [s6, s5, s4, s3, s2, s1]
          have hreg17 : s6.reg 17 = hi := by simp [s6, s5, s4, s3, s2, s1, hi]
          have hcost_s6 : s6.cost = s.cost + (Cond.lt 25 17).cost s + BinOp.add.cost lo hi +
              BinOp.div.cost (lo + hi) 2 + BinOp.mul.cost mid mid + (Cond.lt arg 19).cost s4 +
              (1 + 2 * len mid) + BinOp.add.cost mid 1 := by
            simp [s6, s5, s4, s3, s2, s1]
          rw [hreg16, hreg17, hcost_s6, hite_cost]
          have hcost' : s.cost + (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (7 * U W2) ≤
              σ.cost + 3 * U W2 + W * (7 * U W2) := hcost
          have hstep_drop : (if hi - mid - 1 = 0 then 0 else len (hi - mid - 1)) * (7 * U W2) + 7 * U W2 ≤
              (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (7 * U W2) := by
            have := Nat.mul_le_mul_right (7 * U W2) hlen_drop
            rw [Nat.add_mul, Nat.one_mul] at this
            exact this
          omega
      · simp [V, s6, s5, s4, s3, s2, s1, lo, hi]; omega
  -- Finish loop + final copy
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.lt 25 17) _ Inv V hstep σ0 hInv0
  rcases hτ with ⟨hargτ, _, _, hpresτ, hlo_lt_hi, hhi_le, hr25τ, hlo_sq, hhi_sq, hcostτ⟩
  simp only [Cond.eval, decide_eq_false_iff_not] at hτc
  have hhi_eq : τ.reg 17 = τ.reg 16 + 1 := by omega
  have hsqrt_eq : τ.reg 16 = Nat.sqrt X := by
    have h1 : τ.reg 16 ≤ Nat.sqrt X := by
      have hlt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt X
      have hnot : ¬ (Nat.sqrt X + 1 ≤ τ.reg 16) := by
        intro hge
        have : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ τ.reg 16 * τ.reg 16 := Nat.mul_le_mul hge hge
        omega
      omega
    have h2 : Nat.sqrt X ≤ τ.reg 16 := by
      have hsq := Nat.sqrt_le X
      have hnot : ¬ (τ.reg 16 + 1 ≤ Nat.sqrt X) := by
        intro hge
        have : (τ.reg 16 + 1) * (τ.reg 16 + 1) ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul hge hge
        rw [← hhi_eq] at this
        omega
      omega
    omega
  let τ' := τ.tick ((Cond.lt 25 17).cost τ)
  let σf := (τ'.write res (τ.reg 16)).tick (1 + 2 * len (τ.reg 16))
  have hcopy : Exec (.copy res 16) τ' σf := by
    have := Exec.copy res 16 τ'; simpa [σf, τ'] using this
  have hfull : Exec (isqrtStmt arg res) σ σf := by
    unfold isqrtStmt
    cases hinit_exec with
    | seq ha hbc =>
      cases hbc with
      | seq hb hc =>
        exact Exec.seq ha (Exec.seq hb (Exec.seq hc (Exec.seq hτe hcopy)))
  have hc_exit : (Cond.lt 25 17).cost τ ≤ U W2 := by
    unfold Cond.cost
    exact cost_cond_le (by rw [hr25τ]; exact hlen_le_W2 _ (by omega)) (hlen_le_W2 _ (by omega))
  have hc_copy : 1 + 2 * len (τ.reg 16) ≤ U W2 :=
    cost_copy_le (hlen_le_W2 _ (by omega))
  refine ⟨σf, hfull, ?_, ?_, ?_⟩
  · simp [σf, hsqrt_eq, X]
  · intro r hrne hrns
    simp [σf, τ', hrne, hpresτ r hrns]
  · change σf.cost ≤ σ.cost + (7 * W + 12) * U W2
    have hcf : σf.cost = τ.cost + (Cond.lt 25 17).cost τ + (1 + 2 * len (τ.reg 16)) := by
      simp [σf, τ']
    have hmul7 : W * (7 * U W2) = 7 * W * U W2 := by ac_rfl
    have hmul12 : (7 * W + 12) * U W2 = 7 * W * U W2 + 12 * U W2 := by rw [Nat.add_mul]
    have hcostτ' : τ.cost ≤ σ.cost + 3 * U W2 + W * (7 * U W2) := Nat.le_trans (Nat.le_add_right _ _) hcostτ
    omega

-- ============================================================================
-- 3b. `cbrtStmt` and `gcdStmt` Specifications
-- ============================================================================

/-- Specification and `O((len N)^3)` cost bound for `cbrtStmt`. -/
theorem cbrtStmt_spec (N W : Nat) (σ : State)
    (hr0 : σ.reg 0 = N) (hr21 : σ.reg 21 = 1) (hr22 : σ.reg 22 = 2)
    (hN2 : 2 ≤ N) (hW : 2 ≤ W) (hNlen : len (N + 1) ≤ W) :
    ∃ σ', Exec cbrtStmt σ σ' ∧
      σ'.reg 2 * σ'.reg 2 * σ'.reg 2 ≤ N ∧
      N < (σ'.reg 2 + 1) * (σ'.reg 2 + 1) * (σ'.reg 2 + 1) ∧
      (∀ r, r ≠ 2 → ¬ isScratch r → σ'.reg r = σ.reg r) ∧
      σ'.cost ≤ σ.cost + (8 * W + 12) * U (3 * W + 2) := by
  let W3 := 3 * W + 2
  have hlenN : len N ≤ W := Nat.le_trans (len_mono (by omega : N ≤ N + 1)) hNlen
  have hlenN_W3 : len N ≤ W3 := by omega
  have hlen0_W3 : len 0 ≤ W3 := by rw [len_zero]; omega
  have hlen1_W3 : len 1 ≤ W3 := by rw [len_one]; omega
  have hlen2_W3 : len 2 ≤ W3 := by rw [len_two]; omega
  have hlen_le_W3 : ∀ v : Nat, v ≤ 2 * (N + 1) → len v ≤ W3 := by
    intro v hv
    have h1 := len_mono hv
    have h2 := len_mul_le 2 (N + 1)
    rw [len_two] at h2; omega
  have hlen_sq_W3 : ∀ v : Nat, v ≤ N + 1 → len (v * v) ≤ W3 := by
    intro v hv
    have h1 := len_mul_le v v; have h2 := len_mono hv; omega
  have hlen_cu_W3 : ∀ v : Nat, v ≤ N + 1 → len (v * v * v) ≤ W3 := by
    intro v hv
    have h1 := len_mul_le (v * v) v
    have h2 := len_mul_le v v
    have h3 := len_mono hv; omega
  let Inv : State → Prop := fun s =>
    s.reg 0 = N ∧ s.reg 21 = 1 ∧ s.reg 22 = 2 ∧
    (∀ r, ¬ isScratch r → s.reg r = σ.reg r) ∧
    s.reg 16 < s.reg 17 ∧
    s.reg 17 ≤ N + 1 ∧
    s.reg 25 = s.reg 16 + 1 ∧
    s.reg 16 * s.reg 16 * s.reg 16 ≤ N ∧
    N < s.reg 17 * s.reg 17 * s.reg 17 ∧
    s.cost + (if s.reg 17 - s.reg 16 - 1 = 0 then 0 else len (s.reg 17 - s.reg 16 - 1)) * (8 * U W3)
      ≤ σ.cost + 3 * U W3 + W * (8 * U W3)
  let V : State → Nat := fun s => s.reg 17 - s.reg 16
  let σ0 := (((((σ.write 16 0).tick (1 + len 0)).write 17 (N + 1)).tick (BinOp.add.cost N 1)).write 25 1).tick (BinOp.add.cost 0 1)
  have hinit_exec : Exec (.seq (.const 16 0) (.seq (.bin .add 17 0 21) (.bin .add 25 16 21))) σ σ0 := by
    have h1 := Exec.const 16 0 σ
    have h2 : Exec (.bin .add 17 0 21) ((σ.write 16 0).tick (1 + len 0))
        ((((σ.write 16 0).tick (1 + len 0)).write 17 (N + 1)).tick (BinOp.add.cost N 1)) := by
      have := Exec.bin .add 17 0 21 ((σ.write 16 0).tick (1 + len 0))
      simpa [BinOp.eval, hr0, hr21] using this
    have h3 : Exec (.bin .add 25 16 21)
        ((((σ.write 16 0).tick (1 + len 0)).write 17 (N + 1)).tick (BinOp.add.cost N 1)) σ0 := by
      have := Exec.bin .add 25 16 21 ((((σ.write 16 0).tick (1 + len 0)).write 17 (N + 1)).tick (BinOp.add.cost N 1))
      simpa [σ0, BinOp.eval, hr21] using this
    exact Exec.seq h1 (Exec.seq h2 h3)
  have hInv0 : Inv σ0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σ0, hr0]
    · simp [σ0, hr21]
    · simp [σ0, hr22]
    · intro r hr
      have h16 : r ≠ 16 := fun h => hr (Or.inl h)
      have h17 : r ≠ 17 := fun h => hr (Or.inr (Or.inl h))
      have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp [σ0, h16, h17, h25]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
    · simp [σ0]
      have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
      have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
      omega
    · simp only [σ0, write_reg, tick_reg, write_cost, tick_cost]
      simp only [show (17 : Nat) ≠ 25 by decide, show (16 : Nat) ≠ 25 by decide,
                 show (16 : Nat) ≠ 17 by decide, ↓reduceIte]
      have hc1 : 1 + len 0 ≤ U W3 := cost_const_le hlen0_W3
      have hc2 : BinOp.add.cost N 1 ≤ U W3 := cost_bin_le hlenN_W3 hlen1_W3 (by simp [BinOp.eval]; omega)
      have hc3 : BinOp.add.cost 0 1 ≤ U W3 := cost_bin_le hlen0_W3 hlen1_W3 (by simp [BinOp.eval]; exact hlen1_W3)
      have hlen_rem : (if N + 1 - 0 - 1 = 0 then 0 else len (N + 1 - 0 - 1)) ≤ W := by
        split
        · exact Nat.zero_le W
        · have : N + 1 - 0 - 1 = N := by omega
          rw [this]; exact hlenN
      have hmul_rem := Nat.mul_le_mul_right (8 * U W3) hlen_rem
      omega
  have hstep : ∀ s, Inv s → (Cond.lt 25 17).eval s = true →
      ∃ s', Exec (.seq (.bin .add 18 16 17)
                  (.seq (.bin .div 18 18 22)
                  (.seq (.bin .mul 19 18 18)
                  (.seq (.bin .mul 19 19 18)
                  (.seq (.ite (.lt 0 19) (.copy 17 18) (.copy 16 18))
                        (.bin .add 25 16 21)))))) (s.tick ((Cond.lt 25 17).cost s)) s' ∧
            Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨h0, h21, h22, hpres, hlo_lt_hi, hhi_le, hr25, hlo_cu, hhi_cu, hcost⟩
    simp only [Cond.eval, decide_eq_true_eq] at hc
    let lo := s.reg 16
    let hi := s.reg 17
    have hlt : lo + 1 < hi := by omega
    have hdec := bsearch_steps_dec hlt
    let mid := (lo + hi) / 2
    have hmid_lo : lo < mid := hdec.2.2.1
    have hmid_hi : mid < hi := hdec.2.2.2
    have hmid_le : mid ≤ N + 1 := by omega
    have hct_loop : (Cond.lt 25 17).cost s ≤ U W3 := by
      unfold Cond.cost
      exact cost_cond_le (by rw [hr25]; exact hlen_le_W3 _ (by omega)) (hlen_le_W3 _ (by omega))
    have hc_add : BinOp.add.cost lo hi ≤ U W3 :=
      cost_bin_le (hlen_le_W3 _ (by omega)) (hlen_le_W3 _ (by omega)) (by simp [BinOp.eval]; exact hlen_le_W3 _ (by omega))
    have hc_div : BinOp.div.cost (lo + hi) 2 ≤ U W3 :=
      cost_bin_le (hlen_le_W3 _ (by omega)) hlen2_W3 (by simp [BinOp.eval]; exact hlen_le_W3 _ (by omega))
    have hc_mul1 : BinOp.mul.cost mid mid ≤ U W3 :=
      cost_bin_le (hlen_le_W3 _ (by omega)) (hlen_le_W3 _ (by omega)) (by simp [BinOp.eval]; exact hlen_sq_W3 mid hmid_le)
    have hc_mul2 : BinOp.mul.cost (mid * mid) mid ≤ U W3 :=
      cost_bin_le (hlen_sq_W3 mid hmid_le) (hlen_le_W3 _ (by omega)) (by simp [BinOp.eval]; exact hlen_cu_W3 mid hmid_le)
    have hc_ite : 1 + len N + len (mid * mid * mid) ≤ U W3 :=
      cost_cond_le hlenN_W3 (hlen_cu_W3 mid hmid_le)
    have hc_copy : 1 + 2 * len mid ≤ U W3 :=
      cost_copy_le (hlen_le_W3 _ (by omega))
    have hd_pos : 0 < hi - lo - 1 := by omega
    have hrem_ne : hi - lo - 1 ≠ 0 := by omega
    let s1 := s.tick ((Cond.lt 25 17).cost s)
    let s2 := (s1.write 18 (lo + hi)).tick (BinOp.add.cost lo hi)
    let s3 := (s2.write 18 mid).tick (BinOp.div.cost (lo + hi) 2)
    let s4 := (s3.write 19 (mid * mid)).tick (BinOp.mul.cost mid mid)
    let s4b := (s4.write 19 (mid * mid * mid)).tick (BinOp.mul.cost (mid * mid) mid)
    have he1 : Exec (.bin .add 18 16 17) s1 s2 := by
      have := Exec.bin .add 18 16 17 s1; simpa [s1, s2, BinOp.eval, lo, hi] using this
    have he2 : Exec (.bin .div 18 18 22) s2 s3 := by
      have := Exec.bin .div 18 18 22 s2; simpa [s1, s2, s3, BinOp.eval, h22, mid] using this
    have he3 : Exec (.bin .mul 19 18 18) s3 s4 := by
      have := Exec.bin .mul 19 18 18 s3; simpa [s1, s2, s3, s4, BinOp.eval] using this
    have he3b : Exec (.bin .mul 19 19 18) s4 s4b := by
      have := Exec.bin .mul 19 19 18 s4; simpa [s1, s2, s3, s4, s4b, BinOp.eval] using this
    by_cases hcmp : N < mid * mid * mid
    · let s5 := ((s4b.tick ((Cond.lt 0 19).cost s4b)).write 17 mid).tick (1 + 2 * len mid)
      let s6 := (s5.write 25 (lo + 1)).tick (BinOp.add.cost lo 1)
      have he4 : Exec (.ite (.lt 0 19) (.copy 17 18) (.copy 16 18)) s4b s5 := by
        apply Exec.iteT
        · simp [s4b, s4, s3, s2, s1, Cond.eval, h0, hcmp]
        · have := Exec.copy 17 18 (s4b.tick ((Cond.lt 0 19).cost s4b))
          simpa [s5, s4b, s4, s3, s2, s1] using this
      have he5 : Exec (.bin .add 25 16 21) s5 s6 := by
        have := Exec.bin .add 25 16 21 s5
        simpa [s6, s5, s4b, s4, s3, s2, s1, BinOp.eval, h21, lo] using this
      have hc_add25 : BinOp.add.cost lo 1 ≤ U W3 :=
        cost_bin_le (hlen_le_W3 _ (by omega)) hlen1_W3 (by simp [BinOp.eval]; exact hlen_le_W3 _ (by omega))
      have hlen_drop : (if mid - lo - 1 = 0 then 0 else len (mid - lo - 1)) + 1 ≤
                       (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) := by
        simp only [hrem_ne, ↓reduceIte]
        rcases len_halving_dec hd_pos hdec.2.1 with h0' | hle
        · simp [mid, h0']; have := one_le_len (hi - lo - 1); omega
        · by_cases h0' : mid - lo - 1 = 0
          · simp [h0']; have := one_le_len (hi - lo - 1); omega
          · simp [h0']; exact hle
      refine ⟨s6, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he3b (Exec.seq he4 he5)))), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s6, s5, s4b, s4, s3, s2, s1, h0]
        · simp [s6, s5, s4b, s4, s3, s2, s1, h21]
        · simp [s6, s5, s4b, s4, s3, s2, s1, h22]
        · intro r hr
          have h17 : r ≠ 17 := fun h => hr (Or.inr (Or.inl h))
          have h18 : r ≠ 18 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
          have h19 : r ≠ 19 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          simp [s6, s5, s4b, s4, s3, s2, s1, h17, h18, h19, h25, hpres r hr]
        · simp [s6, s5, s4b, s4, s3, s2, s1, lo]; omega
        · simp [s6, s5, s4b, s4, s3, s2, s1]; omega
        · simp [s6, s5, s4b, s4, s3, s2, s1, lo]
        · have h16 : s6.reg 16 = s.reg 16 := by simp [s6, s5, s4b, s4, s3, s2, s1, lo]
          rw [h16]; exact hlo_cu
        · simp [s6, s5, s4b, s4, s3, s2, s1]; exact hcmp
        · have hite_cost : (Cond.lt 0 19).cost s4b = 1 + len N + len (mid * mid * mid) := by
            simp [Cond.cost, s4b, s4, s3, s2, s1, h0]
          have hreg16 : s6.reg 16 = lo := by simp [s6, s5, s4b, s4, s3, s2, s1, lo]
          have hreg17 : s6.reg 17 = mid := by simp [s6, s5, s4b, s4, s3, s2, s1]
          have hcost_s6 : s6.cost = s.cost + (Cond.lt 25 17).cost s + BinOp.add.cost lo hi +
              BinOp.div.cost (lo + hi) 2 + BinOp.mul.cost mid mid + BinOp.mul.cost (mid * mid) mid +
              (Cond.lt 0 19).cost s4b + (1 + 2 * len mid) + BinOp.add.cost lo 1 := by
            simp [s6, s5, s4b, s4, s3, s2, s1]
          rw [hreg16, hreg17, hcost_s6, hite_cost]
          have hcost' : s.cost + (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (8 * U W3) ≤
              σ.cost + 3 * U W3 + W * (8 * U W3) := hcost
          have hstep_drop : (if mid - lo - 1 = 0 then 0 else len (mid - lo - 1)) * (8 * U W3) + 8 * U W3 ≤
              (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (8 * U W3) := by
            have := Nat.mul_le_mul_right (8 * U W3) hlen_drop
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
      · simp [V, s6, s5, s4b, s4, s3, s2, s1, lo, hi]; omega
    · have hmid_cu : mid * mid * mid ≤ N := Nat.le_of_not_lt hcmp
      let s5 := ((s4b.tick ((Cond.lt 0 19).cost s4b)).write 16 mid).tick (1 + 2 * len mid)
      let s6 := (s5.write 25 (mid + 1)).tick (BinOp.add.cost mid 1)
      have he4 : Exec (.ite (.lt 0 19) (.copy 17 18) (.copy 16 18)) s4b s5 := by
        apply Exec.iteF
        · simp [s4b, s4, s3, s2, s1, Cond.eval, h0, hcmp]
        · have := Exec.copy 16 18 (s4b.tick ((Cond.lt 0 19).cost s4b))
          simpa [s5, s4b, s4, s3, s2, s1] using this
      have he5 : Exec (.bin .add 25 16 21) s5 s6 := by
        have := Exec.bin .add 25 16 21 s5
        simpa [s6, s5, s4b, s4, s3, s2, s1, BinOp.eval, h21] using this
      have hc_add25 : BinOp.add.cost mid 1 ≤ U W3 :=
        cost_bin_le (hlen_le_W3 _ (by omega)) hlen1_W3 (by simp [BinOp.eval]; exact hlen_le_W3 _ (by omega))
      have hlen_drop : (if hi - mid - 1 = 0 then 0 else len (hi - mid - 1)) + 1 ≤
                       (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) := by
        simp only [hrem_ne, ↓reduceIte]
        rcases len_halving_dec hd_pos hdec.1 with h0' | hle
        · simp [mid, h0']; have := one_le_len (hi - lo - 1); omega
        · by_cases h0' : hi - mid - 1 = 0
          · simp [h0']; have := one_le_len (hi - lo - 1); omega
          · simp [h0']; exact hle
      refine ⟨s6, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he3b (Exec.seq he4 he5)))), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s6, s5, s4b, s4, s3, s2, s1, h0]
        · simp [s6, s5, s4b, s4, s3, s2, s1, h21]
        · simp [s6, s5, s4b, s4, s3, s2, s1, h22]
        · intro r hr
          have h16 : r ≠ 16 := fun h => hr (Or.inl h)
          have h18 : r ≠ 18 := fun h => hr (Or.inr (Or.inr (Or.inl h)))
          have h19 : r ≠ 19 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have h25 : r ≠ 25 := fun h => hr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          simp [s6, s5, s4b, s4, s3, s2, s1, h16, h18, h19, h25, hpres r hr]
        · simp [s6, s5, s4b, s4, s3, s2, s1, hi]; omega
        · simp [s6, s5, s4b, s4, s3, s2, s1, hi]; omega
        · simp [s6, s5, s4b, s4, s3, s2, s1]
        · simp [s6, s5, s4b, s4, s3, s2, s1]; exact hmid_cu
        · have h17 : s6.reg 17 = s.reg 17 := by simp [s6, s5, s4b, s4, s3, s2, s1, hi]
          rw [h17]; exact hhi_cu
        · have hite_cost : (Cond.lt 0 19).cost s4b = 1 + len N + len (mid * mid * mid) := by
            simp [Cond.cost, s4b, s4, s3, s2, s1, h0]
          have hreg16 : s6.reg 16 = mid := by simp [s6, s5, s4b, s4, s3, s2, s1]
          have hreg17 : s6.reg 17 = hi := by simp [s6, s5, s4b, s4, s3, s2, s1, hi]
          have hcost_s6 : s6.cost = s.cost + (Cond.lt 25 17).cost s + BinOp.add.cost lo hi +
              BinOp.div.cost (lo + hi) 2 + BinOp.mul.cost mid mid + BinOp.mul.cost (mid * mid) mid +
              (Cond.lt 0 19).cost s4b + (1 + 2 * len mid) + BinOp.add.cost mid 1 := by
            simp [s6, s5, s4b, s4, s3, s2, s1]
          rw [hreg16, hreg17, hcost_s6, hite_cost]
          have hcost' : s.cost + (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (8 * U W3) ≤
              σ.cost + 3 * U W3 + W * (8 * U W3) := hcost
          have hstep_drop : (if hi - mid - 1 = 0 then 0 else len (hi - mid - 1)) * (8 * U W3) + 8 * U W3 ≤
              (if hi - lo - 1 = 0 then 0 else len (hi - lo - 1)) * (8 * U W3) := by
            have := Nat.mul_le_mul_right (8 * U W3) hlen_drop
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
      · simp [V, s6, s5, s4b, s4, s3, s2, s1, lo, hi]; omega
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.lt 25 17) _ Inv V hstep σ0 hInv0
  rcases hτ with ⟨_, _, _, hpresτ, hlo_lt_hi, hhi_le, hr25τ, hlo_cu, hhi_cu, hcostτ⟩
  simp only [Cond.eval, decide_eq_false_iff_not] at hτc
  have hhi_eq : τ.reg 17 = τ.reg 16 + 1 := by omega
  let τ' := τ.tick ((Cond.lt 25 17).cost τ)
  let σf := (τ'.write 2 (τ.reg 16)).tick (1 + 2 * len (τ.reg 16))
  have hcopy : Exec (.copy 2 16) τ' σf := by
    have := Exec.copy 2 16 τ'; simpa [σf, τ'] using this
  have hfull : Exec cbrtStmt σ σf := by
    unfold cbrtStmt
    cases hinit_exec with
    | seq ha hbc =>
      cases hbc with
      | seq hb hc => exact Exec.seq ha (Exec.seq hb (Exec.seq hc (Exec.seq hτe hcopy)))
  have hc_exit : (Cond.lt 25 17).cost τ ≤ U W3 := by
    unfold Cond.cost
    exact cost_cond_le (by rw [hr25τ]; exact hlen_le_W3 _ (by omega)) (hlen_le_W3 _ (by omega))
  have hc_copy : 1 + 2 * len (τ.reg 16) ≤ U W3 := cost_copy_le (hlen_le_W3 _ (by omega))
  refine ⟨σf, hfull, ?_, ?_, ?_, ?_⟩
  · simp [σf, hlo_cu]
  · simp [σf, ← hhi_eq, hhi_cu]
  · intro r hrne hrns; simp [σf, τ', hrne, hpresτ r hrns]
  · change σf.cost ≤ σ.cost + (8 * W + 12) * U W3
    have hcf : σf.cost = τ.cost + (Cond.lt 25 17).cost τ + (1 + 2 * len (τ.reg 16)) := by
      simp [σf, τ']
    have hmul8 : W * (8 * U W3) = 8 * W * U W3 := by ac_rfl
    have hmul12 : (8 * W + 12) * U W3 = 8 * W * U W3 + 12 * U W3 := by rw [Nat.add_mul]
    have hcostτ' : τ.cost ≤ σ.cost + 3 * U W3 + W * (8 * U W3) := Nat.le_trans (Nat.le_add_right _ _) hcostτ
    omega

-- Helper: 2-line Euclidean halving lemma (no Fibonacci needed!)
theorem mod_twice_lt {x y : Nat} (hy : 0 < y) (hyx : y ≤ x) : 2 * (x % y) < x := by
  by_cases h : 2 * y ≤ x
  · have hlt := Nat.mod_lt x hy; omega
  · have hq : x / y = 1 := by
      have hge : 1 ≤ x / y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
      have hlt2 : x / y < 2 := (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
      omega
    have hdiv := Nat.div_add_mod x y
    rw [hq, Nat.mul_one] at hdiv
    omega

theorem gcd_step_eq (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]

/-- Specification and `O(W^3)` cost bound for `gcdStmt`. -/
theorem gcdStmt_spec (aReg bReg res W : Nat) (σ : State)
    (_ha_ns : ¬ isScratch aReg) (hb_ns : ¬ isScratch bReg) (_hres_ns : ¬ isScratch res)
    (_hres20 : res ≠ 20) (hr20 : σ.reg 20 = 0)
    (hW : 2 ≤ W) (hAlen : len (σ.reg aReg) ≤ W) (hBlen : len (σ.reg bReg) ≤ W) :
    ∃ σ', Exec (gcdStmt aReg bReg res) σ σ' ∧
      σ'.reg res = Nat.gcd (σ.reg aReg) (σ.reg bReg) ∧
      (∀ r, r ≠ res → ¬ isScratch r → σ'.reg r = σ.reg r) ∧
      σ'.cost ≤ σ.cost + (8 * W + 16) * U W := by
  let A := σ.reg aReg
  let B := σ.reg bReg
  have hlen0 : len 0 ≤ W := by rw [len_zero]; omega
  -- Potential: if y = 0 then 0 else if x < y then len (x * y) + 2 else len (x * y) + 1
  let pot : Nat → Nat → Nat := fun x y =>
    if y = 0 then 0
    else if x < y then (if x = 0 then 1 else len (x * y) + 2)
    else len (x * y) + 1
  let Inv : State → Prop := fun s =>
    s.reg 20 = 0 ∧
    (∀ r, ¬ isScratch r → s.reg r = σ.reg r) ∧
    Nat.gcd (s.reg 16) (s.reg 17) = Nat.gcd A B ∧
    len (s.reg 16) ≤ W ∧ len (s.reg 17) ≤ W ∧
    s.cost + pot (s.reg 16) (s.reg 17) * (4 * U W) ≤ σ.cost + 2 * U W + (2 * W + 2) * (4 * U W)
  let V : State → Nat := fun s => pot (s.reg 16) (s.reg 17)
  let σ0 := (((σ.write 16 A).tick (1 + 2 * len A)).write 17 B).tick (1 + 2 * len B)
  have hb16 : bReg ≠ 16 := fun h => hb_ns (Or.inl h)
  have hinit_exec : Exec (.seq (.copy 16 aReg) (.copy 17 bReg)) σ σ0 := by
    have h1 : Exec (.copy 16 aReg) σ ((σ.write 16 A).tick (1 + 2 * len A)) := Exec.copy 16 aReg σ
    have h2 : Exec (.copy 17 bReg) ((σ.write 16 A).tick (1 + 2 * len A)) σ0 := by
      have := Exec.copy 17 bReg ((σ.write 16 A).tick (1 + 2 * len A))
      simpa [σ0, hb16, B] using this
    exact Exec.seq h1 h2
  have hInv0 : Inv σ0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σ0, hr20]
    · intro r hr
      have h16 : r ≠ 16 := fun h => hr (Or.inl h)
      have h17 : r ≠ 17 := fun h => hr (Or.inr (Or.inl h))
      simp [σ0, h16, h17]
    · simp [σ0]
    · simp [σ0]; exact hAlen
    · simp [σ0]; exact hBlen
    · simp only [σ0, write_reg, tick_reg, write_cost, tick_cost]
      simp only [show (16 : Nat) ≠ 17 by decide, ↓reduceIte]
      have hc1 : 1 + 2 * len A ≤ U W := cost_copy_le hAlen
      have hc2 : 1 + 2 * len B ≤ U W := cost_copy_le hBlen
      have hAlen' : len A ≤ W := hAlen
      have hBlen' : len B ≤ W := hBlen
      have hpot0 : pot A B ≤ 2 * W + 2 := by
        dsimp only [pot]
        have hmul : len (A * B) ≤ len A + len B := len_mul_le A B
        split
        · omega
        · split
          · split <;> omega
          · omega
      have hmul_p := Nat.mul_le_mul_right (4 * U W) hpot0
      omega
  have hstep : ∀ s, Inv s → (Cond.lt 20 17).eval s = true →
      ∃ s', Exec (.seq (.bin .mod 18 16 17) (.seq (.copy 16 17) (.copy 17 18)))
              (s.tick ((Cond.lt 20 17).cost s)) s' ∧ Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨h20, hpres, hgcd, hlx, hly, hcost⟩
    simp only [Cond.eval, decide_eq_true_eq, h20] at hc
    let x := s.reg 16
    let y := s.reg 17
    have hy0 : 0 < y := hc
    have hyne : y ≠ 0 := by omega
    let r := x % y
    have hrlty : r < y := Nat.mod_lt x hy0
    have hlr : len r ≤ W := Nat.le_trans (len_mono (by omega : r ≤ y)) hly
    let s1 := s.tick ((Cond.lt 20 17).cost s)
    let s2 := (s1.write 18 r).tick (BinOp.mod.cost x y)
    let s3 := (s2.write 16 y).tick (1 + 2 * len y)
    let s4 := (s3.write 17 r).tick (1 + 2 * len r)
    have he1 : Exec (.bin .mod 18 16 17) s1 s2 := by
      have := Exec.bin .mod 18 16 17 s1; simpa [s1, s2, BinOp.eval, x, y, r] using this
    have he2 : Exec (.copy 16 17) s2 s3 := by
      have := Exec.copy 16 17 s2; simpa [s1, s2, s3, y] using this
    have he3 : Exec (.copy 17 18) s3 s4 := by
      have := Exec.copy 17 18 s3; simpa [s1, s2, s3, s4] using this
    have hc_t : (Cond.lt 20 17).cost s ≤ U W := by
      simp only [Cond.cost, h20]; exact cost_cond_le hlen0 hly
    have hc_mod : BinOp.mod.cost x y ≤ U W :=
      cost_bin_le hlx hly (by simp [BinOp.eval]; exact hlr)
    have hc_c1 : 1 + 2 * len y ≤ U W := cost_copy_le hly
    have hc_c2 : 1 + 2 * len r ≤ U W := cost_copy_le hlr
    have hpot_drop : pot y r + 1 ≤ pot x y := by
      dsimp only [pot]
      simp only [hyne, ↓reduceIte]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]
        split
        · split <;> omega
        · omega
      · simp only [hr0, ↓reduceIte]
        have hnot_yltr : ¬ (y < r) := by omega
        simp only [hnot_yltr, ↓reduceIte]
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceIte]
          have hr_eq : r = x := Nat.mod_eq_of_lt hxy
          have hxne : x ≠ 0 := by omega
          simp only [hxne, ↓reduceIte]
          have hcomm : y * r = x * y := by rw [hr_eq, Nat.mul_comm]
          rw [hcomm]
        · simp only [hxy, ↓reduceIte]
          have hyx : y ≤ x := by omega
          have h2r : 2 * r < x := mod_twice_lt hy0 hyx
          have h2yr : 2 * (y * r) ≤ x * y := by
            have h1 : (2 * r) * y ≤ x * y := Nat.mul_le_mul_right y (by omega)
            have h2 : 2 * (y * r) = (2 * r) * y := by ac_rfl
            omega
          have hxy_pos : 0 < x * y := Nat.mul_pos (by omega) hy0
          rcases len_halving_dec hxy_pos h2yr with hyr0 | hlen_lt
          · exfalso; have := Nat.mul_pos hy0 (by omega : 0 < r); omega
          · omega
    refine ⟨s4, Exec.seq he1 (Exec.seq he2 he3), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s4, s3, s2, s1, h20]
      · intro k hk
        have h16 : k ≠ 16 := fun h => hk (Or.inl h)
        have h17 : k ≠ 17 := fun h => hk (Or.inr (Or.inl h))
        have h18 : k ≠ 18 := fun h => hk (Or.inr (Or.inr (Or.inl h)))
        simp [s4, s3, s2, s1, h16, h17, h18, hpres k hk]
      · simp [s4, s3, s2, s1, r, x, y, gcd_step_eq, hgcd]
      · simp [s4, s3, s2, s1, y]; exact hly
      · simp [s4, s3, s2, s1]; exact hlr
      · have hr16 : s4.reg 16 = y := by simp [s4, s3, s2, s1, y]
        have hr17 : s4.reg 17 = r := by simp [s4, s3, s2, s1]
        have hcs4 : s4.cost = s.cost + (Cond.lt 20 17).cost s + BinOp.mod.cost x y +
            (1 + 2 * len y) + (1 + 2 * len r) := by simp [s4, s3, s2, s1]
        rw [hr16, hr17, hcs4]
        have hcost' : s.cost + pot x y * (4 * U W) ≤ σ.cost + 2 * U W + (2 * W + 2) * (4 * U W) := hcost
        have hmul_drop : pot y r * (4 * U W) + 4 * U W ≤ pot x y * (4 * U W) := by
          have := Nat.mul_le_mul_right (4 * U W) hpot_drop
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
    · simp only [V]
      have hr16 : s4.reg 16 = y := by simp [s4, s3, s2, s1, y]
      have hr17 : s4.reg 17 = r := by simp [s4, s3, s2, s1]
      rw [hr16, hr17]
      have : pot x y = pot (s.reg 16) (s.reg 17) := rfl
      omega
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.lt 20 17) _ Inv V hstep σ0 hInv0
  rcases hτ with ⟨h20τ, hpresτ, hgcdτ, hlxτ, hlyτ, hcostτ⟩
  simp only [Cond.eval, decide_eq_false_iff_not, h20τ] at hτc
  have hy0 : τ.reg 17 = 0 := by omega
  have hx_gcd : τ.reg 16 = Nat.gcd A B := by
    rw [hy0, Nat.gcd_zero_right] at hgcdτ; exact hgcdτ
  let τ' := τ.tick ((Cond.lt 20 17).cost τ)
  let σf := (τ'.write res (τ.reg 16)).tick (1 + 2 * len (τ.reg 16))
  have hcopy : Exec (.copy res 16) τ' σf := by
    have := Exec.copy res 16 τ'; simpa [σf, τ'] using this
  have hfull : Exec (gcdStmt aReg bReg res) σ σf := by
    unfold gcdStmt
    cases hinit_exec with
    | seq ha hb => exact Exec.seq ha (Exec.seq hb (Exec.seq hτe hcopy))
  have hc_exit : (Cond.lt 20 17).cost τ ≤ U W := by
    simp only [Cond.cost, h20τ]; exact cost_cond_le hlen0 hlyτ
  have hc_copy : 1 + 2 * len (τ.reg 16) ≤ U W := cost_copy_le hlxτ
  refine ⟨σf, hfull, ?_, ?_, ?_⟩
  · simp [σf, hx_gcd, A, B]
  · intro r hrne hrns; simp [σf, τ', hrne, hpresτ r hrns]
  · have hcf : σf.cost = τ.cost + (Cond.lt 20 17).cost τ + (1 + 2 * len (τ.reg 16)) := by
      simp [σf, τ']
    have hcostτ' : τ.cost ≤ σ.cost + 2 * U W + (2 * W + 2) * (4 * U W) :=
      Nat.le_trans (Nat.le_add_right _ _) hcostτ
    have hmul : (2 * W + 2) * (4 * U W) = (8 * W + 8) * U W := by
      rw [Nat.add_mul, Nat.add_mul]; ac_rfl
    have hmul16 : (8 * W + 16) * U W = (8 * W + 8) * U W + 8 * U W := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    omega

-- ============================================================================
-- 4. Phase 1 (`trialDivStmt`) & Phase 2 (`lehmanInnerStmt`, `lehmanOuterStmt`)
-- ============================================================================

/-- Fixed constant registers preserved throughout the entire run. -/
def FixedRegs (N : Nat) (σ : State) : Prop :=
  σ.reg 0 = N ∧ σ.reg 20 = 0 ∧ σ.reg 21 = 1 ∧ σ.reg 22 = 2 ∧ σ.reg 23 = 4 ∧ σ.reg 24 = 16

def setupStmt : Stmt :=
  .seq (.const 20 0)
  (.seq (.const 21 1)
  (.seq (.const 22 2)
  (.seq (.const 23 4)
  (.seq (.const 24 16)
        (.const 1 0)))))

/-- Phase 1: trial division for `d = 2 .. max 2 B`. Sets `reg 1 := d` if proper divisor found,
    else leaves `reg 1 = 0`. -/
def trialDivStmt : Stmt :=
  .seq (.copy 3 2)
  (.seq (.ite (.lt 3 22) (.copy 3 22) .skip)
  (.seq (.const 4 2)
  (.seq (.const 5 1)
  (.loop (.eq 5 21)
    (.ite (.lt 3 4) (.const 5 0)
      (.ite (.lt 4 0)
        (.seq (.bin .mod 29 0 4)
          (.ite (.eq 29 20)
            (.seq (.copy 1 4) (.const 5 0))
            (.bin .add 4 4 21)))
        (.const 5 0)))))))

/-- Phase 2 inner loop for fixed `k` (reg 6), `fourKN = 4*k*N` (reg 7), `a0` (reg 8), `delta` (reg 9).
    Tests `t = 0 .. delta`; if factor found, sets `reg 1 := g`, `reg 5 := 0`, `reg 11 := 0`. -/
def lehmanInnerBody : Stmt :=
  .ite (.lt 9 10) (.const 11 0)
    (.seq (.bin .add 12 8 10)
    (.seq (.bin .mul 29 12 12)
    (.seq (.bin .sub 13 29 7)
    (.seq (isqrtStmt 13 14)
    (.seq (.bin .mul 29 14 14)
    (.ite (.eq 29 13)
      (.seq (.bin .add 27 12 14)
      (.seq (gcdStmt 27 0 15)
      (.ite (.lt 21 15)
        (.ite (.lt 15 0)
          (.seq (.copy 1 15) (.seq (.const 11 0) (.const 5 0)))
          (.bin .add 10 10 21))
        (.bin .add 10 10 21))))
      (.bin .add 10 10 21)))))))

def lehmanInnerStmt : Stmt :=
  .seq (.const 10 0)
  (.seq (.const 11 1)
        (.loop (.eq 11 21) lehmanInnerBody))

/-- Phase 2 outer loop for `k = 1 .. B` (only entered when `reg 1 = 0`).
    If no proper factor is found by `k = B`, sets `reg 1 := N`. -/
def lehmanOuterBody : Stmt :=
  .ite (.lt 2 6)
    (.seq (.copy 1 0) (.const 5 0))
    (.seq (.bin .mul 7 23 6)
    (.seq (.bin .mul 7 7 0)
    (.seq (isqrtStmt 7 8)
    (.seq (.bin .mul 29 8 8)
    (.seq (.ite (.lt 29 7) (.bin .add 8 8 21) .skip)
    (.seq (.bin .mul 28 24 6)
    (.seq (.bin .mul 28 28 2)
    (.seq (.bin .mul 28 28 2)
    (.seq (.bin .div 26 0 28)
    (.seq (isqrtStmt 26 9)
    (.seq lehmanInnerStmt
          (.ite (.eq 5 21) (.bin .add 6 6 21) .skip))))))))))))

def lehmanPhaseStmt : Stmt :=
  .ite (.eq 1 20)
    (.seq (.const 6 1)
    (.seq (.const 5 1)
          (.loop (.eq 5 21) lehmanOuterBody)))
    .skip

def algo : Stmt :=
  .seq setupStmt
  (.seq cbrtStmt
  (.seq trialDivStmt
        lehmanPhaseStmt))

-- ============================================================================
-- 4b. `trialDivStmt` Spec & Cost Proof
-- ============================================================================

theorem trialDivStmt_spec (N B : Nat) (σ : State)
    (hN2 : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (hfix : FixedRegs N σ) (hr1 : σ.reg 1 = 0) (hr2 : σ.reg 2 = B) :
    let W := len N + 2
    ∃ σ', Exec trialDivStmt σ σ' ∧
      FixedRegs N σ' ∧ σ'.reg 2 = B ∧
      (σ'.reg 1 ≠ 0 → 1 < σ'.reg 1 ∧ σ'.reg 1 < N ∧ σ'.reg 1 ∣ N) ∧
      (σ'.reg 1 = 0 → ∀ x, 2 ≤ x → x ≤ max 2 B → x < N → ¬ x ∣ N) ∧
      σ'.cost ≤ σ.cost + (B + 3) * (8 * U W) := by
  intro W
  have hlenN : len N ≤ W := by simp only [W]; omega
  have hlen0 : len 0 ≤ W := by rw [len_zero]; have := one_le_len N; simp only [W]; omega
  have hlen1 : len 1 ≤ W := by rw [len_one]; have := one_le_len N; simp only [W]; omega
  have hlen2 : len 2 ≤ W := by rw [len_two]; have := two_le_len hN2; simp only [W]; omega
  have hlen_le : ∀ v, v ≤ N + 1 → len v ≤ W := by
    intro v hv
    have h1 := len_mono hv
    have h2 := len_add_one_le N
    simp only [W]; omega
  let lim := max 2 B
  have hlim_le : lim ≤ N := by simp only [lim]; omega
  have hlim2 : 2 ≤ lim := by simp only [lim]; omega
  -- Init: copy 3 2; ite (lt 3 22) (copy 3 22) skip; const 4 2; const 5 1
  have hinit : ∃ σ0, Exec (.seq (.copy 3 2) (.seq (.ite (.lt 3 22) (.copy 3 22) .skip)
      (.seq (.const 4 2) (.const 5 1)))) σ σ0 ∧
      FixedRegs N σ0 ∧ σ0.reg 1 = 0 ∧ σ0.reg 2 = B ∧ σ0.reg 3 = lim ∧
      σ0.reg 4 = 2 ∧ σ0.reg 5 = 1 ∧ σ0.cost ≤ σ.cost + 5 * U W := by
    rcases hfix with ⟨h0, h20, h21, h22, h23, h24⟩
    let s1 := (σ.write 3 B).tick (1 + 2 * len B)
    have he1 : Exec (.copy 3 2) σ s1 := by
      have := Exec.copy 3 2 σ; simpa [s1, hr2] using this
    have hc1 : 1 + 2 * len B ≤ U W := cost_copy_le (hlen_le B (by omega))
    by_cases hB2 : B < 2
    · have hlim_eq : lim = 2 := by simp only [lim]; omega
      let s2 := ((s1.tick ((Cond.lt 3 22).cost s1)).write 3 2).tick (1 + 2 * len 2)
      let s3 := (s2.write 4 2).tick (1 + len 2)
      let s4 := (s3.write 5 1).tick (1 + len 1)
      have he2 : Exec (.ite (.lt 3 22) (.copy 3 22) .skip) s1 s2 := by
        apply Exec.iteT
        · simp [s1, Cond.eval, h22, hB2]
        · have := Exec.copy 3 22 (s1.tick ((Cond.lt 3 22).cost s1))
          simpa [s2, s1, h22] using this
      have he3 : Exec (.const 4 2) s2 s3 := Exec.const 4 2 s2
      have he4 : Exec (.const 5 1) s3 s4 := Exec.const 5 1 s3
      have hc_t : (Cond.lt 3 22).cost s1 ≤ U W := by
        simp only [Cond.cost, s1, tick_reg, write_reg, show (22 : Nat) ≠ 3 by decide, ↓reduceIte, h22]
        exact cost_cond_le (hlen_le B (by omega)) hlen2
      have hc_c : 1 + 2 * len 2 ≤ U W := cost_copy_le hlen2
      have hc_k1 : 1 + len 2 ≤ U W := cost_const_le hlen2
      have hc_k2 : 1 + len 1 ≤ U W := cost_const_le hlen1
      refine ⟨s4, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 he4)),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s4, s3, s2, s1, h0]
      · simp [s4, s3, s2, s1, h20]
      · simp [s4, s3, s2, s1, h21]
      · simp [s4, s3, s2, s1, h22]
      · simp [s4, s3, s2, s1, h23]
      · simp [s4, s3, s2, s1, h24]
      · simp [s4, s3, s2, s1, hr1]
      · simp [s4, s3, s2, s1, hr2]
      · simp [s4, s3, s2, s1, hlim_eq]
      · simp [s4, s3, s2, s1]
      · simp [s4, s3, s2, s1]
      · have hcs4 : s4.cost = σ.cost + (1 + 2 * len B) + (Cond.lt 3 22).cost s1 +
            (1 + 2 * len 2) + (1 + len 2) + (1 + len 1) := by simp [s4, s3, s2, s1]
        omega
    · have hlim_eq : lim = B := by simp only [lim]; omega
      let s2 := (s1.tick ((Cond.lt 3 22).cost s1)).tick 1
      let s3 := (s2.write 4 2).tick (1 + len 2)
      let s4 := (s3.write 5 1).tick (1 + len 1)
      have he2 : Exec (.ite (.lt 3 22) (.copy 3 22) .skip) s1 s2 := by
        apply Exec.iteF
        · simp [s1, Cond.eval, h22, hB2]
        · exact Exec.skip _
      have he3 : Exec (.const 4 2) s2 s3 := Exec.const 4 2 s2
      have he4 : Exec (.const 5 1) s3 s4 := Exec.const 5 1 s3
      have hc_t : (Cond.lt 3 22).cost s1 ≤ U W := by
        simp only [Cond.cost, s1, tick_reg, write_reg, show (22 : Nat) ≠ 3 by decide, ↓reduceIte, h22]
        exact cost_cond_le (hlen_le B (by omega)) hlen2
      have hc_sk : 1 ≤ U W := by unfold U; omega
      have hc_k1 : 1 + len 2 ≤ U W := cost_const_le hlen2
      have hc_k2 : 1 + len 1 ≤ U W := cost_const_le hlen1
      refine ⟨s4, Exec.seq he1 (Exec.seq he2 (Exec.seq he3 he4)),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s4, s3, s2, s1, h0]
      · simp [s4, s3, s2, s1, h20]
      · simp [s4, s3, s2, s1, h21]
      · simp [s4, s3, s2, s1, h22]
      · simp [s4, s3, s2, s1, h23]
      · simp [s4, s3, s2, s1, h24]
      · simp [s4, s3, s2, s1, hr1]
      · simp [s4, s3, s2, s1, hr2]
      · simp [s4, s3, s2, s1, hlim_eq]
      · simp [s4, s3, s2, s1]
      · simp [s4, s3, s2, s1]
      · have hcs4 : s4.cost = σ.cost + (1 + 2 * len B) + (Cond.lt 3 22).cost s1 +
            1 + (1 + len 2) + (1 + len 1) := by simp [s4, s3, s2, s1]
        omega
  obtain ⟨σ0, hinit_exec, hfix0, hr1_0, hr2_0, hr3_0, hr4_0, hr5_0, hcost0⟩ := hinit
  -- Loop invariant
  let Inv : State → Prop := fun s =>
    FixedRegs N s ∧ s.reg 2 = B ∧ s.reg 3 = lim ∧
    2 ≤ s.reg 4 ∧ s.reg 4 ≤ lim + 1 ∧
    (s.reg 5 = 1 ∨ s.reg 5 = 0) ∧
    (s.reg 5 = 1 → s.reg 1 = 0 ∧ ∀ x, 2 ≤ x → x < s.reg 4 → x < N → ¬ x ∣ N) ∧
    (s.reg 5 = 0 →
      (s.reg 1 ≠ 0 → 1 < s.reg 1 ∧ s.reg 1 < N ∧ s.reg 1 ∣ N) ∧
      (s.reg 1 = 0 → ∀ x, 2 ≤ x → x ≤ lim → x < N → ¬ x ∣ N)) ∧
    s.cost + (lim + 1 - s.reg 4 + s.reg 5) * (8 * U W) ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W)
  let V : State → Nat := fun s => (lim + 1 - s.reg 4) + s.reg 5
  have hInv0 : Inv σ0 := by
    refine ⟨hfix0, hr2_0, hr3_0, by omega, by omega, Or.inl hr5_0, ?_, ?_, ?_⟩
    · intro _; refine ⟨hr1_0, fun x hx2 hxlt _ _ => by omega⟩
    · intro h0; omega
    · rw [hr4_0, hr5_0]
      have hle : lim + 1 - 2 + 1 ≤ lim + 1 := by omega
      have hmul := Nat.mul_le_mul_right (8 * U W) hle
      omega
  have hstep : ∀ s, Inv s → (Cond.eq 5 21).eval s = true →
      ∃ s', Exec (.ite (.lt 3 4) (.const 5 0)
                  (.ite (.lt 4 0)
                    (.seq (.bin .mod 29 0 4)
                      (.ite (.eq 29 20)
                        (.seq (.copy 1 4) (.const 5 0))
                        (.bin .add 4 4 21)))
                    (.const 5 0))) (s.tick ((Cond.eq 5 21).cost s)) s' ∧ Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨hfixs, hr2s, hr3s, hd2, hdle, hgo01, hgo1, _, hcosts⟩
    rcases hfixs with ⟨h0, h20, h21, h22, h23, h24⟩
    have hgo : s.reg 5 = 1 := by
      simp only [Cond.eval, decide_eq_true_eq, h21] at hc; exact hc
    obtain ⟨hr1s, hnodiv⟩ := hgo1 hgo
    let d := s.reg 4
    have hc_loop : (Cond.eq 5 21).cost s ≤ U W := by
      simp only [Cond.cost, hgo, h21]; exact cost_cond_le hlen1 hlen1
    let s1 := s.tick ((Cond.eq 5 21).cost s)
    have hc_c1 : (Cond.lt 3 4).cost s1 ≤ U W := by
      simp only [Cond.cost, s1, tick_reg, hr3s]
      exact cost_cond_le (hlen_le lim (by omega)) (hlen_le d (by omega))
    by_cases hlimd : lim < d
    · -- Exhausted 2..lim
      let s2 := ((s1.tick ((Cond.lt 3 4).cost s1)).write 5 0).tick (1 + len 0)
      have hc_k : 1 + len 0 ≤ U W := cost_const_le hlen0
      refine ⟨s2, Exec.iteT (by simp [Cond.eval, hr3s, d, hlimd]) (Exec.const 5 0 _), ?_, ?_⟩
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_⟩
        · simp [s2, s1, h0]
        · simp [s2, s1, h20]
        · simp [s2, s1, h21]
        · simp [s2, s1, h22]
        · simp [s2, s1, h23]
        · simp [s2, s1, h24]
        · simp [s2, s1, hr2s]
        · simp [s2, s1, hr3s]
        · simp [s2, s1]; omega
        · simp [s2, s1]; omega
        · simp [s2, s1]
        · intro h; simp [s2, s1] at h
        · intro _
          refine ⟨fun hne => by simp [s2, s1, hr1s] at hne, fun _ x hx2 hxlim hxN => hnodiv x hx2 (by omega) hxN⟩
        · have hr4 : s2.reg 4 = d := by simp [s2, s1, d]
          have hr5 : s2.reg 5 = 0 := by simp [s2, s1]
          have hcs2 : s2.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 3 4).cost s1 + (1 + len 0) := by
            simp [s2, s1]
          rw [hr4, hr5, hcs2]
          have hcosts' : s.cost + (lim + 1 - d + 1) * (8 * U W) ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W) := by
            simpa [d, hgo] using hcosts
          have hmul : (lim + 1 - d + 1) * (8 * U W) = (lim + 1 - d + 0) * (8 * U W) + 8 * U W := by
            simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
          omega
      · simp only [V]
        have hr4 : s2.reg 4 = d := by simp [s2, s1, d]
        have hr5 : s2.reg 5 = 0 := by simp [s2, s1]
        rw [hr4, hr5, hgo]; change lim + 1 - d + 0 < lim + 1 - d + 1; omega
    · -- d ≤ lim
      let s2 := s1.tick ((Cond.lt 3 4).cost s1)
      have hc_c2 : (Cond.lt 4 0).cost s2 ≤ U W := by
        simp only [Cond.cost, s2, s1, tick_reg, h0]
        exact cost_cond_le (hlen_le d (by omega)) hlenN
      by_cases hdN : d < N
      · -- d < N: compute N % d
        let s3 := ((s2.tick ((Cond.lt 4 0).cost s2)).write 29 (N % d)).tick (BinOp.mod.cost N d)
        have he_mod : Exec (.bin .mod 29 0 4) (s2.tick ((Cond.lt 4 0).cost s2)) s3 := by
          have := Exec.bin .mod 29 0 4 (s2.tick ((Cond.lt 4 0).cost s2))
          simpa [s3, s2, s1, BinOp.eval, h0, d] using this
        have hrem_le : N % d ≤ N := Nat.mod_le N d
        have hc_mod : BinOp.mod.cost N d ≤ U W :=
          cost_bin_le hlenN (hlen_le d (by omega)) (by simp [BinOp.eval]; exact hlen_le _ (by omega))
        have hc_c3 : (Cond.eq 29 20).cost s3 ≤ U W := by
          simp only [Cond.cost, s3, s2, s1, tick_reg, write_reg, show (20 : Nat) ≠ 29 by decide, ↓reduceIte, h20]
          exact cost_cond_le (hlen_le _ (by omega)) hlen0
        by_cases hdiv : N % d = 0
        · -- Found proper divisor d!
          let s4 := (((s3.tick ((Cond.eq 29 20).cost s3)).write 1 d).tick (1 + 2 * len d)).write 5 0 |>.tick (1 + len 0)
          have he_hit : Exec (.ite (.eq 29 20) (.seq (.copy 1 4) (.const 5 0)) (.bin .add 4 4 21)) s3 s4 := by
            apply Exec.iteT
            · simp [s3, s2, s1, Cond.eval, h20, hdiv]
            · apply Exec.seq
              · have := Exec.copy 1 4 (s3.tick ((Cond.eq 29 20).cost s3))
                simpa [s3, s2, s1, d] using this
              · exact Exec.const 5 0 _
          have hc_cp : 1 + 2 * len d ≤ U W := cost_copy_le (hlen_le d (by omega))
          have hc_k0 : 1 + len 0 ≤ U W := cost_const_le hlen0
          refine ⟨s4, Exec.iteF (by simp [Cond.eval, hr3s, d, hlimd])
            (Exec.iteT (by simp [Cond.eval, h0, d, hdN]) (Exec.seq he_mod he_hit)), ?_, ?_⟩
          · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_⟩
            · simp [s4, s3, s2, s1, h0]
            · simp [s4, s3, s2, s1, h20]
            · simp [s4, s3, s2, s1, h21]
            · simp [s4, s3, s2, s1, h22]
            · simp [s4, s3, s2, s1, h23]
            · simp [s4, s3, s2, s1, h24]
            · simp [s4, s3, s2, s1, hr2s]
            · simp [s4, s3, s2, s1, hr3s]
            · simp [s4, s3, s2, s1]; omega
            · simp [s4, s3, s2, s1]; omega
            · simp [s4, s3, s2, s1]
            · intro h; simp [s4, s3, s2, s1] at h
            · intro _
              refine ⟨fun _ => ?_, fun hz => by simp [s4, s3, s2, s1] at hz; omega⟩
              have hr1' : s4.reg 1 = d := by simp [s4, s3, s2, s1]
              rw [hr1']; exact ⟨by omega, hdN, Nat.dvd_of_mod_eq_zero hdiv⟩
            · have hr4 : s4.reg 4 = d := by simp [s4, s3, s2, s1, d]
              have hr5 : s4.reg 5 = 0 := by simp [s4, s3, s2, s1]
              have hcs4 : s4.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 3 4).cost s1 +
                  (Cond.lt 4 0).cost s2 + BinOp.mod.cost N d + (Cond.eq 29 20).cost s3 +
                  (1 + 2 * len d) + (1 + len 0) := by simp [s4, s3, s2, s1]
              rw [hr4, hr5, hcs4]
              have hcosts' : s.cost + (lim + 1 - d + 1) * (8 * U W) ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W) := by
                simpa [d, hgo] using hcosts
              have hmul : (lim + 1 - d + 1) * (8 * U W) = (lim + 1 - d + 0) * (8 * U W) + 8 * U W := by
                simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
              omega
          · simp only [V]
            have hr4 : s4.reg 4 = d := by simp [s4, s3, s2, s1, d]
            have hr5 : s4.reg 5 = 0 := by simp [s4, s3, s2, s1]
            rw [hr4, hr5, hgo]; change lim + 1 - d + 0 < lim + 1 - d + 1; omega
        · -- Not divisible: d := d + 1
          let s4 := ((s3.tick ((Cond.eq 29 20).cost s3)).write 4 (d + 1)).tick (BinOp.add.cost d 1)
          have he_miss : Exec (.ite (.eq 29 20) (.seq (.copy 1 4) (.const 5 0)) (.bin .add 4 4 21)) s3 s4 := by
            apply Exec.iteF
            · simp [s3, s2, s1, Cond.eval, h20, hdiv]
            · have := Exec.bin .add 4 4 21 (s3.tick ((Cond.eq 29 20).cost s3))
              simpa [s4, s3, s2, s1, BinOp.eval, h21, d] using this
          have hc_add : BinOp.add.cost d 1 ≤ U W :=
            cost_bin_le (hlen_le d (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le (d + 1) (by omega))
          refine ⟨s4, Exec.iteF (by simp [Cond.eval, hr3s, d, hlimd])
            (Exec.iteT (by simp [Cond.eval, h0, d, hdN]) (Exec.seq he_mod he_miss)), ?_, ?_⟩
          · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, Or.inl ?_, ?_, ?_, ?_⟩
            · simp [s4, s3, s2, s1, h0]
            · simp [s4, s3, s2, s1, h20]
            · simp [s4, s3, s2, s1, h21]
            · simp [s4, s3, s2, s1, h22]
            · simp [s4, s3, s2, s1, h23]
            · simp [s4, s3, s2, s1, h24]
            · simp [s4, s3, s2, s1, hr2s]
            · simp [s4, s3, s2, s1, hr3s]
            · simp [s4, s3, s2, s1]; omega
            · simp [s4, s3, s2, s1]; omega
            · simp [s4, s3, s2, s1, hgo]
            · intro _
              refine ⟨by simp [s4, s3, s2, s1, hr1s], fun x hx2 hxlt hxN hxdvd => ?_⟩
              simp [s4, s3, s2, s1] at hxlt
              by_cases hxe : x = d
              · subst hxe; exact hdiv (Nat.mod_eq_zero_of_dvd hxdvd)
              · exact hnodiv x hx2 (by omega) hxN hxdvd
            · intro h; simp [s4, s3, s2, s1, hgo] at h
            · have hr4 : s4.reg 4 = d + 1 := by simp [s4, s3, s2, s1]
              have hr5 : s4.reg 5 = 1 := by simp [s4, s3, s2, s1, hgo]
              have hcs4 : s4.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 3 4).cost s1 +
                  (Cond.lt 4 0).cost s2 + BinOp.mod.cost N d + (Cond.eq 29 20).cost s3 +
                  BinOp.add.cost d 1 := by simp [s4, s3, s2, s1]
              rw [hr4, hr5, hcs4]
              have hcosts' : s.cost + (lim + 1 - d + 1) * (8 * U W) ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W) := by
                simpa [d, hgo] using hcosts
              have hsub : lim + 1 - d + 1 = (lim + 1 - (d + 1) + 1) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul] at hcosts'
              omega
          · simp only [V]
            have hr4 : s4.reg 4 = d + 1 := by simp [s4, s3, s2, s1]
            have hr5 : s4.reg 5 = 1 := by simp [s4, s3, s2, s1, hgo]
            rw [hr4, hr5, hgo]; change lim + 1 - (d + 1) + 1 < lim + 1 - d + 1; omega
      · -- N ≤ d: exhausted all x < N!
        let s3 := ((s2.tick ((Cond.lt 4 0).cost s2)).write 5 0).tick (1 + len 0)
        have hc_k0 : 1 + len 0 ≤ U W := cost_const_le hlen0
        refine ⟨s3, Exec.iteF (by simp [Cond.eval, hr3s, d, hlimd])
          (Exec.iteF (by simp [Cond.eval, h0, d, hdN]) (Exec.const 5 0 _)), ?_, ?_⟩
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, Or.inr ?_, ?_, ?_, ?_⟩
          · simp [s3, s2, s1, h0]
          · simp [s3, s2, s1, h20]
          · simp [s3, s2, s1, h21]
          · simp [s3, s2, s1, h22]
          · simp [s3, s2, s1, h23]
          · simp [s3, s2, s1, h24]
          · simp [s3, s2, s1, hr2s]
          · simp [s3, s2, s1, hr3s]
          · simp [s3, s2, s1]; omega
          · simp [s3, s2, s1]; omega
          · simp [s3, s2, s1]
          · intro h; simp [s3, s2, s1] at h
          · intro _
            refine ⟨fun hne => by simp [s3, s2, s1, hr1s] at hne, fun _ x hx2 _ hxN => hnodiv x hx2 (by omega) hxN⟩
          · have hr4 : s3.reg 4 = d := by simp [s3, s2, s1, d]
            have hr5 : s3.reg 5 = 0 := by simp [s3, s2, s1]
            have hcs3 : s3.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 3 4).cost s1 +
                (Cond.lt 4 0).cost s2 + (1 + len 0) := by simp [s3, s2, s1]
            rw [hr4, hr5, hcs3]
            have hcosts' : s.cost + (lim + 1 - d + 1) * (8 * U W) ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W) := by
              simpa [d, hgo] using hcosts
            have hmul : (lim + 1 - d + 1) * (8 * U W) = (lim + 1 - d + 0) * (8 * U W) + 8 * U W := by
              simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
            omega
        · simp only [V]
          have hr4 : s3.reg 4 = d := by simp [s3, s2, s1, d]
          have hr5 : s3.reg 5 = 0 := by simp [s3, s2, s1]
          rw [hr4, hr5, hgo]; change lim + 1 - d + 0 < lim + 1 - d + 1; omega
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.eq 5 21) _ Inv V hstep σ0 hInv0
  rcases hτ with ⟨hfixτ, hr2τ, _, _, _, hgo01, _, hgo0, hcostτ⟩
  have hgo_zero : τ.reg 5 = 0 := by
    rcases hgo01 with h1 | h0
    · exfalso; simp [Cond.eval, h1, hfixτ.2.2.1] at hτc
    · exact h0
  obtain ⟨hpos_ok, hzero_ok⟩ := hgo0 hgo_zero
  let σf := τ.tick ((Cond.eq 5 21).cost τ)
  have hfull : Exec trialDivStmt σ σf := by
    unfold trialDivStmt
    cases hinit_exec with
    | seq ha hbc =>
      cases hbc with
      | seq hb hcd =>
        cases hcd with
        | seq hc hd => exact Exec.seq ha (Exec.seq hb (Exec.seq hc (Exec.seq hd hτe)))
  have hc_exit : (Cond.eq 5 21).cost τ ≤ U W := by
    simp only [Cond.cost, hgo_zero, hfixτ.2.2.1]; exact cost_cond_le hlen0 hlen1
  refine ⟨σf, hfull, hfixτ, hr2τ, hpos_ok, hzero_ok, ?_⟩
  have hcf : σf.cost = τ.cost + (Cond.eq 5 21).cost τ := rfl
  have hcostτ' : τ.cost ≤ σ.cost + 5 * U W + (lim + 1) * (8 * U W) :=
    Nat.le_trans (Nat.le_add_right _ _) hcostτ
  have hlimB : lim + 1 ≤ B + 2 := by simp only [lim]; omega
  have hmulB : (lim + 1) * (8 * U W) ≤ (B + 2) * (8 * U W) := Nat.mul_le_mul_right _ hlimB
  have hmul3 : (B + 3) * (8 * U W) = (B + 2) * (8 * U W) + 8 * U W := by
    have : B + 3 = (B + 2) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  omega

-- ============================================================================
-- 5. Pure Lehman Number Theory (Ported from Verified `LehmanFactor.lean`)
-- ============================================================================

theorem le_sqrt_iff {a n : Nat} : a ≤ Nat.sqrt n ↔ a * a ≤ n := by
  constructor
  · intro h; exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)
  · intro h
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hnot : ¬ (Nat.sqrt n + 1 ≤ a) := by
      intro hge
      have hsq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul hge hge
      omega
    omega

theorem sqrt_le_of_le_sq {n a : Nat} (h : n ≤ a * a) : Nat.sqrt n ≤ a := by
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hle : Nat.sqrt n * Nat.sqrt n ≤ a * a := Nat.le_trans hsq h
  have hnot : ¬ (a + 1 ≤ Nat.sqrt n) := by
    intro hge
    have h1 : (a + 1) * (a + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hge hge
    have h2 : a * a < (a + 1) * (a + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  omega

theorem sqrt_le_sqrt {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b :=
  le_sqrt_iff.mpr (Nat.le_trans (Nat.sqrt_le a) h)

theorem sqrt_sq (a : Nat) : Nat.sqrt (a * a) = a :=
  Nat.le_antisymm (sqrt_le_of_le_sq (Nat.le_refl _)) (le_sqrt_iff.mpr (Nat.le_refl _))

theorem sqrt_le_self (n : Nat) : Nat.sqrt n ≤ n := by
  have h := Nat.sqrt_le n
  by_cases hs : Nat.sqrt n = 0
  · omega
  · have hle : Nat.sqrt n * 1 ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at hle; omega

def ceilSqrt (M : Nat) : Nat :=
  let s := Nat.sqrt M
  if s * s < M then s + 1 else s

theorem le_ceilSqrt_sq (M : Nat) : M ≤ ceilSqrt M * ceilSqrt M := by
  unfold ceilSqrt; dsimp only; split
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt M)
  · next hge => exact Nat.le_of_not_lt hge

theorem ceilSqrt_le_of_le_sq {M a : Nat} (h : M ≤ a * a) : ceilSqrt M ≤ a := by
  unfold ceilSqrt; dsimp only
  have hs : Nat.sqrt M ≤ a := sqrt_le_of_le_sq h
  split
  · next hlt =>
    have hne : Nat.sqrt M ≠ a := fun heq => by rw [heq] at hlt; omega
    omega
  · exact hs

theorem prime_dvd_mul {p a b : Nat} (hp : NatPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg_dvd_p with h1 | hp_eq
  · right; have hcop : Nat.Coprime p a := h1; exact hcop.dvd_of_dvd_mul_left hdvd
  · left; rw [← hp_eq]; exact Nat.gcd_dvd_right p a

theorem prime_not_dvd_of_lt {p a : Nat} (_hp : NatPrime p) (ha1 : 1 ≤ a) (halt : a < p) : ¬ (p ∣ a) := by
  intro hd; have hle : p ≤ a := Nat.le_of_dvd (by omega) hd; omega

theorem exists_least_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d := by
  suffices h : ∀ k : Nat, (∃ d : Nat, 2 ≤ d ∧ d ≤ k ∧ d ∣ n) →
      ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d from
    h n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩
  intro k
  induction k with
  | zero => intro ⟨d, hd2, hd0, _⟩; omega
  | succ k ih =>
    intro ⟨d, hd2, hdk, hdd⟩
    by_cases hex : ∃ d' : Nat, 2 ≤ d' ∧ d' ≤ k ∧ d' ∣ n
    · exact ih hex
    · have hdeq : d = k + 1 := by
        by_cases hlt : d ≤ k
        · exact absurd ⟨d, hd2, hlt, hdd⟩ hex
        · omega
      refine ⟨k + 1, by omega, hdeq ▸ hdd, fun d' hd'2 hd'd => ?_⟩
      by_cases hlt : d' ≤ k
      · exact absurd ⟨d', hd'2, hlt, hd'd⟩ hex
      · omega

theorem least_divisor_is_prime {n p : Nat} (hp2 : 2 ≤ p) (hpd : p ∣ n)
    (hmin : ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d) : NatPrime p := by
  refine ⟨hp2, fun d hdp => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rcases hdp with ⟨k, hk⟩; simp at hk; omega
  · by_cases hd1 : d = 1
    · left; exact hd1
    · right
      have h1 : p ≤ d := hmin d (by omega) (Nat.dvd_trans hdp hpd)
      have h2 : d ≤ p := Nat.le_of_dvd (by omega) hdp
      omega

theorem no_small_divisor_semiprime {N B : Nat} (hN : 2 ≤ N)
    (hB_hi : N < (B + 1) * (B + 1) * (B + 1))
    (hno : ∀ d : Nat, 2 ≤ d → d ≤ max 2 B → d < N → ¬ (d ∣ N)) :
    NatPrime N ∨ ∃ p q : Nat, NatPrime p ∧ NatPrime q ∧ p * q = N ∧ max 2 B < p ∧ p ≤ q := by
  obtain ⟨p, hp2, hpd, hmin⟩ := exists_least_divisor N hN
  by_cases hpN : p = N
  · left
    refine ⟨hN, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
    · by_cases hd1 : d = 1
      · left; exact hd1
      · right
        have h1 : N ≤ d := by rw [← hpN]; exact hmin d (by omega) hd
        have h2 : d ≤ N := Nat.le_of_dvd (by omega) hd
        omega
  · right
    have hp_lt_N : p < N := by have := Nat.le_of_dvd (by omega) hpd; omega
    have hp_gt : max 2 B < p := by
      by_cases hle : p ≤ max 2 B
      · exact absurd hpd (hno p hp2 hle hp_lt_N)
      · omega
    have hp_prime : NatPrime p := least_divisor_is_prime hp2 hpd hmin
    rcases hpd with ⟨q, hq⟩
    have hqp : p * q = N := hq.symm
    have hq2 : 2 ≤ q := by
      by_cases hq1 : q ≤ 1
      · have : p * q ≤ p := by
          calc p * q ≤ p * 1 := Nat.mul_le_mul_left p hq1
               _ = p := Nat.mul_one p
        omega
      · omega
    have hp_le_q : p ≤ q := hmin q hq2 ⟨p, by rw [Nat.mul_comm, hqp]⟩
    have hq_prime : NatPrime q := by
      obtain ⟨r, hr2, hrd, hrmin⟩ := exists_least_divisor q hq2
      by_cases hrq : r = q
      · refine ⟨hq2, fun d hd => ?_⟩
        by_cases hd0 : d = 0
        · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
        · by_cases hd1 : d = 1
          · left; exact hd1
          · right
            have h1 : q ≤ d := by rw [← hrq]; exact hrmin d (by omega) hd
            have h2 : d ≤ q := Nat.le_of_dvd (by omega) hd
            omega
      · exfalso
        have hr_lt : r < q := by have := Nat.le_of_dvd (by omega) hrd; omega
        rcases hrd with ⟨s, hs⟩
        have hs2 : 2 ≤ s := by
          by_cases hs1 : s ≤ 1
          · have : r * s ≤ r := by
              calc r * s ≤ r * 1 := Nat.mul_le_mul_left r hs1
                   _ = r := Nat.mul_one r
            omega
          · omega
        have hr_dvd_N : r ∣ N := Nat.dvd_trans (b := q) ⟨s, hs⟩ ⟨p, by rw [Nat.mul_comm, hqp]⟩
        have hs_dvd_N : s ∣ N := Nat.dvd_trans (b := q) ⟨r, by rw [hs, Nat.mul_comm]⟩ ⟨p, by rw [Nat.mul_comm, hqp]⟩
        have hp_le_r : p ≤ r := hmin r hr2 hr_dvd_N
        have hp_le_s : p ≤ s := hmin s hs2 hs_dvd_N
        have hB1 : B + 1 ≤ p := by omega
        have hN_ge : (B + 1) * (B + 1) * (B + 1) ≤ N := by
          calc (B + 1) * (B + 1) * (B + 1)
              ≤ p * r * s := Nat.mul_le_mul (Nat.mul_le_mul hB1 (Nat.le_trans hB1 hp_le_r)) (Nat.le_trans hB1 hp_le_s)
            _ = p * (r * s) := Nat.mul_assoc p r s
            _ = p * q := by rw [← hs]
            _ = N := hqp
        omega
    exact ⟨p, q, hp_prime, hq_prime, hqp, hp_gt, hp_le_q⟩

def sbStep (B p q : Nat) : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, st => st
  | fuel + 1, (a1, b1, a2, b2) =>
    let am := a1 + a2
    let bm := b1 + b2
    if am * bm ≤ B then
      if am * p ≤ bm * q then sbStep B p q fuel (am, bm, a2, b2)
      else sbStep B p q fuel (a1, b1, am, bm)
    else (a1, b1, a2, b2)

theorem sbStep_inv (B p q fuel a1 b1 a2 b2 : Nat)
    (hunim : a2 * b1 = a1 * b2 + 1) (h1 : a1 * p ≤ b1 * q) (h2 : b2 * q ≤ a2 * p)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (hprod1 : a1 * b1 ≤ B) (hprod2 : a2 * b2 ≤ B)
    (hfuel : B + 2 ≤ a1 + b1 + a2 + b2 + fuel) :
    let (u1, v1, u2, v2) := sbStep B p q fuel (a1, b1, a2, b2)
    u2 * v1 = u1 * v2 + 1 ∧ u1 * p ≤ v1 * q ∧ v2 * q ≤ u2 * p ∧
    1 ≤ u1 ∧ 1 ≤ v1 ∧ u1 * v1 ≤ B ∧ u2 * v2 ≤ B ∧ B < (u1 + u2) * (v1 + v2) := by
  induction fuel generalizing a1 b1 a2 b2 with
  | zero =>
    simp only [sbStep]
    have ha2 : 1 ≤ a2 := by
      by_cases hz : a2 = 0
      · rw [hz] at hunim; simp at hunim
      · omega
    have hgt : B < (a1 + a2) * (b1 + b2) := by
      have hmul : 1 * (b1 + b2 - 1) ≤ (a1 + a2 - 1) * (b1 + b2 - 1) := Nat.mul_le_mul_right _ (by omega)
      have hexp : (a1 + a2) * (b1 + b2) = (a1 + a2 - 1) * (b1 + b2 - 1) + (a1 + a2) + (b1 + b2) - 1 := by
        have hx : a1 + a2 = (a1 + a2 - 1) + 1 := by omega
        have hy : b1 + b2 = (b1 + b2 - 1) + 1 := by omega
        conv => lhs; rw [hx, hy]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    exact ⟨hunim, h1, h2, ha1, hb1, hprod1, hprod2, hgt⟩
  | succ f ih =>
    simp only [sbStep]
    split
    · next hle =>
      split
      · next hcmp =>
        have ha2 : 1 ≤ a2 := by
          by_cases hz : a2 = 0
          · rw [hz] at hunim; simp at hunim
          · omega
        have hunim' : a2 * (b1 + b2) = (a1 + a2) * b2 + 1 := by
          rw [Nat.mul_add, Nat.add_mul, hunim, Nat.mul_comm a2 b2]; omega
        exact ih (a1 + a2) (b1 + b2) a2 b2 hunim' hcmp h2 (by omega) (by omega) hle hprod2 (by omega)
      · next hcmp =>
        have h2' : (b1 + b2) * q ≤ (a1 + a2) * p := Nat.le_of_not_ge hcmp
        have hunim' : (a1 + a2) * b1 = a1 * (b1 + b2) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, hunim, Nat.mul_comm a1 b1]; omega
        exact ih a1 b1 (a1 + a2) (b1 + b2) hunim' h1 h2' ha1 hb1 hprod1 hle (by omega)
    · next hgt => exact ⟨hunim, h1, h2, ha1, hb1, hprod1, hprod2, Nat.lt_of_not_ge hgt⟩

def absDiff (x y : Nat) : Nat := if x ≤ y then y - x else x - y

theorem lehman_approx {N B p q : Nat} (hN2 : 2 ≤ N) (hB1 : 1 ≤ B)
    (hB_lo : B * B * B ≤ N) (hB_hi : N < (B + 1) * (B + 1) * (B + 1))
    (hpq : p * q = N) (hBp : B < p) (hpleq : p ≤ q) :
    ∃ u v : Nat, 1 ≤ u ∧ 1 ≤ v ∧ u * v ≤ B ∧
      B * (absDiff (u * p) (v * q) * absDiff (u * p) (v * q)) ≤ N := by
  have hsb := sbStep_inv B p q (B + 2) 1 1 1 0
    (by decide) (by simpa using hpleq) (by simp)
    (by decide) (by decide) (by simpa using hB1) (by simp) (by omega)
  generalize hres : sbStep B p q (B + 2) (1, 1, 1, 0) = st at hsb
  rcases st with ⟨u1, v1, u2, v2⟩
  rcases hsb with ⟨hunim, h1, h2, hu1, hv1, hprod1, hprod2, hstop⟩
  by_cases hv2 : v2 = 0
  · have hu2v1 : u2 * v1 = 1 := by rw [hv2, Nat.mul_zero] at hunim; omega
    have hu2_pos : 0 < u2 := by
      by_cases hz : u2 = 0
      · rw [hz] at hu2v1; simp at hu2v1
      · omega
    have hv1_eq : v1 = 1 := by have := Nat.le_mul_of_pos_left v1 hu2_pos; omega
    have hu2_eq : u2 = 1 := by rw [hv1_eq, Nat.mul_one] at hu2v1; exact hu2v1
    have hu1_eq : u1 = B := by
      rw [hv1_eq, Nat.mul_one] at hprod1; rw [hu2_eq, hv1_eq, hv2] at hstop; omega
    refine ⟨u1, v1, hu1, hv1, hprod1, ?_⟩
    have hdiff : absDiff (u1 * p) (v1 * q) = q - B * p := by
      unfold absDiff; simp only [h1, ↓reduceIte]; rw [hv1_eq, Nat.one_mul, hu1_eq]
    rw [hdiff]
    have hq_lt : q < (B + 1) * (B + 1) := by
      by_cases hge : (B + 1) * (B + 1) ≤ q
      · exfalso
        have h2' : (B + 1) * (B + 1) * (B + 1) ≤ p * q := by
          calc (B + 1) * (B + 1) * (B + 1) = (B + 1) * ((B + 1) * (B + 1)) := Nat.mul_assoc _ _ _
            _ ≤ p * q := Nat.mul_le_mul (by omega) hge
        rw [hpq] at h2'; omega
      · omega
    have hBp_ge : B * (B + 1) ≤ B * p := Nat.mul_le_mul_left B (by omega)
    have hB1sq : (B + 1) * (B + 1) = B * (B + 1) + B + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hsub_le : q - B * p ≤ B := by omega
    calc B * ((q - B * p) * (q - B * p))
        ≤ B * (B * B) := Nat.mul_le_mul_left B (Nat.mul_le_mul hsub_le hsub_le)
      _ = B * B * B := (Nat.mul_assoc B B B).symm
      _ ≤ N := hB_lo
  · have hv2_pos : 1 ≤ v2 := by omega
    have hu2_pos : 1 ≤ u2 := by
      by_cases hz : u2 = 0
      · rw [hz] at hunim; simp at hunim
      · omega
    let d1 := v1 * q - u1 * p
    let d2 := u2 * p - v2 * q
    have hp_id : v2 * d1 + v1 * d2 = p := by
      have h1' : v2 * (v1 * q) = v2 * (u1 * p) + v2 * d1 := by rw [← Nat.mul_add, Nat.add_sub_of_le h1]
      have h2' : v1 * (u2 * p) = v1 * (v2 * q) + v1 * d2 := by rw [← Nat.mul_add, Nat.add_sub_of_le h2]
      have hc1 : v2 * (v1 * q) = v1 * (v2 * q) := by ac_rfl
      have hc2 : v1 * (u2 * p) = (u2 * v1) * p := by ac_rfl
      have hc3 : v2 * (u1 * p) = (u1 * v2) * p := by ac_rfl
      rw [hc2, hunim, Nat.add_mul, Nat.one_mul] at h2'
      rw [hc1, hc3] at h1'; omega
    have hq_id : u2 * d1 + u1 * d2 = q := by
      have h1' : u2 * (v1 * q) = u2 * (u1 * p) + u2 * d1 := by rw [← Nat.mul_add, Nat.add_sub_of_le h1]
      have h2' : u1 * (u2 * p) = u1 * (v2 * q) + u1 * d2 := by rw [← Nat.mul_add, Nat.add_sub_of_le h2]
      have hc1 : u2 * (u1 * p) = u1 * (u2 * p) := by ac_rfl
      have hc2 : u2 * (v1 * q) = (u2 * v1) * q := by ac_rfl
      have hc3 : u1 * (v2 * q) = (u1 * v2) * q := by ac_rfl
      rw [hc2, hunim, Nat.add_mul, Nat.one_mul] at h1'
      rw [← hc1, hc3] at h2'; omega
    by_cases hc1 : B * (d1 * d1) ≤ N
    · refine ⟨u1, v1, hu1, hv1, hprod1, ?_⟩
      have hdiff : absDiff (u1 * p) (v1 * q) = d1 := by unfold absDiff; simp only [h1, ↓reduceIte, d1]
      rwa [hdiff]
    · by_cases hc2 : B * (d2 * d2) ≤ N
      · refine ⟨u2, v2, hu2_pos, hv2_pos, hprod2, ?_⟩
        have hdiff : absDiff (u2 * p) (v2 * q) = d2 := by
          unfold absDiff
          by_cases heq : u2 * p ≤ v2 * q
          · have hsame : u2 * p = v2 * q := Nat.le_antisymm heq h2
            simp only [heq, ↓reduceIte, d2]; rw [hsame]
          · simp only [heq, ↓reduceIte, d2]
        rwa [hdiff]
      · exfalso
        have hgt1 : N < B * (d1 * d1) := Nat.lt_of_not_ge hc1
        have hgt2 : N < B * (d2 * d2) := Nat.lt_of_not_ge hc2
        have hgt12 : N < B * (d1 * d2) := by
          by_cases hle : B * (d1 * d2) ≤ N
          · exfalso
            have hsq : (B * (d1 * d2)) * (B * (d1 * d2)) ≤ N * N := Nat.mul_le_mul hle hle
            have hrearr : (B * (d1 * d1)) * (B * (d2 * d2)) = (B * (d1 * d2)) * (B * (d1 * d2)) := by ac_rfl
            have hstrict : N * N < (B * (d1 * d1)) * (B * (d2 * d2)) := Nat.mul_lt_mul_of_lt_of_lt hgt1 hgt2
            omega
          · omega
        have hexp : B * N =
            (u2 * v2) * (B * (d1 * d1)) + (u1 * v2 + u2 * v1) * (B * (d1 * d2)) + (u1 * v1) * (B * (d2 * d2)) := by
          rw [← hpq, ← hp_id, ← hq_id]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have t1 : B * (v2 * d1 * (u2 * d1)) = u2 * v2 * (B * (d1 * d1)) := by ac_rfl
          have t2 : B * (v2 * d1 * (u1 * d2)) = u1 * v2 * (B * (d1 * d2)) := by ac_rfl
          have t3 : B * (v1 * d2 * (u2 * d1)) = u2 * v1 * (B * (d1 * d2)) := by ac_rfl
          have t4 : B * (v1 * d2 * (u1 * d2)) = u1 * v1 * (B * (d2 * d2)) := by ac_rfl
          rw [t1, t2, t3, t4, Nat.add_mul]; omega
        have hb1 : (u2 * v2) * N < (u2 * v2) * (B * (d1 * d1)) :=
          Nat.mul_lt_mul_of_pos_left hgt1 (Nat.mul_pos hu2_pos hv2_pos)
        have hb2 : (u1 * v2 + u2 * v1) * N ≤ (u1 * v2 + u2 * v1) * (B * (d1 * d2)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hgt12)
        have hb3 : (u1 * v1) * N ≤ (u1 * v1) * (B * (d2 * d2)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hgt2)
        have hsum_coeff : u2 * v2 + (u1 * v2 + u2 * v1) + u1 * v1 = (u1 + u2) * (v1 + v2) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have htot : (u1 + u2) * (v1 + v2) * N < B * N := by
          rw [hexp, ← hsum_coeff, Nat.add_mul, Nat.add_mul]; omega
        have hBN_lt : B * N < (u1 + u2) * (v1 + v2) * N := Nat.mul_lt_mul_of_pos_right hstop (by omega)
        omega

theorem lehman_gcd_nontrivial {N p q u v : Nat}
    (hp : NatPrime p) (hq : NatPrime q) (hpq : p * q = N)
    (h2p : 2 < p) (hpleq : p ≤ q)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hup : u < p) (hvp : v < p) :
    let a := u * p + v * q
    let b := absDiff (u * p) (v * q)
    1 < Nat.gcd (a + b) N ∧ Nat.gcd (a + b) N < N := by
  intro a b
  have hNpos : 0 < N := by rw [← hpq]; exact Nat.mul_pos (by omega) (by omega)
  by_cases hcmp : u * p ≤ v * q
  · have hab : a + b = 2 * v * q := by
      dsimp only [a, b, absDiff]; simp only [hcmp, ↓reduceIte]
      have : 2 * v * q = v * q + v * q := by rw [Nat.mul_assoc, Nat.two_mul]
      omega
    rw [hab]
    have hq_dvd : q ∣ Nat.gcd (2 * v * q) N :=
      Nat.dvd_gcd ⟨2 * v, by rw [Nat.mul_comm]⟩ ⟨p, by rw [Nat.mul_comm, hpq]⟩
    have hgt1 : 1 < Nat.gcd (2 * v * q) N := by
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) hq_dvd
      have := hq.1; omega
    have hltN : Nat.gcd (2 * v * q) N < N := by
      have hleN := Nat.le_of_dvd hNpos (Nat.gcd_dvd_right (2 * v * q) N)
      by_cases heq : Nat.gcd (2 * v * q) N = N
      · exfalso
        have hNdvd : N ∣ 2 * v * q := by rw [← heq]; exact Nat.gcd_dvd_left _ _
        rw [← hpq] at hNdvd
        have hp_dvd : p ∣ 2 * v := by
          rcases hNdvd with ⟨c, hc⟩
          have hqpos : 0 < q := by have := hq.1; omega
          have hmul : (2 * v) * q = (p * c) * q := by
            calc (2 * v) * q = p * q * c := hc
                 _ = p * c * q := by ac_rfl
          exact ⟨c, Nat.eq_of_mul_eq_mul_right hqpos hmul⟩
        rcases prime_dvd_mul hp hp_dvd with h2 | hv
        · exact prime_not_dvd_of_lt hp (by decide) h2p h2
        · exact prime_not_dvd_of_lt hp hv1 hvp hv
      · omega
    exact ⟨hgt1, hltN⟩
  · have hab : a + b = 2 * u * p := by
      dsimp only [a, b, absDiff]; simp only [hcmp, ↓reduceIte]
      have : 2 * u * p = u * p + u * p := by rw [Nat.mul_assoc, Nat.two_mul]
      omega
    rw [hab]
    have hp_dvd : p ∣ Nat.gcd (2 * u * p) N :=
      Nat.dvd_gcd ⟨2 * u, by rw [Nat.mul_comm]⟩ ⟨q, hpq.symm⟩
    have hgt1 : 1 < Nat.gcd (2 * u * p) N := by
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) hp_dvd
      have := hp.1; omega
    have hltN : Nat.gcd (2 * u * p) N < N := by
      have hleN := Nat.le_of_dvd hNpos (Nat.gcd_dvd_right (2 * u * p) N)
      by_cases heq : Nat.gcd (2 * u * p) N = N
      · exfalso
        have hNdvd : N ∣ 2 * u * p := by rw [← heq]; exact Nat.gcd_dvd_left _ _
        rw [← hpq] at hNdvd
        have hq_dvd : q ∣ 2 * u := by
          rcases hNdvd with ⟨c, hc⟩
          have hppos : 0 < p := by have := hp.1; omega
          have hmul : (2 * u) * p = (q * c) * p := by
            calc (2 * u) * p = p * q * c := hc
                 _ = q * c * p := by ac_rfl
          exact ⟨c, Nat.eq_of_mul_eq_mul_right hppos hmul⟩
        rcases prime_dvd_mul hq hq_dvd with h2 | hu
        · exact prime_not_dvd_of_lt hq (by decide) (by omega) h2
        · exact prime_not_dvd_of_lt hq hu1 (by omega) hu
      · omega
    exact ⟨hgt1, hltN⟩

def sumRangeNat : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f (n + 1)

theorem sumRangeNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    exact Nat.add_le_add (ih (fun i hi1 hik => h i hi1 (by omega))) (h (k + 1) (by omega) (Nat.le_refl _))

theorem sumRangeNat_add {n : Nat} (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih]; omega

theorem sumRangeNat_const (n c : Nat) : sumRangeNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp only [sumRangeNat, ih, Nat.succ_mul]

theorem sum_count_le (M s : Nat) (hs : s ≤ M) :
    sumRangeNat M (fun m => if m ≤ s then 1 else 0) = s := by
  induction M generalizing s with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ r ih =>
    simp only [sumRangeNat]
    by_cases hsr : s ≤ r
    · rw [ih s hsr]
      have hnot : ¬ (r + 1 ≤ s) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
    · have heq : s = r + 1 := by omega
      subst heq
      have h1 : sumRangeNat r (fun m => if m ≤ r + 1 then 1 else 0) =
                sumRangeNat r (fun m => if m ≤ r then 1 else 0) := by
        have hgen : ∀ n, n ≤ r → sumRangeNat n (fun m => if m ≤ r + 1 then 1 else 0) =
            sumRangeNat n (fun m => if m ≤ r then 1 else 0) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht; simp only [sumRangeNat, iht (by omega)]
            have ha : t + 1 ≤ r + 1 := by omega
            have hb : t + 1 ≤ r := by omega
            simp only [ha, hb, ↓reduceIte]
        exact hgen r (Nat.le_refl r)
      rw [h1, ih r (Nat.le_refl r)]; simp

theorem sum_sqrt_div_eq_sum_div_sq (B : Nat) :
    sumRangeNat B (fun k => Nat.sqrt (B / k)) = sumRangeNat B (fun m => B / (m * m)) := by
  have hinner_k : ∀ k, 1 ≤ k → k ≤ B →
      Nat.sqrt (B / k) = sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0) := by
    intro k hk1 _
    rw [← sum_count_le B (Nat.sqrt (B / k)) (Nat.le_trans (sqrt_le_self _) (Nat.div_le_self B k))]
    have hfn : ∀ n, n ≤ B → sumRangeNat n (fun m => if m ≤ Nat.sqrt (B / k) then 1 else 0) =
        sumRangeNat n (fun m => if k * (m * m) ≤ B then 1 else 0) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr; simp only [sumRangeNat, ih (by omega)]
        have hiff : r + 1 ≤ Nat.sqrt (B / k) ↔ k * ((r + 1) * (r + 1)) ≤ B := by
          rw [le_sqrt_iff, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
        by_cases h : r + 1 ≤ Nat.sqrt (B / k)
        · have h2 := hiff.mp h; simp only [h, h2, ↓reduceIte]
        · have h2 : ¬ (k * ((r + 1) * (r + 1)) ≤ B) := fun x => h (hiff.mpr x)
          simp only [h, h2, ↓reduceIte]
    exact hfn B (Nat.le_refl B)
  have hinner_m : ∀ m, 1 ≤ m → m ≤ B →
      B / (m * m) = sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0) := by
    intro m hm1 _
    rw [← sum_count_le B (B / (m * m)) (Nat.div_le_self B _)]
    have hfn : ∀ n, n ≤ B → sumRangeNat n (fun k => if k ≤ B / (m * m) then 1 else 0) =
        sumRangeNat n (fun k => if k * (m * m) ≤ B then 1 else 0) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr; simp only [sumRangeNat, ih (by omega)]
        have hiff : r + 1 ≤ B / (m * m) ↔ (r + 1) * (m * m) ≤ B :=
          Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))
        by_cases h : r + 1 ≤ B / (m * m)
        · have h2 := hiff.mp h; simp only [h, h2, ↓reduceIte]
        · have h2 : ¬ ((r + 1) * (m * m) ≤ B) := fun x => h (hiff.mpr x)
          simp only [h, h2, ↓reduceIte]
    exact hfn B (Nat.le_refl B)
  have hswap : ∀ (P Q : Nat) (f : Nat → Nat → Nat),
      sumRangeNat P (fun i => sumRangeNat Q (fun j => f i j)) =
      sumRangeNat Q (fun j => sumRangeNat P (fun i => f i j)) := by
    intro P Q f; induction P with
    | zero => simp only [sumRangeNat]; rw [sumRangeNat_const]; simp
    | succ r ih => simp only [sumRangeNat, ih, ← sumRangeNat_add]
  have hL : sumRangeNat B (fun k => Nat.sqrt (B / k)) =
      sumRangeNat B (fun k => sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0)) := by
    have : ∀ n, n ≤ B → sumRangeNat n (fun k => Nat.sqrt (B / k)) =
        sumRangeNat n (fun k => sumRangeNat B (fun m => if k * (m * m) ≤ B then 1 else 0)) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih => intro hr; simp only [sumRangeNat, ih (by omega), hinner_k (r + 1) (by omega) hr]
    exact this B (Nat.le_refl B)
  have hR : sumRangeNat B (fun m => B / (m * m)) =
      sumRangeNat B (fun m => sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0)) := by
    have : ∀ n, n ≤ B → sumRangeNat n (fun m => B / (m * m)) =
        sumRangeNat n (fun m => sumRangeNat B (fun k => if k * (m * m) ≤ B then 1 else 0)) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ih => intro hr; simp only [sumRangeNat, ih (by omega), hinner_m (r + 1) (by omega) hr]
    exact this B (Nat.le_refl B)
  rw [hL, hR, hswap]

theorem sum_div_sq_le_3B (B M : Nat) : sumRangeNat M (fun m => B / (m * m)) ≤ 3 * B := by
  by_cases hM0 : M = 0
  · subst hM0; simp [sumRangeNat]
  · suffices h : ∀ r, 1 ≤ r → sumRangeNat r (fun m => B / (m * m)) + B / r ≤ 2 * B by
      have hr := h M (by omega)
      have h1 : sumRangeNat M (fun m => B / (m * m)) ≤ 2 * B := Nat.le_trans (Nat.le_add_right _ _) hr
      omega
    intro r hr1
    induction r with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp only [sumRangeNat, Nat.zero_add, Nat.mul_one, Nat.div_one]; omega
      · have ih' := ih (by omega); simp only [sumRangeNat]
        have hstep : B / ((k + 1) * (k + 1)) + B / (k + 1) ≤ B / k := by
          have hle1 : B / ((k + 1) * (k + 1)) ≤ B / (k * (k + 1)) :=
            Nat.div_le_div_left (Nat.mul_le_mul_right (k + 1) (by omega)) (Nat.mul_pos (by omega) (by omega))
          have hq1 : k * (k + 1) * (B / (k * (k + 1))) ≤ B := Nat.mul_div_le B (k * (k + 1))
          have hq2' : k * ((k + 1) * (B / (k + 1))) ≤ k * B := Nat.mul_le_mul_left k (Nat.mul_div_le B (k + 1))
          have hcomb : (k + 1) * (k * (B / (k * (k + 1)) + B / (k + 1))) ≤ (k + 1) * B := by
            have hL : (k + 1) * (k * (B / (k * (k + 1)) + B / (k + 1))) =
                k * (k + 1) * (B / (k * (k + 1))) + k * ((k + 1) * (B / (k + 1))) := by
              rw [Nat.mul_add, Nat.mul_add]
              have a1 : (k + 1) * (k * (B / (k * (k + 1)))) = k * (k + 1) * (B / (k * (k + 1))) := by ac_rfl
              have a2 : (k + 1) * (k * (B / (k + 1))) = k * ((k + 1) * (B / (k + 1))) := by ac_rfl
              rw [a1, a2]
            have hR : (k + 1) * B = B + k * B := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hL, hR]; exact Nat.add_le_add hq1 hq2'
          have hcancel := Nat.le_of_mul_le_mul_left hcomb (Nat.succ_pos k)
          have hdiv : B / (k * (k + 1)) + B / (k + 1) ≤ B / k :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hcancel)
          omega
        omega

def innerBudgetSum (N B k : Nat) : Nat :=
  if _h : k ≤ B then
    (Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (k + 1)
  else 0
termination_by B + 1 - k

theorem innerBudgetSum_eq_sumRange (N B : Nat) :
    innerBudgetSum N B 1 = sumRangeNat B (fun k => Nat.sqrt (N / (16 * k * B * B)) + 1) := by
  suffices h : ∀ m, m ≤ B →
      sumRangeNat m (fun k => Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (m + 1) =
      innerBudgetSum N B 1 by
    have hB := h B (Nat.le_refl B)
    have hzero : innerBudgetSum N B (B + 1) = 0 := by
      unfold innerBudgetSum
      have hnot : ¬ (B + 1 ≤ B) := by omega
      simp only [hnot, ↓reduceDIte]
    omega
  intro m; induction m with
  | zero => intro _; simp [sumRangeNat]
  | succ r ih =>
    intro hr
    have hstep : innerBudgetSum N B (r + 1) =
        (Nat.sqrt (N / (16 * (r + 1) * B * B)) + 1) + innerBudgetSum N B (r + 1 + 1) := by
      conv => lhs; unfold innerBudgetSum; simp only [hr, ↓reduceDIte]
    have ih' := ih (by omega); simp only [sumRangeNat]; omega

theorem innerBudgetSum_le_4B {N B : Nat} (hB1 : 1 ≤ B) (hB_hi : N < (B + 1) * (B + 1) * (B + 1)) :
    innerBudgetSum N B 1 ≤ 4 * B := by
  have hN_le : N ≤ 8 * (B * B * B) := by
    have hB2 : B + 1 ≤ 2 * B := by omega
    have hcube := Nat.mul_le_mul (Nat.mul_le_mul hB2 hB2) hB2
    have h8 : (2 * B) * (2 * B) * (2 * B) = 8 * (B * B * B) := by
      have : 2 * 2 * 2 = 8 := rfl; rw [← this]; ac_rfl
    omega
  have hterm : ∀ k, 1 ≤ k → k ≤ B → Nat.sqrt (N / (16 * k * B * B)) ≤ Nat.sqrt (B / k) := by
    intro k hk1 _
    apply sqrt_le_sqrt
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 := Nat.mul_div_le N (16 * k * B * B)
    have h2 : 8 * (B * B) * (N / (16 * k * B * B) * k) ≤ 8 * (B * B) * B := by
      have hL : 16 * k * B * B * (N / (16 * k * B * B)) =
          2 * (8 * (B * B) * (N / (16 * k * B * B) * k)) := by
        have : 16 = 2 * 8 := rfl; rw [this]; ac_rfl
      have hR : 8 * (B * B) * B = 8 * (B * B * B) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h2 (by have := Nat.mul_pos hB1 hB1; omega)
  rw [innerBudgetSum_eq_sumRange, sumRangeNat_add, sumRangeNat_const]
  have hsum_le := sumRangeNat_le hterm
  rw [sum_sqrt_div_eq_sum_div_sq B] at hsum_le
  have h3B := sum_div_sq_le_3B B B
  omega

/-- Master Lehman existence lemma: if N ≥ 2 has no divisor in 2..max(2,B) and is NOT prime,
    then some (k, t) in Lehman's search window produces a nontrivial gcd factor! -/
theorem lehman_witness {N B : Nat} (hN : 2 ≤ N) (hB1 : 1 ≤ B)
    (hB_lo : B * B * B ≤ N) (hB_hi : N < (B + 1) * (B + 1) * (B + 1))
    (hno_small : ∀ d, 2 ≤ d → d ≤ max 2 B → d < N → ¬ d ∣ N)
    (hnot_prime : ¬ NatPrime N) :
    ∃ k t : Nat, 1 ≤ k ∧ k ≤ B ∧ t ≤ Nat.sqrt (N / (16 * k * B * B)) ∧
      let a := ceilSqrt (4 * k * N) + t
      let diff := a * a - 4 * k * N
      let b := Nat.sqrt diff
      b * b = diff ∧ 1 < Nat.gcd (a + b) N ∧ Nat.gcd (a + b) N < N := by
  rcases no_small_divisor_semiprime hN hB_hi hno_small with hp | ⟨p, q, hp, hq, hpq, hBp, hpleq⟩
  · exact absurd hp hnot_prime
  · have hBp' : B < p := by omega
    have h2p : 2 < p := by omega
    obtain ⟨u, v, hu1, hv1, huv_le, happrox⟩ := lehman_approx hN hB1 hB_lo hB_hi hpq hBp' hpleq
    let k := u * v
    have hk1 : 1 ≤ k := Nat.mul_pos hu1 hv1
    let a := u * p + v * q
    let b := absDiff (u * p) (v * q)
    have ha_sq : a * a = 4 * k * N + b * b := by
      have hid : ∀ x y : Nat, (x + y) * (x + y) = 4 * (x * y) + absDiff x y * absDiff x y := by
        intro x y; unfold absDiff
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte]
          have hy : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
          conv => lhs; rw [hy]
          have : (x + (x + (y - x))) * (x + (x + (y - x))) =
              4 * (x * (x + (y - x))) + (y - x) * (y - x) := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hc : (y - x) * x = x * (y - x) := Nat.mul_comm _ _; omega
          rw [this, ← hy]
        · simp only [hxy, ↓reduceIte]
          have hx : x = y + (x - y) := (Nat.add_sub_of_le (Nat.le_of_not_ge hxy)).symm
          conv => lhs; rw [hx]
          have : (y + (x - y) + y) * (y + (x - y) + y) =
              4 * ((y + (x - y)) * y) + (x - y) * (x - y) := by
            simp only [Nat.add_mul, Nat.mul_add]
            have hc : y * (x - y) = (x - y) * y := Nat.mul_comm _ _; omega
          rw [this, ← hx]
      have h4kN : 4 * (u * p * (v * q)) = 4 * k * N := by rw [← hpq]; dsimp only [k]; ac_rfl
      rw [← h4kN]; exact hid (u * p) (v * q)
    let a0 := ceilSqrt (4 * k * N)
    have ha0_le : a0 ≤ a := ceilSqrt_le_of_le_sq (by omega)
    let t := a - a0
    have ha_eq : a = a0 + t := (Nat.add_sub_of_le ha0_le).symm
    have ht_le : t ≤ Nat.sqrt (N / (16 * k * B * B)) := by
      have hden_pos : 0 < 16 * k * B * B :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk1) hB1) hB1
      rw [le_sqrt_iff, Nat.le_div_iff_mul_le hden_pos]
      have ha0_sq : 4 * k * N ≤ a0 * a0 := le_ceilSqrt_sq (4 * k * N)
      have h2a0t : 2 * a0 * t ≤ b * b := by
        have hexp : a * a = a0 * a0 + 2 * a0 * t + t * t := by
          rw [ha_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have hc : t * a0 = a0 * t := Nat.mul_comm t a0
          have h2 : 2 * a0 * t = a0 * t + a0 * t := by rw [Nat.two_mul, Nat.add_mul]
          omega
        omega
      have h16 : (16 * k * B * B * (t * t)) * N ≤ N * N := by
        have h4sq : 16 * k * N ≤ 4 * (a0 * a0) := by
          have : 16 * k * N = 4 * (4 * k * N) := by have : 16 = 4 * 4 := rfl; rw [this]; ac_rfl
          rw [this]; exact Nat.mul_le_mul_left 4 ha0_sq
        have hstep1 := Nat.mul_le_mul_right (B * B * (t * t)) h4sq
        have hstep2 : 4 * (a0 * a0) * (B * B * (t * t)) = (B * (2 * a0 * t)) * (B * (2 * a0 * t)) := by
          have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
        have hstep3 : B * (2 * a0 * t) ≤ N := Nat.le_trans (Nat.mul_le_mul_left B h2a0t) happrox
        have hstep4 := Nat.mul_le_mul hstep3 hstep3
        have hrew : (16 * k * B * B * (t * t)) * N = 16 * k * N * (B * B * (t * t)) := by ac_rfl
        omega
      have hcancel := Nat.le_of_mul_le_mul_right h16 (by omega : 0 < N)
      have hcomm : t * t * (16 * k * B * B) = 16 * k * B * B * (t * t) := Nat.mul_comm _ _
      omega
    have hdiff_eq : (a0 + t) * (a0 + t) - 4 * k * N = b * b := by rw [← ha_eq, ha_sq]; omega
    have hsqrt_b : Nat.sqrt ((a0 + t) * (a0 + t) - 4 * k * N) = b := by rw [hdiff_eq]; exact sqrt_sq b
    have hu_lt_p : u < p := by have := Nat.le_mul_of_pos_right u hv1; omega
    have hv_lt_p : v < p := by have := Nat.le_mul_of_pos_left v hu1; omega
    have hgcd := lehman_gcd_nontrivial hp hq hpq h2p hpleq hu1 hv1 hu_lt_p hv_lt_p
    refine ⟨k, t, hk1, huv_le, ht_le, ?_⟩
    dsimp only
    rw [hsqrt_b, hdiff_eq, ← ha_eq]
    exact ⟨rfl, hgcd.1, hgcd.2⟩

-- ============================================================================
-- 6. Phase 2 Proofs (`lehmanInnerStmt`, `lehmanOuterStmt`) & Master `PolyBound`
-- ============================================================================

def LehmanHit (N k a0 s0 : Nat) : Prop :=
  let a := a0 + s0
  let diff := a * a - 4 * k * N
  let b := Nat.sqrt diff
  b * b = diff ∧ 1 < Nat.gcd (a + b) N ∧ Nat.gcd (a + b) N < N

theorem U_mono {a b : Nat} (h : a ≤ b) : U a ≤ U b := by
  unfold U
  have hsq : a * a ≤ b * b := Nat.mul_le_mul h h
  omega

theorem len_const_mul_sq_le {c N : Nat} (_hN2 : 2 ≤ N) (hc : c ≤ 10) :
    len (c * (N * N)) ≤ 2 * len N + 5 := by
  have h1 := len_mul_le c (N * N)
  have h2 := len_mul_le N N
  have h3 : len c ≤ 4 := by
    have := len_mono hc
    have h10 : len 10 = 4 := by decide
    omega
  omega

theorem lehmanInnerStmt_spec (N B k : Nat) (σ : State)
    (hN2 : 2 ≤ N) (_hB1 : 1 ≤ B) (hBN : B ≤ N) (_hk1 : 1 ≤ k) (hkB : k ≤ B)
    (hfix : FixedRegs N σ)
    (hr1 : σ.reg 1 = 0) (hr2 : σ.reg 2 = B) (hr5 : σ.reg 5 = 1) (hr6 : σ.reg 6 = k)
    (hr7 : σ.reg 7 = 4 * k * N)
    (hr8 : σ.reg 8 = ceilSqrt (4 * k * N))
    (hr9 : σ.reg 9 = Nat.sqrt (N / (16 * k * B * B))) :
    let W := 2 * len N + 6
    let W2 := 2 * W + 2
    let CI := (15 * W + 50) * U W2
    ∃ σ', Exec lehmanInnerStmt σ σ' ∧
      FixedRegs N σ' ∧ σ'.reg 2 = B ∧ σ'.reg 6 = k ∧
      ((σ'.reg 5 = 0 ∧ 1 < σ'.reg 1 ∧ σ'.reg 1 < N ∧ σ'.reg 1 ∣ N) ∨
       (σ'.reg 5 = 1 ∧ σ'.reg 1 = 0 ∧
         ∀ s0, s0 ≤ Nat.sqrt (N / (16 * k * B * B)) → ¬ LehmanHit N k (ceilSqrt (4 * k * N)) s0)) ∧
      σ'.cost ≤ σ.cost + 4 * U W2 + (Nat.sqrt (N / (16 * k * B * B)) + 2) * CI := by
  intro W W2 CI
  let a0 := ceilSqrt (4 * k * N)
  let delta := Nat.sqrt (N / (16 * k * B * B))
  have hL2 : 2 ≤ len N := two_le_len hN2
  have hW2 : 2 ≤ W := by simp only [W]; omega
  have hUW : U W ≤ U W2 := U_mono (by simp only [W2]; omega)
  have hlen0 : len 0 ≤ W2 := by rw [len_zero]; simp only [W2, W]; omega
  have hlen1 : len 1 ≤ W2 := by rw [len_one]; simp only [W2, W]; omega
  have hlenN : len N ≤ W := by simp only [W]; omega
  have hlenN_W2 : len N ≤ W2 := by simp only [W2, W]; omega
  have h4kN_le : 4 * k * N ≤ 4 * (N * N) := by
    have : k ≤ N := by omega
    have h1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right N this)
    have h2 : 4 * (k * N) = 4 * k * N := by ac_rfl
    omega
  have ha0_le : a0 ≤ 2 * N := by
    apply ceilSqrt_le_of_le_sq
    have : (2 * N) * (2 * N) = 4 * (N * N) := by have : 2 * 2 = 4 := rfl; rw [← this]; ac_rfl
    omega
  have hdelta_le : delta ≤ N := Nat.le_trans (sqrt_le_self _) (Nat.div_le_self N _)
  have hlen_le_W : ∀ v, v ≤ 10 * (N * N) → len v ≤ W := by
    intro v hv
    have h1 := len_mono hv
    have h2 := len_const_mul_sq_le hN2 (Nat.le_refl 10)
    simp only [W]; omega
  have hlen_le_W2 : ∀ v, v ≤ 10 * (N * N) → len v ≤ W2 := fun v hv =>
    Nat.le_trans (hlen_le_W v hv) (by simp only [W2]; omega)
  have hN_sq : N ≤ N * N := Nat.le_mul_self N
  let σ0 := (((σ.write 10 0).tick (1 + len 0)).write 11 1).tick (1 + len 1)
  have hinit_exec : Exec (.seq (.const 10 0) (.const 11 1)) σ σ0 :=
    Exec.seq (Exec.const 10 0 σ) (Exec.const 11 1 _)
  let Inv : State → Prop := fun s =>
    FixedRegs N s ∧ s.reg 2 = B ∧ s.reg 6 = k ∧ s.reg 7 = 4 * k * N ∧ s.reg 8 = a0 ∧ s.reg 9 = delta ∧
    s.reg 10 ≤ delta + 1 ∧ (s.reg 11 = 1 ∨ s.reg 11 = 0) ∧
    (s.reg 11 = 1 → s.reg 1 = 0 ∧ s.reg 5 = 1 ∧ ∀ s0, s0 < s.reg 10 → ¬ LehmanHit N k a0 s0) ∧
    (s.reg 11 = 0 →
      (s.reg 5 = 0 ∧ 1 < s.reg 1 ∧ s.reg 1 < N ∧ s.reg 1 ∣ N) ∨
      (s.reg 5 = 1 ∧ s.reg 1 = 0 ∧ ∀ s0, s0 ≤ delta → ¬ LehmanHit N k a0 s0)) ∧
    s.cost + (delta + 1 - s.reg 10 + s.reg 11) * CI ≤ σ.cost + 2 * U W2 + (delta + 2) * CI
  let V : State → Nat := fun s => (delta + 1 - s.reg 10) + s.reg 11
  have hInv0 : Inv σ0 := by
    rcases hfix with ⟨h0, h20, h21, h22, h23, h24⟩
    refine ⟨⟨by simp [σ0, h0], by simp [σ0, h20], by simp [σ0, h21], by simp [σ0, h22],
             by simp [σ0, h23], by simp [σ0, h24]⟩,
            by simp [σ0, hr2], by simp [σ0, hr6], by simp [σ0, hr7],
            by simp [σ0, hr8, a0], by simp [σ0, hr9, delta],
            by simp [σ0], Or.inl (by simp [σ0]), ?_, ?_, ?_⟩
    · intro _; refine ⟨by simp [σ0, hr1], by simp [σ0, hr5], fun s0 hs0 => by simp [σ0] at hs0⟩
    · intro h; simp [σ0] at h
    · have hr10 : σ0.reg 10 = 0 := by simp [σ0]
      have hr11 : σ0.reg 11 = 1 := by simp [σ0]
      have hcs0 : σ0.cost = σ.cost + (1 + len 0) + (1 + len 1) := by simp [σ0]
      have hc1 : 1 + len 0 ≤ U W2 := cost_const_le hlen0
      have hc2 : 1 + len 1 ≤ U W2 := cost_const_le hlen1
      rw [hr10, hr11, hcs0]
      have heq : delta + 1 - 0 + 1 = delta + 2 := by omega
      rw [heq]; omega
  have hstep : ∀ s, Inv s → (Cond.eq 11 21).eval s = true →
      ∃ s', Exec lehmanInnerBody (s.tick ((Cond.eq 11 21).cost s)) s' ∧ Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨hfixs, hr2s, hr6s, hr7s, hr8s, hr9s, ht_le, hin01, hin1, _, hcosts⟩
    rcases hfixs with ⟨h0, h20, h21, h22, h23, h24⟩
    have hin : s.reg 11 = 1 := by simp only [Cond.eval, decide_eq_true_eq, h21] at hc; exact hc
    obtain ⟨hr1s, hr5s, hnohit⟩ := hin1 hin
    let t := s.reg 10
    have hc_loop : (Cond.eq 11 21).cost s ≤ U W2 := by
      simp only [Cond.cost, hin, h21]; exact cost_cond_le hlen1 hlen1
    let s1 := s.tick ((Cond.eq 11 21).cost s)
    have hc_c0 : (Cond.lt 9 10).cost s1 ≤ U W2 := by
      simp only [Cond.cost, s1, tick_reg, hr9s]
      exact cost_cond_le (hlen_le_W2 delta (by omega)) (hlen_le_W2 t (by omega))
    have hCI_ge : 16 * U W2 ≤ CI := by
      have : 16 ≤ 15 * W + 50 := by omega
      exact Nat.mul_le_mul_right (U W2) this
    by_cases hdt : delta < t
    · let s2 := ((s1.tick ((Cond.lt 9 10).cost s1)).write 11 0).tick (1 + len 0)
      have hc_k0 : 1 + len 0 ≤ U W2 := cost_const_le hlen0
      refine ⟨s2, Exec.iteT (by simp [Cond.eval, hr9s, t, hdt]) (Exec.const 11 0 _), ?_, ?_⟩
      · refine ⟨⟨by simp [s2, s1, h0], by simp [s2, s1, h20], by simp [s2, s1, h21],
                 by simp [s2, s1, h22], by simp [s2, s1, h23], by simp [s2, s1, h24]⟩,
                by simp [s2, s1, hr2s], by simp [s2, s1, hr6s], by simp [s2, s1, hr7s],
                by simp [s2, s1, hr8s], by simp [s2, s1, hr9s],
                by simp [s2, s1]; omega, Or.inr (by simp [s2, s1]),
                fun h => by simp [s2, s1] at h,
                fun _ => Or.inr ⟨by simp [s2, s1, hr5s], by simp [s2, s1, hr1s],
                  fun s0 hs0 => hnohit s0 (by omega)⟩, ?_⟩
        have hr10 : s2.reg 10 = t := by simp [s2, s1, t]
        have hr11 : s2.reg 11 = 0 := by simp [s2, s1]
        have hcs2 : s2.cost = s.cost + (Cond.eq 11 21).cost s + (Cond.lt 9 10).cost s1 + (1 + len 0) := by
          simp [s2, s1]
        rw [hr10, hr11, hcs2]
        have hcosts' : s.cost + (delta + 1 - t + 1) * CI ≤ σ.cost + 2 * U W2 + (delta + 2) * CI := by
          simpa [t, hin] using hcosts
        have hmul : (delta + 1 - t + 1) * CI = (delta + 1 - t + 0) * CI + CI := by
          simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [V]
        have hr10 : s2.reg 10 = t := by simp [s2, s1, t]
        have hr11 : s2.reg 11 = 0 := by simp [s2, s1]
        rw [hr10, hr11, hin]; change delta + 1 - t + 0 < delta + 1 - t + 1; omega
    · have htle : t ≤ delta := by omega
      let a := a0 + t
      have ha_le : a ≤ 3 * N := by omega
      have ha2_le : a * a ≤ 9 * (N * N) := by
        have h1 := Nat.mul_le_mul ha_le ha_le
        have h2 : (3 * N) * (3 * N) = 9 * (N * N) := by have : 3 * 3 = 9 := rfl; rw [← this]; ac_rfl
        omega
      let diff := a * a - 4 * k * N
      have hdiff_le : diff ≤ 9 * (N * N) := by omega
      have hdiff1_le : diff + 1 ≤ 10 * (N * N) := by
        have : 1 ≤ N * N := by omega
        omega
      let s2 := s1.tick ((Cond.lt 9 10).cost s1)
      let s3 := (s2.write 12 a).tick (BinOp.add.cost a0 t)
      let s4 := (s3.write 29 (a * a)).tick (BinOp.mul.cost a a)
      let s5 := (s4.write 13 diff).tick (BinOp.sub.cost (a * a) (4 * k * N))
      have he_a : Exec (.bin .add 12 8 10) s2 s3 := by
        have := Exec.bin .add 12 8 10 s2; simpa [s3, s2, s1, BinOp.eval, hr8s, t, a] using this
      have he_aa : Exec (.bin .mul 29 12 12) s3 s4 := by
        have := Exec.bin .mul 29 12 12 s3; simpa [s4, s3, s2, s1, BinOp.eval] using this
      have he_diff : Exec (.bin .sub 13 29 7) s4 s5 := by
        have := Exec.bin .sub 13 29 7 s4; simpa [s5, s4, s3, s2, s1, BinOp.eval, hr7s, diff] using this
      have hc_a : BinOp.add.cost a0 t ≤ U W2 :=
        cost_bin_le (hlen_le_W2 a0 (by omega)) (hlen_le_W2 t (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 a (by omega))
      have hc_aa : BinOp.mul.cost a a ≤ U W2 :=
        cost_bin_le (hlen_le_W2 a (by omega)) (hlen_le_W2 a (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (a * a) (by omega))
      have hc_diff : BinOp.sub.cost (a * a) (4 * k * N) ≤ U W2 :=
        cost_bin_le (hlen_le_W2 (a * a) (by omega)) (hlen_le_W2 (4 * k * N) (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 diff (by omega))
      have hs5_r13 : s5.reg 13 = diff := by simp [s5, s4, s3, s2, s1]
      have hs5_r21 : s5.reg 21 = 1 := by simp [s5, s4, s3, s2, s1, h21]
      have hs5_r22 : s5.reg 22 = 2 := by simp [s5, s4, s3, s2, s1, h22]
      obtain ⟨s6, he_sq, hs6_b, hs6_pres, hs6_cost⟩ :=
        isqrtStmt_spec 13 14 W s5 (by intro h; rcases h with h|h|h|h|h <;> omega)
          (by intro h; rcases h with h|h|h|h|h <;> omega) (by decide) (by decide) (by decide)
          hs5_r21 hs5_r22 hW2 (by rw [hs5_r13]; exact hlen_le_W (diff + 1) hdiff1_le)
      rw [hs5_r13] at hs6_b
      change s6.cost ≤ s5.cost + (7 * W + 12) * U W2 at hs6_cost
      let b := Nat.sqrt diff
      have hb_le : b ≤ 3 * N := by
        apply sqrt_le_of_le_sq
        have : (3 * N) * (3 * N) = 9 * (N * N) := by have : 3 * 3 = 9 := rfl; rw [← this]; ac_rfl
        omega
      have hb2_le : b * b ≤ 9 * (N * N) := by
        have h1 := Nat.mul_le_mul hb_le hb_le
        have h2 : (3 * N) * (3 * N) = 9 * (N * N) := by have : 3 * 3 = 9 := rfl; rw [← this]; ac_rfl
        omega
      have hs6_0 : s6.reg 0 = N := by rw [hs6_pres 0 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, h0]
      have hs6_1 : s6.reg 1 = 0 := by rw [hs6_pres 1 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr1s]
      have hs6_2 : s6.reg 2 = B := by rw [hs6_pres 2 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr2s]
      have hs6_5 : s6.reg 5 = 1 := by rw [hs6_pres 5 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr5s]
      have hs6_6 : s6.reg 6 = k := by rw [hs6_pres 6 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr6s]
      have hs6_7 : s6.reg 7 = 4 * k * N := by rw [hs6_pres 7 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr7s]
      have hs6_8 : s6.reg 8 = a0 := by rw [hs6_pres 8 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr8s]
      have hs6_9 : s6.reg 9 = delta := by rw [hs6_pres 9 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hr9s]
      have hs6_10 : s6.reg 10 = t := by rw [hs6_pres 10 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, t]
      have hs6_11 : s6.reg 11 = 1 := by rw [hs6_pres 11 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, hin]
      have hs6_12 : s6.reg 12 = a := by rw [hs6_pres 12 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1]
      have hs6_13 : s6.reg 13 = diff := by rw [hs6_pres 13 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs5_r13
      have hs6_20 : s6.reg 20 = 0 := by rw [hs6_pres 20 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, h20]
      have hs6_21 : s6.reg 21 = 1 := by rw [hs6_pres 21 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs5_r21
      have hs6_22 : s6.reg 22 = 2 := by rw [hs6_pres 22 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs5_r22
      have hs6_23 : s6.reg 23 = 4 := by rw [hs6_pres 23 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, h23]
      have hs6_24 : s6.reg 24 = 16 := by rw [hs6_pres 24 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s5, s4, s3, s2, s1, h24]
      let s7 := (s6.write 29 (b * b)).tick (BinOp.mul.cost b b)
      have he_bb : Exec (.bin .mul 29 14 14) s6 s7 := by
        have := Exec.bin .mul 29 14 14 s6; simpa [s7, BinOp.eval, hs6_b, b] using this
      have hc_bb : BinOp.mul.cost b b ≤ U W2 :=
        cost_bin_le (hlen_le_W2 b (by omega)) (hlen_le_W2 b (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (b * b) (by omega))
      have hc_eqsq : (Cond.eq 29 13).cost s7 ≤ U W2 := by
        simp only [Cond.cost, s7, tick_reg, write_reg, show (13 : Nat) ≠ 29 by decide, ↓reduceIte, hs6_13]
        exact cost_cond_le (hlen_le_W2 (b * b) (by omega)) (hlen_le_W2 diff (by omega))
      have hs5_cost_eq : s5.cost = s.cost + (Cond.eq 11 21).cost s + (Cond.lt 9 10).cost s1 +
          BinOp.add.cost a0 t + BinOp.mul.cost a a + BinOp.sub.cost (a * a) (4 * k * N) := by
        simp [s5, s4, s3, s2, s1]
      have hCI_split : (7 * W + 12) * U W2 + (8 * W + 16) * U W2 + 22 * U W2 = CI := by
        change (7 * W + 12) * U W2 + (8 * W + 16) * U W2 + 22 * U W2 = (15 * W + 50) * U W2
        rw [← Nat.add_mul, ← Nat.add_mul]
        have : 7 * W + 12 + (8 * W + 16) + 22 = 15 * W + 50 := by omega
        rw [this]
      have hcosts' : s.cost + (delta + 1 - t + 1) * CI ≤ σ.cost + 2 * U W2 + (delta + 2) * CI := by
        simpa [t, hin] using hcosts
      have hsub_t : (delta + 1 - t + 1) * CI = (delta + 1 - (t + 1) + 1) * CI + CI := by
        have : delta + 1 - t + 1 = (delta + 1 - (t + 1) + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      by_cases hsq : b * b = diff
      · let s8 := ((s7.tick ((Cond.eq 29 13).cost s7)).write 27 (a + b)).tick (BinOp.add.cost a b)
        have he_ab : Exec (.bin .add 27 12 14) (s7.tick ((Cond.eq 29 13).cost s7)) s8 := by
          have := Exec.bin .add 27 12 14 (s7.tick ((Cond.eq 29 13).cost s7))
          simpa [s8, s7, BinOp.eval, hs6_12, hs6_b, b] using this
        have hab_le : a + b ≤ 6 * N := by omega
        have hc_ab : BinOp.add.cost a b ≤ U W2 :=
          cost_bin_le (hlen_le_W2 a (by omega)) (hlen_le_W2 b (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (a + b) (by omega))
        have hs8_20 : s8.reg 20 = 0 := by simp [s8, s7, hs6_20]
        have hs8_27 : s8.reg 27 = a + b := by simp [s8, s7]
        have hs8_0 : s8.reg 0 = N := by simp [s8, s7, hs6_0]
        obtain ⟨s9, he_gcd, hs9_g, hs9_pres, hs9_cost⟩ :=
          gcdStmt_spec 27 0 15 W s8
            (by intro h; rcases h with h|h|h|h|h <;> omega)
            (by intro h; rcases h with h|h|h|h|h <;> omega)
            (by intro h; rcases h with h|h|h|h|h <;> omega)
            (by decide) hs8_20 hW2
            (by rw [hs8_27]; exact hlen_le_W (a + b) (by omega))
            (by rw [hs8_0]; exact hlenN)
        rw [hs8_27, hs8_0] at hs9_g
        let g := Nat.gcd (a + b) N
        have hg_le : g ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (a + b) N)
        have hs9_cost_W2 : s9.cost ≤ s8.cost + (8 * W + 16) * U W2 :=
          Nat.le_trans hs9_cost (Nat.add_le_add_left (Nat.mul_le_mul_left _ hUW) _)
        have hs9_0 : s9.reg 0 = N := by rw [hs9_pres 0 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs8_0
        have hs9_1 : s9.reg 1 = 0 := by rw [hs9_pres 1 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_1]
        have hs9_2 : s9.reg 2 = B := by rw [hs9_pres 2 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_2]
        have hs9_5 : s9.reg 5 = 1 := by rw [hs9_pres 5 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_5]
        have hs9_6 : s9.reg 6 = k := by rw [hs9_pres 6 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_6]
        have hs9_7 : s9.reg 7 = 4 * k * N := by rw [hs9_pres 7 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_7]
        have hs9_8 : s9.reg 8 = a0 := by rw [hs9_pres 8 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_8]
        have hs9_9 : s9.reg 9 = delta := by rw [hs9_pres 9 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_9]
        have hs9_10 : s9.reg 10 = t := by rw [hs9_pres 10 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_10]
        have hs9_11 : s9.reg 11 = 1 := by rw [hs9_pres 11 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_11]
        have hs9_20 : s9.reg 20 = 0 := by rw [hs9_pres 20 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs8_20
        have hs9_21 : s9.reg 21 = 1 := by rw [hs9_pres 21 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_21]
        have hs9_22 : s9.reg 22 = 2 := by rw [hs9_pres 22 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_22]
        have hs9_23 : s9.reg 23 = 4 := by rw [hs9_pres 23 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_23]
        have hs9_24 : s9.reg 24 = 16 := by rw [hs9_pres 24 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s8, s7, hs6_24]
        have hc_g1 : (Cond.lt 21 15).cost s9 ≤ U W2 := by
          simp only [Cond.cost, hs9_21, hs9_g]; exact cost_cond_le hlen1 (hlen_le_W2 g (by omega))
        by_cases hg1 : 1 < g
        · let s10 := s9.tick ((Cond.lt 21 15).cost s9)
          have hc_gN : (Cond.lt 15 0).cost s10 ≤ U W2 := by
            simp only [Cond.cost, s10, tick_reg, hs9_g, hs9_0]; exact cost_cond_le (hlen_le_W2 g (by omega)) hlenN_W2
          by_cases hgN : g < N
          · let s11 := ((((s10.tick ((Cond.lt 15 0).cost s10)).write 1 g).tick (1 + 2 * len g)).write 11 0).tick (1 + len 0)
            let s12 := (s11.write 5 0).tick (1 + len 0)
            have he_tail : Exec (.ite (.lt 21 15) (.ite (.lt 15 0) (.seq (.copy 1 15) (.seq (.const 11 0) (.const 5 0))) (.bin .add 10 10 21)) (.bin .add 10 10 21)) s9 s12 := by
              apply Exec.iteT (by simp [Cond.eval, hs9_21, hs9_g, g, hg1])
              apply Exec.iteT (by simp [Cond.eval, hs9_g, hs9_0, g, hgN])
              apply Exec.seq
              · have := Exec.copy 1 15 (s10.tick ((Cond.lt 15 0).cost s10))
                simpa [s10, hs9_g] using this
              · exact Exec.seq (Exec.const 11 0 _) (Exec.const 5 0 _)
            have he_full : Exec lehmanInnerBody s1 s12 :=
              Exec.iteF (by simp [s1, Cond.eval, hr9s, t, hdt])
                (Exec.seq he_a (Exec.seq he_aa (Exec.seq he_diff (Exec.seq he_sq (Exec.seq he_bb
                  (Exec.iteT (by simp [s7, Cond.eval, hs6_13, hsq])
                    (Exec.seq he_ab (Exec.seq he_gcd he_tail))))))))
            have hc_cp : 1 + 2 * len g ≤ U W2 := cost_copy_le (hlen_le_W2 g (by omega))
            have hc_k0 : 1 + len 0 ≤ U W2 := cost_const_le hlen0
            refine ⟨s12, he_full, ?_, ?_⟩
            · refine ⟨⟨by simp [s12, s11, s10, hs9_0], by simp [s12, s11, s10, hs9_20],
                       by simp [s12, s11, s10, hs9_21], by simp [s12, s11, s10, hs9_22],
                       by simp [s12, s11, s10, hs9_23], by simp [s12, s11, s10, hs9_24]⟩,
                      by simp [s12, s11, s10, hs9_2], by simp [s12, s11, s10, hs9_6],
                      by simp [s12, s11, s10, hs9_7], by simp [s12, s11, s10, hs9_8],
                      by simp [s12, s11, s10, hs9_9], by simp [s12, s11, s10, hs9_10]; omega,
                      Or.inr (by simp [s12, s11, s10]), fun h => by simp [s12, s11, s10] at h,
                      fun _ => Or.inl ⟨by simp [s12, s11, s10], by simp [s12, s11, s10]; exact hg1,
                        by simp [s12, s11, s10]; exact hgN, by simp [s12, s11, s10]; exact Nat.gcd_dvd_right _ N⟩, ?_⟩
              have hr10 : s12.reg 10 = t := by simp [s12, s11, s10, hs9_10]
              have hr11 : s12.reg 11 = 0 := by simp [s12, s11, s10]
              have hcs12 : s12.cost = s9.cost + (Cond.lt 21 15).cost s9 + (Cond.lt 15 0).cost s10 +
                  (1 + 2 * len g) + (1 + len 0) + (1 + len 0) := by simp [s12, s11, s10]
              have hcs8 : s8.cost = s6.cost + BinOp.mul.cost b b + (Cond.eq 29 13).cost s7 + BinOp.add.cost a b := by
                simp [s8, s7]
              rw [hr10, hr11, hcs12]
              have hmul : (delta + 1 - t + 1) * CI = (delta + 1 - t + 0) * CI + CI := by
                simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
              omega
            · simp only [V]
              have hr10 : s12.reg 10 = t := by simp [s12, s11, s10, hs9_10]
              have hr11 : s12.reg 11 = 0 := by simp [s12, s11, s10]
              rw [hr10, hr11, hin]; change delta + 1 - t + 0 < delta + 1 - t + 1; omega
          · let s11 := ((s10.tick ((Cond.lt 15 0).cost s10)).write 10 (t + 1)).tick (BinOp.add.cost t 1)
            have he_tail : Exec (.ite (.lt 21 15) (.ite (.lt 15 0) (.seq (.copy 1 15) (.seq (.const 11 0) (.const 5 0))) (.bin .add 10 10 21)) (.bin .add 10 10 21)) s9 s11 := by
              apply Exec.iteT (by simp [Cond.eval, hs9_21, hs9_g, g, hg1])
              apply Exec.iteF (by simp [Cond.eval, hs9_g, hs9_0, g, hgN])
              have := Exec.bin .add 10 10 21 (s10.tick ((Cond.lt 15 0).cost s10))
              simpa [s11, s10, BinOp.eval, hs9_10, hs9_21] using this
            have he_full : Exec lehmanInnerBody s1 s11 :=
              Exec.iteF (by simp [s1, Cond.eval, hr9s, t, hdt])
                (Exec.seq he_a (Exec.seq he_aa (Exec.seq he_diff (Exec.seq he_sq (Exec.seq he_bb
                  (Exec.iteT (by simp [s7, Cond.eval, hs6_13, hsq])
                    (Exec.seq he_ab (Exec.seq he_gcd he_tail))))))))
            have hc_t1 : BinOp.add.cost t 1 ≤ U W2 :=
              cost_bin_le (hlen_le_W2 t (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le_W2 (t + 1) (by omega))
            refine ⟨s11, he_full, ?_, ?_⟩
            · refine ⟨⟨by simp [s11, s10, hs9_0], by simp [s11, s10, hs9_20],
                       by simp [s11, s10, hs9_21], by simp [s11, s10, hs9_22],
                       by simp [s11, s10, hs9_23], by simp [s11, s10, hs9_24]⟩,
                      by simp [s11, s10, hs9_2], by simp [s11, s10, hs9_6],
                      by simp [s11, s10, hs9_7], by simp [s11, s10, hs9_8],
                      by simp [s11, s10, hs9_9], by simp [s11, s10]; omega,
                      Or.inl (by simp [s11, s10, hs9_11]), ?_, fun h => by simp [s11, s10, hs9_11] at h, ?_⟩
              · intro _
                refine ⟨by simp [s11, s10, hs9_1], by simp [s11, s10, hs9_5], fun s0 hs0 hhit => ?_⟩
                simp [s11, s10] at hs0
                by_cases hse : s0 = t
                · subst hse; exact hgN hhit.2.2
                · exact hnohit s0 (by omega) hhit
              · have hr10 : s11.reg 10 = t + 1 := by simp [s11, s10]
                have hr11 : s11.reg 11 = 1 := by simp [s11, s10, hs9_11]
                have hcs11 : s11.cost = s9.cost + (Cond.lt 21 15).cost s9 + (Cond.lt 15 0).cost s10 +
                    BinOp.add.cost t 1 := by simp [s11, s10]
                have hcs8 : s8.cost = s6.cost + BinOp.mul.cost b b + (Cond.eq 29 13).cost s7 + BinOp.add.cost a b := by
                  simp [s8, s7]
                rw [hr10, hr11, hcs11]; omega
            · simp only [V]
              have hr10 : s11.reg 10 = t + 1 := by simp [s11, s10]
              have hr11 : s11.reg 11 = 1 := by simp [s11, s10, hs9_11]
              rw [hr10, hr11, hin]; change delta + 1 - (t + 1) + 1 < delta + 1 - t + 1; omega
        · let s10 := ((s9.tick ((Cond.lt 21 15).cost s9)).write 10 (t + 1)).tick (BinOp.add.cost t 1)
          have he_tail : Exec (.ite (.lt 21 15) (.ite (.lt 15 0) (.seq (.copy 1 15) (.seq (.const 11 0) (.const 5 0))) (.bin .add 10 10 21)) (.bin .add 10 10 21)) s9 s10 := by
            apply Exec.iteF (by simp [Cond.eval, hs9_21, hs9_g, g, hg1])
            have := Exec.bin .add 10 10 21 (s9.tick ((Cond.lt 21 15).cost s9))
            simpa [s10, BinOp.eval, hs9_10, hs9_21] using this
          have he_full : Exec lehmanInnerBody s1 s10 :=
            Exec.iteF (by simp [s1, Cond.eval, hr9s, t, hdt])
              (Exec.seq he_a (Exec.seq he_aa (Exec.seq he_diff (Exec.seq he_sq (Exec.seq he_bb
                (Exec.iteT (by simp [s7, Cond.eval, hs6_13, hsq])
                  (Exec.seq he_ab (Exec.seq he_gcd he_tail))))))))
          have hc_t1 : BinOp.add.cost t 1 ≤ U W2 :=
            cost_bin_le (hlen_le_W2 t (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le_W2 (t + 1) (by omega))
          refine ⟨s10, he_full, ?_, ?_⟩
          · refine ⟨⟨by simp [s10, hs9_0], by simp [s10, hs9_20],
                     by simp [s10, hs9_21], by simp [s10, hs9_22],
                     by simp [s10, hs9_23], by simp [s10, hs9_24]⟩,
                    by simp [s10, hs9_2], by simp [s10, hs9_6],
                    by simp [s10, hs9_7], by simp [s10, hs9_8],
                    by simp [s10, hs9_9], by simp [s10]; omega,
                    Or.inl (by simp [s10, hs9_11]), ?_, fun h => by simp [s10, hs9_11] at h, ?_⟩
            · intro _
              refine ⟨by simp [s10, hs9_1], by simp [s10, hs9_5], fun s0 hs0 hhit => ?_⟩
              simp [s10] at hs0
              by_cases hse : s0 = t
              · subst hse; exact hg1 hhit.2.1
              · exact hnohit s0 (by omega) hhit
            · have hr10 : s10.reg 10 = t + 1 := by simp [s10]
              have hr11 : s10.reg 11 = 1 := by simp [s10, hs9_11]
              have hcs10 : s10.cost = s9.cost + (Cond.lt 21 15).cost s9 + BinOp.add.cost t 1 := by simp [s10]
              have hcs8 : s8.cost = s6.cost + BinOp.mul.cost b b + (Cond.eq 29 13).cost s7 + BinOp.add.cost a b := by
                simp [s8, s7]
              rw [hr10, hr11, hcs10]; omega
          · simp only [V]
            have hr10 : s10.reg 10 = t + 1 := by simp [s10]
            have hr11 : s10.reg 11 = 1 := by simp [s10, hs9_11]
            rw [hr10, hr11, hin]; change delta + 1 - (t + 1) + 1 < delta + 1 - t + 1; omega
      · let s8 := ((s7.tick ((Cond.eq 29 13).cost s7)).write 10 (t + 1)).tick (BinOp.add.cost t 1)
        have he_full : Exec lehmanInnerBody s1 s8 :=
          Exec.iteF (by simp [s1, Cond.eval, hr9s, t, hdt])
            (Exec.seq he_a (Exec.seq he_aa (Exec.seq he_diff (Exec.seq he_sq (Exec.seq he_bb
              (Exec.iteF (by simp [s7, Cond.eval, hs6_13, hsq])
                (by have := Exec.bin .add 10 10 21 (s7.tick ((Cond.eq 29 13).cost s7))
                    simpa [s8, s7, BinOp.eval, hs6_10, hs6_21] using this)))))))
        have hc_t1 : BinOp.add.cost t 1 ≤ U W2 :=
          cost_bin_le (hlen_le_W2 t (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le_W2 (t + 1) (by omega))
        refine ⟨s8, he_full, ?_, ?_⟩
        · refine ⟨⟨by simp [s8, s7, hs6_0], by simp [s8, s7, hs6_20],
                   by simp [s8, s7, hs6_21], by simp [s8, s7, hs6_22],
                   by simp [s8, s7, hs6_23], by simp [s8, s7, hs6_24]⟩,
                  by simp [s8, s7, hs6_2], by simp [s8, s7, hs6_6],
                  by simp [s8, s7, hs6_7], by simp [s8, s7, hs6_8],
                  by simp [s8, s7, hs6_9], by simp [s8, s7]; omega,
                  Or.inl (by simp [s8, s7, hs6_11]), ?_, fun h => by simp [s8, s7, hs6_11] at h, ?_⟩
          · intro _
            refine ⟨by simp [s8, s7, hs6_1], by simp [s8, s7, hs6_5], fun s0 hs0 hhit => ?_⟩
            simp [s8, s7] at hs0
            by_cases hse : s0 = t
            · subst hse; exact hsq hhit.1
            · exact hnohit s0 (by omega) hhit
          · have hr10 : s8.reg 10 = t + 1 := by simp [s8, s7]
            have hr11 : s8.reg 11 = 1 := by simp [s8, s7, hs6_11]
            have hcs8 : s8.cost = s6.cost + BinOp.mul.cost b b + (Cond.eq 29 13).cost s7 + BinOp.add.cost t 1 := by
              simp [s8, s7]
            rw [hr10, hr11, hcs8]; omega
        · simp only [V]
          have hr10 : s8.reg 10 = t + 1 := by simp [s8, s7]
          have hr11 : s8.reg 11 = 1 := by simp [s8, s7, hs6_11]
          rw [hr10, hr11, hin]; change delta + 1 - (t + 1) + 1 < delta + 1 - t + 1; omega
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.eq 11 21) lehmanInnerBody Inv V hstep σ0 hInv0
  rcases hτ with ⟨hfixτ, hr2τ, hr6τ, _, _, _, _, hin01, _, hin0, hcostτ⟩
  have hin_zero : τ.reg 11 = 0 := by
    rcases hin01 with h1 | h0
    · exfalso; simp [Cond.eval, h1, hfixτ.2.2.1] at hτc
    · exact h0
  let σf := τ.tick ((Cond.eq 11 21).cost τ)
  have hfull : Exec lehmanInnerStmt σ σf := by
    unfold lehmanInnerStmt
    cases hinit_exec with
    | seq ha hb => exact Exec.seq ha (Exec.seq hb hτe)
  have hc_exit : (Cond.eq 11 21).cost τ ≤ U W2 := by
    simp only [Cond.cost, hin_zero, hfixτ.2.2.1]; exact cost_cond_le hlen0 hlen1
  refine ⟨σf, hfull, hfixτ, hr2τ, hr6τ, hin0 hin_zero, ?_⟩
  change σf.cost ≤ σ.cost + 4 * U W2 + (delta + 2) * CI
  have hcf : σf.cost = τ.cost + (Cond.eq 11 21).cost τ := rfl
  have hcostτ' : τ.cost ≤ σ.cost + 2 * U W2 + (delta + 2) * CI :=
    Nat.le_trans (Nat.le_add_right _ _) hcostτ
  omega

theorem lehmanOuterLoop_spec (N B : Nat) (σ : State)
    (hN2 : 2 ≤ N) (hB1 : 1 ≤ B) (hB_lo : B * B * B ≤ N)
    (hfix : FixedRegs N σ) (hr1 : σ.reg 1 = 0) (hr2 : σ.reg 2 = B)
    (hr5 : σ.reg 5 = 1) (hr6 : σ.reg 6 = 1) :
    let W := 2 * len N + 6
    let W2 := 2 * W + 2
    let CI := (15 * W + 50) * U W2
    let CO := (14 * W + 50) * U W2 + CI
    ∃ σ', Exec (.loop (.eq 5 21) lehmanOuterBody) σ σ' ∧
      1 < σ'.reg 1 ∧ σ'.reg 1 ≤ N ∧ σ'.reg 1 ∣ N ∧
      (σ'.reg 1 = N → ∀ j, 1 ≤ j → j ≤ B → ∀ s0, s0 ≤ Nat.sqrt (N / (16 * j * B * B)) →
        ¬ LehmanHit N j (ceilSqrt (4 * j * N)) s0) ∧
      σ'.cost ≤ σ.cost + 6 * U W2 + B * CO + innerBudgetSum N B 1 * CI := by
  intro W W2 CI CO
  have hL2 : 2 ≤ len N := two_le_len hN2
  have hW2 : 2 ≤ W := by simp only [W]; omega
  have hBN : B ≤ N := by
    have h1 : B ≤ B * B := Nat.le_mul_self B
    have h2 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hN_sq : N ≤ N * N := Nat.le_mul_self N
  have hlen_le_W : ∀ v, v ≤ 10 * (N * N) → len v ≤ W := by
    intro v hv
    have h1 := len_mono hv; have h2 := len_const_mul_sq_le hN2 (Nat.le_refl 10)
    simp only [W]; omega
  have hlen_le_W2 : ∀ v, v ≤ 10 * (N * N) → len v ≤ W2 := fun v hv =>
    Nat.le_trans (hlen_le_W v hv) (by simp only [W2]; omega)
  have hlen0 : len 0 ≤ W2 := by rw [len_zero]; simp only [W2, W]; omega
  have hlen1 : len 1 ≤ W2 := by rw [len_one]; simp only [W2, W]; omega
  have hlen4 : len 4 ≤ W2 := by rw [len_four]; simp only [W2, W]; omega
  have hlen16 : len 16 ≤ W2 := by rw [len_16]; simp only [W2, W]; omega
  have hlenN : len N ≤ W2 := by simp only [W2, W]; omega
  let Inv : State → Prop := fun s =>
    FixedRegs N s ∧ s.reg 2 = B ∧ 1 ≤ s.reg 6 ∧ s.reg 6 ≤ B + 1 ∧
    (s.reg 5 = 1 ∨ s.reg 5 = 0) ∧
    (s.reg 5 = 1 → s.reg 1 = 0 ∧
      ∀ j, 1 ≤ j → j < s.reg 6 → ∀ s0, s0 ≤ Nat.sqrt (N / (16 * j * B * B)) →
        ¬ LehmanHit N j (ceilSqrt (4 * j * N)) s0) ∧
    (s.reg 5 = 0 →
      1 < s.reg 1 ∧ s.reg 1 ≤ N ∧ s.reg 1 ∣ N ∧
      (s.reg 1 = N → ∀ j, 1 ≤ j → j ≤ B → ∀ s0, s0 ≤ Nat.sqrt (N / (16 * j * B * B)) →
        ¬ LehmanHit N j (ceilSqrt (4 * j * N)) s0)) ∧
    s.cost + s.reg 5 * ((B + 1 - s.reg 6) * CO + innerBudgetSum N B (s.reg 6) * CI + 5 * U W2) ≤
      σ.cost + 5 * U W2 + B * CO + innerBudgetSum N B 1 * CI
  let V : State → Nat := fun s => (B + 1 - s.reg 6) + s.reg 5
  have hInv0 : Inv σ := by
    refine ⟨hfix, hr2, by omega, by omega, Or.inl hr5, ?_, fun h => by omega, ?_⟩
    · intro _; exact ⟨hr1, fun j hj1 hjlt => by omega⟩
    · rw [hr6, hr5, Nat.one_mul]
      have : B + 1 - 1 = B := by omega
      rw [this]; omega
  have hstep : ∀ s, Inv s → (Cond.eq 5 21).eval s = true →
      ∃ s', Exec lehmanOuterBody (s.tick ((Cond.eq 5 21).cost s)) s' ∧ Inv s' ∧ V s' < V s := by
    intro s hI hc
    rcases hI with ⟨hfixs, hr2s, hk1, hkle, hgo01, hgo1, _, hcosts⟩
    rcases hfixs with ⟨h0, h20, h21, h22, h23, h24⟩
    have hgo : s.reg 5 = 1 := by simp only [Cond.eval, decide_eq_true_eq, h21] at hc; exact hc
    obtain ⟨hr1s, hno_prev⟩ := hgo1 hgo
    let k := s.reg 6
    have hc_loop : (Cond.eq 5 21).cost s ≤ U W2 := by
      simp only [Cond.cost, hgo, h21]; exact cost_cond_le hlen1 hlen1
    let s1 := s.tick ((Cond.eq 5 21).cost s)
    have hc_Bk : (Cond.lt 2 6).cost s1 ≤ U W2 := by
      simp only [Cond.cost, s1, tick_reg, hr2s]
      exact cost_cond_le (hlen_le_W2 B (by omega)) (hlen_le_W2 k (by omega))
    by_cases hBk : B < k
    · let s2 := (((s1.tick ((Cond.lt 2 6).cost s1)).write 1 N).tick (1 + 2 * len N)).write 5 0 |>.tick (1 + len 0)
      have he : Exec lehmanOuterBody s1 s2 := by
        apply Exec.iteT (by simp [s1, Cond.eval, hr2s, k, hBk])
        apply Exec.seq
        · have := Exec.copy 1 0 (s1.tick ((Cond.lt 2 6).cost s1))
          simpa [s1, h0] using this
        · exact Exec.const 5 0 _
      have hc_cp : 1 + 2 * len N ≤ U W2 := cost_copy_le hlenN
      have hc_k0 : 1 + len 0 ≤ U W2 := cost_const_le hlen0
      refine ⟨s2, he, ?_, ?_⟩
      · refine ⟨⟨by simp [s2, s1, h0], by simp [s2, s1, h20], by simp [s2, s1, h21],
                 by simp [s2, s1, h22], by simp [s2, s1, h23], by simp [s2, s1, h24]⟩,
                by simp [s2, s1, hr2s], by simp [s2, s1]; omega, by simp [s2, s1]; omega,
                Or.inr (by simp [s2, s1]), fun h => by simp [s2, s1] at h, ?_, ?_⟩
        · intro _
          refine ⟨by simp [s2, s1]; omega, by simp [s2, s1], by simp [s2, s1],
                  fun _ j hj1 hjB => hno_prev j hj1 (by omega)⟩
        · have hr5' : s2.reg 5 = 0 := by simp [s2, s1]
          have hcs2 : s2.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 2 6).cost s1 +
              (1 + 2 * len N) + (1 + len 0) := by simp [s2, s1]
          rw [hr5', Nat.zero_mul, Nat.add_zero, hcs2]
          have hcosts' : s.cost + ((B + 1 - k) * CO + innerBudgetSum N B k * CI + 5 * U W2) ≤
              σ.cost + 5 * U W2 + B * CO + innerBudgetSum N B 1 * CI := by
            simpa [k, hgo, Nat.one_mul] using hcosts
          omega
      · simp only [V]
        have hr5' : s2.reg 5 = 0 := by simp [s2, s1]
        have hr6' : s2.reg 6 = k := by simp [s2, s1, k]
        rw [hr5', hr6', hgo]; change B + 1 - k + 0 < B + 1 - k + 1; omega
    · have hkB : k ≤ B := by omega
      have h4kN_le : 4 * k * N ≤ 4 * (N * N) := by
        have h1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right N (by omega : k ≤ N))
        have h2 : 4 * (k * N) = 4 * k * N := by ac_rfl
        omega
      let s2 := s1.tick ((Cond.lt 2 6).cost s1)
      let s3 := (s2.write 7 (4 * k)).tick (BinOp.mul.cost 4 k)
      let s4 := (s3.write 7 (4 * k * N)).tick (BinOp.mul.cost (4 * k) N)
      have he_4k : Exec (.bin .mul 7 23 6) s2 s3 := by
        have := Exec.bin .mul 7 23 6 s2; simpa [s3, s2, s1, BinOp.eval, h23, k] using this
      have he_4kN : Exec (.bin .mul 7 7 0) s3 s4 := by
        have := Exec.bin .mul 7 7 0 s3; simpa [s4, s3, s2, s1, BinOp.eval, h0] using this
      have hc_4k : BinOp.mul.cost 4 k ≤ U W2 :=
        cost_bin_le hlen4 (hlen_le_W2 k (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (4 * k) (by omega))
      have hc_4kN : BinOp.mul.cost (4 * k) N ≤ U W2 :=
        cost_bin_le (hlen_le_W2 (4 * k) (by omega)) hlenN (by simp [BinOp.eval]; exact hlen_le_W2 (4 * k * N) (by omega))
      have hs4_7 : s4.reg 7 = 4 * k * N := by simp [s4, s3, s2, s1]
      have hs4_21 : s4.reg 21 = 1 := by simp [s4, s3, s2, s1, h21]
      have hs4_22 : s4.reg 22 = 2 := by simp [s4, s3, s2, s1, h22]
      obtain ⟨s5, he_sq1, hs5_8, hs5_pres, hs5_cost⟩ :=
        isqrtStmt_spec 7 8 W s4 (by intro h; rcases h with h|h|h|h|h <;> omega)
          (by intro h; rcases h with h|h|h|h|h <;> omega) (by decide) (by decide) (by decide)
          hs4_21 hs4_22 hW2 (by rw [hs4_7]; exact hlen_le_W (4 * k * N + 1) (by omega))
      rw [hs4_7] at hs5_8
      change s5.cost ≤ s4.cost + (7 * W + 12) * U W2 at hs5_cost
      let sq0 := Nat.sqrt (4 * k * N)
      have hsq0_le : sq0 ≤ 2 * N := by
        apply sqrt_le_of_le_sq
        have : (2 * N) * (2 * N) = 4 * (N * N) := by have : 2 * 2 = 4 := rfl; rw [← this]; ac_rfl
        omega
      have hsq02_le : sq0 * sq0 ≤ 4 * (N * N) := by
        have h1 := Nat.mul_le_mul hsq0_le hsq0_le
        have h2 : (2 * N) * (2 * N) = 4 * (N * N) := by have : 2 * 2 = 4 := rfl; rw [← this]; ac_rfl
        omega
      have hs5_0 : s5.reg 0 = N := by rw [hs5_pres 0 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, h0]
      have hs5_1 : s5.reg 1 = 0 := by rw [hs5_pres 1 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, hr1s]
      have hs5_2 : s5.reg 2 = B := by rw [hs5_pres 2 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, hr2s]
      have hs5_5 : s5.reg 5 = 1 := by rw [hs5_pres 5 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, hgo]
      have hs5_6 : s5.reg 6 = k := by rw [hs5_pres 6 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, k]
      have hs5_7 : s5.reg 7 = 4 * k * N := by rw [hs5_pres 7 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs4_7
      have hs5_20 : s5.reg 20 = 0 := by rw [hs5_pres 20 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, h20]
      have hs5_21 : s5.reg 21 = 1 := by rw [hs5_pres 21 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs4_21
      have hs5_22 : s5.reg 22 = 2 := by rw [hs5_pres 22 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs4_22
      have hs5_23 : s5.reg 23 = 4 := by rw [hs5_pres 23 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, h23]
      have hs5_24 : s5.reg 24 = 16 := by rw [hs5_pres 24 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s4, s3, s2, s1, h24]
      let s6 := (s5.write 29 (sq0 * sq0)).tick (BinOp.mul.cost sq0 sq0)
      have he_sq02 : Exec (.bin .mul 29 8 8) s5 s6 := by
        have := Exec.bin .mul 29 8 8 s5; simpa [s6, BinOp.eval, hs5_8, sq0] using this
      have hc_sq02 : BinOp.mul.cost sq0 sq0 ≤ U W2 :=
        cost_bin_le (hlen_le_W2 sq0 (by omega)) (hlen_le_W2 sq0 (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (sq0 * sq0) (by omega))
      have hceil_step : ∃ s7, Exec (.ite (.lt 29 7) (.bin .add 8 8 21) .skip) s6 s7 ∧
          FixedRegs N s7 ∧ s7.reg 1 = 0 ∧ s7.reg 2 = B ∧ s7.reg 5 = 1 ∧ s7.reg 6 = k ∧
          s7.reg 7 = 4 * k * N ∧ s7.reg 8 = ceilSqrt (4 * k * N) ∧ s7.cost ≤ s6.cost + 2 * U W2 := by
        have hc_lt : (Cond.lt 29 7).cost s6 ≤ U W2 := by
          simp only [Cond.cost, s6, tick_reg, write_reg, show (7 : Nat) ≠ 29 by decide, ↓reduceIte, hs5_7]
          exact cost_cond_le (hlen_le_W2 (sq0 * sq0) (by omega)) (hlen_le_W2 (4 * k * N) (by omega))
        by_cases hlt : sq0 * sq0 < 4 * k * N
        · let s7 := ((s6.tick ((Cond.lt 29 7).cost s6)).write 8 (sq0 + 1)).tick (BinOp.add.cost sq0 1)
          have he : Exec (.ite (.lt 29 7) (.bin .add 8 8 21) .skip) s6 s7 := by
            apply Exec.iteT (by simp [s6, Cond.eval, hs5_7, hlt])
            have := Exec.bin .add 8 8 21 (s6.tick ((Cond.lt 29 7).cost s6))
            simpa [s7, s6, BinOp.eval, hs5_8, hs5_21, sq0] using this
          have hc_add : BinOp.add.cost sq0 1 ≤ U W2 :=
            cost_bin_le (hlen_le_W2 sq0 (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le_W2 (sq0 + 1) (by omega))
          refine ⟨s7, he, ⟨by simp [s7, s6, hs5_0], by simp [s7, s6, hs5_20], by simp [s7, s6, hs5_21],
            by simp [s7, s6, hs5_22], by simp [s7, s6, hs5_23], by simp [s7, s6, hs5_24]⟩,
            by simp [s7, s6, hs5_1], by simp [s7, s6, hs5_2], by simp [s7, s6, hs5_5],
            by simp [s7, s6, hs5_6], by simp [s7, s6, hs5_7],
            by simp [s7, ceilSqrt, sq0, hlt], ?_⟩
          have hcs7 : s7.cost = s6.cost + (Cond.lt 29 7).cost s6 + BinOp.add.cost sq0 1 := by simp [s7]
          omega
        · let s7 := (s6.tick ((Cond.lt 29 7).cost s6)).tick 1
          have he : Exec (.ite (.lt 29 7) (.bin .add 8 8 21) .skip) s6 s7 :=
            Exec.iteF (by simp [s6, Cond.eval, hs5_7, hlt]) (Exec.skip _)
          have hc_sk : 1 ≤ U W2 := by unfold U; omega
          refine ⟨s7, he, ⟨by simp [s7, s6, hs5_0], by simp [s7, s6, hs5_20], by simp [s7, s6, hs5_21],
            by simp [s7, s6, hs5_22], by simp [s7, s6, hs5_23], by simp [s7, s6, hs5_24]⟩,
            by simp [s7, s6, hs5_1], by simp [s7, s6, hs5_2], by simp [s7, s6, hs5_5],
            by simp [s7, s6, hs5_6], by simp [s7, s6, hs5_7],
            by simp [s7, s6, hs5_8, ceilSqrt, sq0, hlt], ?_⟩
          have hcs7 : s7.cost = s6.cost + (Cond.lt 29 7).cost s6 + 1 := by simp [s7]
          omega
      obtain ⟨s7, he_ceil, hfix7, hs7_1, hs7_2, hs7_5, hs7_6, hs7_7, hs7_8, hs7_cost⟩ := hceil_step
      have h16kBB_le : 16 * k * B * B ≤ 16 * N := by
        have h1 : k * B * B ≤ B * B * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right B hkB)
        have h2 : 16 * k * B * B = 16 * (k * B * B) := by ac_rfl
        omega
      have h16N_le : 16 * N ≤ 10 * (N * N) := by
        have h3 := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right N hN2)
        have h4 : 8 * (2 * N) = 16 * N := by omega
        omega
      let s8 := (s7.write 28 (16 * k)).tick (BinOp.mul.cost 16 k)
      let s9 := (s8.write 28 (16 * k * B)).tick (BinOp.mul.cost (16 * k) B)
      let s10 := (s9.write 28 (16 * k * B * B)).tick (BinOp.mul.cost (16 * k * B) B)
      let s11 := (s10.write 26 (N / (16 * k * B * B))).tick (BinOp.div.cost N (16 * k * B * B))
      have he_d1 : Exec (.bin .mul 28 24 6) s7 s8 := by
        have := Exec.bin .mul 28 24 6 s7; simpa [s8, BinOp.eval, hfix7.2.2.2.2.2, hs7_6] using this
      have he_d2 : Exec (.bin .mul 28 28 2) s8 s9 := by
        have := Exec.bin .mul 28 28 2 s8; simpa [s9, s8, BinOp.eval, hs7_2] using this
      have he_d3 : Exec (.bin .mul 28 28 2) s9 s10 := by
        have := Exec.bin .mul 28 28 2 s9; simpa [s10, s9, s8, BinOp.eval, hs7_2] using this
      have he_q : Exec (.bin .div 26 0 28) s10 s11 := by
        have := Exec.bin .div 26 0 28 s10; simpa [s11, s10, s9, s8, BinOp.eval, hfix7.1] using this
      have h16k_le : 16 * k ≤ 16 * k * B * B := by
        have h1 : 16 * k ≤ 16 * k * B := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
      have h16kB_le : 16 * k * B ≤ 16 * k * B * B := Nat.le_mul_of_pos_right _ (by omega)
      have hq_le : N / (16 * k * B * B) ≤ N := Nat.div_le_self N _
      have hc_d1 : BinOp.mul.cost 16 k ≤ U W2 :=
        cost_bin_le hlen16 (hlen_le_W2 k (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (16 * k) (by omega))
      have hc_d2 : BinOp.mul.cost (16 * k) B ≤ U W2 :=
        cost_bin_le (hlen_le_W2 (16 * k) (by omega)) (hlen_le_W2 B (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (16 * k * B) (by omega))
      have hc_d3 : BinOp.mul.cost (16 * k * B) B ≤ U W2 :=
        cost_bin_le (hlen_le_W2 (16 * k * B) (by omega)) (hlen_le_W2 B (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 (16 * k * B * B) (by omega))
      have hc_q : BinOp.div.cost N (16 * k * B * B) ≤ U W2 :=
        cost_bin_le hlenN (hlen_le_W2 (16 * k * B * B) (by omega)) (by simp [BinOp.eval]; exact hlen_le_W2 _ (by omega))
      have hs11_26 : s11.reg 26 = N / (16 * k * B * B) := by simp [s11, s10, s9, s8]
      have hs11_21 : s11.reg 21 = 1 := by simp [s11, s10, s9, s8, hfix7.2.2.1]
      have hs11_22 : s11.reg 22 = 2 := by simp [s11, s10, s9, s8, hfix7.2.2.2.1]
      obtain ⟨s12, he_sq2, hs12_9, hs12_pres, hs12_cost⟩ :=
        isqrtStmt_spec 26 9 W s11 (by intro h; rcases h with h|h|h|h|h <;> omega)
          (by intro h; rcases h with h|h|h|h|h <;> omega) (by decide) (by decide) (by decide)
          hs11_21 hs11_22 hW2 (by rw [hs11_26]; exact hlen_le_W _ (by omega))
      rw [hs11_26] at hs12_9
      change s12.cost ≤ s11.cost + (7 * W + 12) * U W2 at hs12_cost
      have hfix12 : FixedRegs N s12 :=
        ⟨by rw [hs12_pres 0 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hfix7.1],
         by rw [hs12_pres 20 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hfix7.2.1],
         by rw [hs12_pres 21 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs11_21,
         by rw [hs12_pres 22 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hs11_22,
         by rw [hs12_pres 23 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hfix7.2.2.2.2.1],
         by rw [hs12_pres 24 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hfix7.2.2.2.2.2]⟩
      have hs12_1 : s12.reg 1 = 0 := by rw [hs12_pres 1 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_1]
      have hs12_2 : s12.reg 2 = B := by rw [hs12_pres 2 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_2]
      have hs12_5 : s12.reg 5 = 1 := by rw [hs12_pres 5 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_5]
      have hs12_6 : s12.reg 6 = k := by rw [hs12_pres 6 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_6]
      have hs12_7 : s12.reg 7 = 4 * k * N := by rw [hs12_pres 7 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_7]
      have hs12_8 : s12.reg 8 = ceilSqrt (4 * k * N) := by rw [hs12_pres 8 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; simp [s11, s10, s9, s8, hs7_8]
      obtain ⟨s13, he_in, hfix13, hs13_2, hs13_6, hs13_res, hs13_cost⟩ :=
        lehmanInnerStmt_spec N B k s12 hN2 hB1 hBN hk1 hkB hfix12 hs12_1 hs12_2 hs12_5 hs12_6 hs12_7 hs12_8 hs12_9
      change s13.cost ≤ s12.cost + 4 * U W2 + (Nat.sqrt (N / (16 * k * B * B)) + 2) * CI at hs13_cost
      have hbud_unfold : innerBudgetSum N B k = (Nat.sqrt (N / (16 * k * B * B)) + 1) + innerBudgetSum N B (k + 1) := by
        conv => lhs; unfold innerBudgetSum; simp only [hkB, ↓reduceDIte]
      have hcosts' : s.cost + ((B + 1 - k) * CO + innerBudgetSum N B k * CI + 5 * U W2) ≤
          σ.cost + 5 * U W2 + B * CO + innerBudgetSum N B 1 * CI := by simpa [k, hgo, Nat.one_mul] using hcosts
      have hsub_k : (B + 1 - k) * CO = (B + 1 - (k + 1)) * CO + CO := by
        have : B + 1 - k = (B + 1 - (k + 1)) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hCO_split : (7 * W + 12) * U W2 + (7 * W + 12) * U W2 + 26 * U W2 + CI = CO := by
        change (7 * W + 12) * U W2 + (7 * W + 12) * U W2 + 26 * U W2 + CI = (14 * W + 50) * U W2 + CI
        rw [← Nat.add_mul, ← Nat.add_mul]
        have : 7 * W + 12 + (7 * W + 12) + 26 = 14 * W + 50 := by omega
        rw [this]
      have hcs4 : s4.cost = s.cost + (Cond.eq 5 21).cost s + (Cond.lt 2 6).cost s1 +
          BinOp.mul.cost 4 k + BinOp.mul.cost (4 * k) N := by simp [s4, s3, s2, s1]
      have hcs6 : s6.cost = s5.cost + BinOp.mul.cost sq0 sq0 := rfl
      have hcs11 : s11.cost = s7.cost + BinOp.mul.cost 16 k + BinOp.mul.cost (16 * k) B +
          BinOp.mul.cost (16 * k * B) B + BinOp.div.cost N (16 * k * B * B) := by simp [s11, s10, s9, s8]
      have hdel_split : (Nat.sqrt (N / (16 * k * B * B)) + 2) * CI =
          (Nat.sqrt (N / (16 * k * B * B)) + 1) * CI + CI := by
        have : Nat.sqrt (N / (16 * k * B * B)) + 2 = (Nat.sqrt (N / (16 * k * B * B)) + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      rcases hs13_res with ⟨hs13_5, hs13_1gt, hs13_1lt, hs13_1dvd⟩ | ⟨hs13_5, hs13_1z, hs13_nohit⟩
      · let s14 := (s13.tick ((Cond.eq 5 21).cost s13)).tick 1
        have he_tail : Exec (.ite (.eq 5 21) (.bin .add 6 6 21) .skip) s13 s14 :=
          Exec.iteF (by simp [Cond.eval, hs13_5, hfix13.2.2.1]) (Exec.skip _)
        have he_full : Exec lehmanOuterBody s1 s14 :=
          Exec.iteF (by simp [s1, Cond.eval, hr2s, k, hBk])
            (Exec.seq he_4k (Exec.seq he_4kN (Exec.seq he_sq1 (Exec.seq he_sq02
              (Exec.seq he_ceil (Exec.seq he_d1 (Exec.seq he_d2 (Exec.seq he_d3
                (Exec.seq he_q (Exec.seq he_sq2 (Exec.seq he_in he_tail)))))))))))
        have hc_eq5 : (Cond.eq 5 21).cost s13 ≤ U W2 := by
          simp only [Cond.cost, hs13_5, hfix13.2.2.1]; exact cost_cond_le hlen0 hlen1
        have hc_sk : 1 ≤ U W2 := by unfold U; omega
        refine ⟨s14, he_full, ?_, ?_⟩
        · refine ⟨hfix13, hs13_2, by simp [s14, hs13_6]; omega, by simp [s14, hs13_6]; omega,
                  Or.inr hs13_5, fun h => by simp [s14, hs13_5] at h,
                  fun _ => ⟨hs13_1gt, Nat.le_of_lt hs13_1lt, hs13_1dvd, fun h => by simp only [s14, tick_reg] at h; omega⟩, ?_⟩
          have hr5' : s14.reg 5 = 0 := hs13_5
          have hcs14 : s14.cost = s13.cost + (Cond.eq 5 21).cost s13 + 1 := rfl
          rw [hr5', Nat.zero_mul, Nat.add_zero, hcs14]
          rw [hbud_unfold, Nat.add_mul] at hcosts'
          omega
        · simp only [V, s14, tick_reg]; rw [hs13_5, hs13_6, hgo]; change B + 1 - k + 0 < B + 1 - k + 1; omega
      · let s14 := ((s13.tick ((Cond.eq 5 21).cost s13)).write 6 (k + 1)).tick (BinOp.add.cost k 1)
        have he_tail : Exec (.ite (.eq 5 21) (.bin .add 6 6 21) .skip) s13 s14 := by
          apply Exec.iteT (by simp [Cond.eval, hs13_5, hfix13.2.2.1])
          have := Exec.bin .add 6 6 21 (s13.tick ((Cond.eq 5 21).cost s13))
          simpa [s14, BinOp.eval, hs13_6, hfix13.2.2.1] using this
        have he_full : Exec lehmanOuterBody s1 s14 :=
          Exec.iteF (by simp [s1, Cond.eval, hr2s, k, hBk])
            (Exec.seq he_4k (Exec.seq he_4kN (Exec.seq he_sq1 (Exec.seq he_sq02
              (Exec.seq he_ceil (Exec.seq he_d1 (Exec.seq he_d2 (Exec.seq he_d3
                (Exec.seq he_q (Exec.seq he_sq2 (Exec.seq he_in he_tail)))))))))))
        have hc_eq5 : (Cond.eq 5 21).cost s13 ≤ U W2 := by
          simp only [Cond.cost, hs13_5, hfix13.2.2.1]; exact cost_cond_le hlen1 hlen1
        have hc_k1 : BinOp.add.cost k 1 ≤ U W2 :=
          cost_bin_le (hlen_le_W2 k (by omega)) hlen1 (by simp [BinOp.eval]; exact hlen_le_W2 (k + 1) (by omega))
        refine ⟨s14, he_full, ?_, ?_⟩
        · refine ⟨⟨by simp [s14, hfix13.1], by simp [s14, hfix13.2.1], by simp [s14, hfix13.2.2.1],
                   by simp [s14, hfix13.2.2.2.1], by simp [s14, hfix13.2.2.2.2.1], by simp [s14, hfix13.2.2.2.2.2]⟩,
                  by simp [s14, hs13_2], by simp [s14], by simp [s14]; omega,
                  Or.inl (by simp [s14, hs13_5]), ?_, fun h => by simp [s14, hs13_5] at h, ?_⟩
          · intro _
            refine ⟨by simp [s14, hs13_1z], fun j hj1 hjlt => ?_⟩
            simp [s14] at hjlt
            by_cases hje : j = k
            · subst hje; exact hs13_nohit
            · exact hno_prev j hj1 (by omega)
          · have hr5' : s14.reg 5 = 1 := by simp [s14, hs13_5]
            have hr6' : s14.reg 6 = k + 1 := by simp [s14]
            have hcs14 : s14.cost = s13.cost + (Cond.eq 5 21).cost s13 + BinOp.add.cost k 1 := by simp [s14]
            rw [hr5', hr6', Nat.one_mul, hcs14]
            rw [hbud_unfold, Nat.add_mul] at hcosts'
            omega
        · simp only [V]
          have hr5' : s14.reg 5 = 1 := by simp [s14, hs13_5]
          have hr6' : s14.reg 6 = k + 1 := by simp [s14]
          rw [hr5', hr6', hgo]; change B + 1 - (k + 1) + 1 < B + 1 - k + 1; omega
  obtain ⟨τ, hτ, hτc, hτe⟩ := loop_rule (.eq 5 21) lehmanOuterBody Inv V hstep σ hInv0
  rcases hτ with ⟨hfixτ, _, _, _, hgo01, _, hgo0, hcostτ⟩
  have hgo_zero : τ.reg 5 = 0 := by
    rcases hgo01 with h1 | h0
    · exfalso; simp [Cond.eval, h1, hfixτ.2.2.1] at hτc
    · exact h0
  obtain ⟨h1gt, h1le, h1dvd, h1N⟩ := hgo0 hgo_zero
  let σf := τ.tick ((Cond.eq 5 21).cost τ)
  have hc_exit : (Cond.eq 5 21).cost τ ≤ U W2 := by
    simp only [Cond.cost, hgo_zero, hfixτ.2.2.1]; exact cost_cond_le hlen0 hlen1
  refine ⟨σf, hτe, h1gt, h1le, h1dvd, h1N, ?_⟩
  have hcf : σf.cost = τ.cost + (Cond.eq 5 21).cost τ := rfl
  have hcostτ' : τ.cost ≤ σ.cost + 5 * U W2 + B * CO + innerBudgetSum N B 1 * CI :=
    Nat.le_trans (Nat.le_add_right _ _) hcostτ
  omega

-- ============================================================================
-- 7. MASTER THEOREM: QArenaSubmission.result : PolyBound algo 100000 1 9 3
-- ============================================================================

theorem setupStmt_spec (N W : Nat) (tape : Nat → Bool) (hW : 5 ≤ W) :
    ∃ σ1, Exec setupStmt (init N tape) σ1 ∧ FixedRegs N σ1 ∧ σ1.reg 1 = 0 ∧ σ1.cost ≤ 6 * U W := by
  let a0 := init N tape
  let a1 := (a0.write 20 0).tick (1 + len 0)
  let a2 := (a1.write 21 1).tick (1 + len 1)
  let a3 := (a2.write 22 2).tick (1 + len 2)
  let a4 := (a3.write 23 4).tick (1 + len 4)
  let a5 := (a4.write 24 16).tick (1 + len 16)
  let a6 := (a5.write 1 0).tick (1 + len 0)
  have he : Exec setupStmt a0 a6 :=
    Exec.seq (Exec.const 20 0 _) (Exec.seq (Exec.const 21 1 _) (Exec.seq (Exec.const 22 2 _)
      (Exec.seq (Exec.const 23 4 _) (Exec.seq (Exec.const 24 16 _) (Exec.const 1 0 _)))))
  have h0 : a6.reg 0 = N := rfl
  have h20 : a6.reg 20 = 0 := rfl
  have h21 : a6.reg 21 = 1 := rfl
  have h22 : a6.reg 22 = 2 := rfl
  have h23 : a6.reg 23 = 4 := rfl
  have h24 : a6.reg 24 = 16 := rfl
  have h1 : a6.reg 1 = 0 := rfl
  have hc : a6.cost = 19 := by
    change 0 + (1 + len 0) + (1 + len 1) + (1 + len 2) + (1 + len 4) + (1 + len 16) + (1 + len 0) = 19
    decide
  have hUW : 19 ≤ 6 * U W := by unfold U; omega
  exact ⟨a6, he, ⟨h0, h20, h21, h22, h23, h24⟩, h1, by omega⟩

theorem U_W2_le (L : Nat) (hL2 : 2 ≤ L) : U (2 * (2 * L + 6) + 2) ≤ 140 * (L * L) := by
  unfold U
  have hW2 : 2 * (2 * L + 6) + 2 ≤ 11 * L := by omega
  have hsq : (2 * (2 * L + 6) + 2) * (2 * (2 * L + 6) + 2) ≤ (11 * L) * (11 * L) := Nat.mul_le_mul hW2 hW2
  have h121 : (11 * L) * (11 * L) = 121 * (L * L) := by
    have : (11 : Nat) * 11 = 121 := rfl
    rw [← this]; ac_rfl
  have hL2sq : 2 * L ≤ L * L := Nat.mul_le_mul_right L hL2
  omega

theorem cube_bound_100000 (c B N L : Nat) (hB_lo : B * B * B ≤ N)
    (hc : c ≤ 100000 * B * (L * L * L)) : c ^ 3 ≤ 100000 ^ 3 * N ^ 1 * L ^ 9 := by
  have h1 : c ^ 3 ≤ (100000 * B * (L * L * L)) ^ 3 := Nat.pow_le_pow_left hc 3
  have h2 : (100000 * B * (L * L * L)) ^ 3 = 100000 ^ 3 * (B * B * B) * L ^ 9 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h3 : 100000 ^ 3 * (B * B * B) * L ^ 9 ≤ 100000 ^ 3 * N * L ^ 9 :=
    Nat.mul_le_mul_right (L ^ 9) (Nat.mul_le_mul_left (100000 ^ 3) hB_lo)
  rw [Nat.pow_one]
  exact Nat.le_trans h1 (h2 ▸ h3)

theorem result : PolyBound algo 100000 1 9 3 := by
  apply PolyBound.intro (by decide)
  intro N hN tape
  let L := len N
  have hL2 : 2 ≤ L := two_le_len hN
  let W := 2 * L + 6
  let W2 := 2 * W + 2
  have hUW2_le : U W2 ≤ 140 * (L * L) := U_W2_le L hL2
  obtain ⟨σ1, he_setup, hfix1, hσ1_1, hσ1_cost⟩ := setupStmt_spec N W2 tape (by simp only [W2, W]; omega)
  obtain ⟨σ2, he_cbrt, hB_lo, hB_hi, hσ2_pres, hσ2_cost⟩ :=
    cbrtStmt_spec N (L + 1) σ1 hfix1.1 hfix1.2.2.1 hfix1.2.2.2.1 hN (by omega) (len_add_one_le N)
  let B := σ2.reg 2
  change B * B * B ≤ N at hB_lo
  change N < (B + 1) * (B + 1) * (B + 1) at hB_hi
  have hB1 : 1 ≤ B := by
    by_cases hz : B = 0
    · rw [hz] at hB_hi; omega
    · omega
  have hBN : B ≤ N := by
    have h1 : B ≤ B * B := Nat.le_mul_self B
    have h2 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hfix2 : FixedRegs N σ2 :=
    ⟨by rw [hσ2_pres 0 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.1,
     by rw [hσ2_pres 20 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.2.1,
     by rw [hσ2_pres 21 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.2.2.1,
     by rw [hσ2_pres 22 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.2.2.2.1,
     by rw [hσ2_pres 23 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.2.2.2.2.1,
     by rw [hσ2_pres 24 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hfix1.2.2.2.2.2⟩
  have hσ2_1 : σ2.reg 1 = 0 := by
    rw [hσ2_pres 1 (by decide) (by intro h; rcases h with h|h|h|h|h <;> omega)]; exact hσ1_1
  have hU_cb : U (3 * (L + 1) + 2) ≤ U W2 := U_mono (by simp only [W2, W]; omega)
  have hσ2_cost_W2 : σ2.cost ≤ σ1.cost + (8 * L + 20) * U W2 := by
    have h1 := Nat.mul_le_mul_left (8 * (L + 1) + 12) hU_cb
    have h2 : 8 * (L + 1) + 12 = 8 * L + 20 := by omega
    rw [h2] at h1 hσ2_cost; omega
  obtain ⟨σ3, he_td, hfix3, hσ3_2, htd_pos, htd_zero, hσ3_cost⟩ :=
    trialDivStmt_spec N B σ2 hN hB1 hBN hfix2 hσ2_1 rfl
  change σ3.cost ≤ σ2.cost + (B + 3) * (8 * U (L + 2)) at hσ3_cost
  have hU_td : U (L + 2) ≤ U W2 := U_mono (by simp only [W2, W]; omega)
  have hσ3_cost_W2 : σ3.cost ≤ σ2.cost + (B + 3) * (8 * U W2) := by
    have h1 := Nat.mul_le_mul_left (B + 3) (Nat.mul_le_mul_left 8 hU_td)
    omega
  have hcube_bound : ∀ c : Nat, c ≤ 100000 * B * (L * L * L) →
      c ^ 3 ≤ 100000 ^ 3 * N ^ 1 * L ^ 9 := fun c hc => cube_bound_100000 c B N L hB_lo hc
  have hlen0_W2 : len 0 ≤ W2 := by rw [len_zero]; simp only [W2, W]; omega
  have hlen1_W2 : len 1 ≤ W2 := by rw [len_one]; simp only [W2, W]; omega
  have hlenN_W2 : len N ≤ W2 := by simp only [W2, W]; omega
  by_cases htd_hit : σ3.reg 1 = 0
  · let σ4 := (((σ3.tick ((Cond.eq 1 20).cost σ3)).write 6 1).tick (1 + len 1)).write 5 1 |>.tick (1 + len 1)
    have hfix4 : FixedRegs N σ4 :=
      ⟨by simp [σ4, hfix3.1], by simp [σ4, hfix3.2.1], by simp [σ4, hfix3.2.2.1],
       by simp [σ4, hfix3.2.2.2.1], by simp [σ4, hfix3.2.2.2.2.1], by simp [σ4, hfix3.2.2.2.2.2]⟩
    obtain ⟨σ5, he_out, h5_gt1, h5_leN, h5_dvd, h5_nohit, h5_cost⟩ :=
      lehmanOuterLoop_spec N B σ4 hN hB1 hB_lo hfix4 (by simp [σ4, htd_hit]) (by simp [σ4, hσ3_2])
        (by simp [σ4]) (by simp [σ4])
    have he_p2 : Exec lehmanPhaseStmt σ3 σ5 :=
      Exec.iteT (by simp [Cond.eval, htd_hit, hfix3.2.1])
        (Exec.seq (Exec.const 6 1 _) (Exec.seq (Exec.const 5 1 _) he_out))
    refine ⟨σ5, Exec.seq he_setup (Exec.seq he_cbrt (Exec.seq he_td he_p2)), ?_, ?_⟩
    · refine ⟨h5_gt1, h5_dvd, fun hEqN => ?_⟩
      by_cases hpr : NatPrime N
      · exact Nat.prime_def.mpr hpr
      · exfalso
        obtain ⟨k, t, hk1, hkB, ht_le, hhit⟩ := lehman_witness hN hB1 hB_lo hB_hi (htd_zero htd_hit) hpr
        exact h5_nohit hEqN k hk1 hkB t ht_le hhit
    · apply hcube_bound
      have hc_eq : (Cond.eq 1 20).cost σ3 ≤ U W2 := by
        simp only [Cond.cost, htd_hit, hfix3.2.1]; exact cost_cond_le hlen0_W2 hlen0_W2
      have hc_k1 : 1 + len 1 ≤ U W2 := cost_const_le hlen1_W2
      have hcs4 : σ4.cost = σ3.cost + (Cond.eq 1 20).cost σ3 + (1 + len 1) + (1 + len 1) := by simp [σ4]
      have hbud4B : innerBudgetSum N B 1 ≤ 4 * B := innerBudgetSum_le_4B hB1 hB_hi
      let CI := (15 * W + 50) * U W2
      let CO := (14 * W + 50) * U W2 + CI
      change σ5.cost ≤ σ4.cost + 6 * U W2 + B * CO + innerBudgetSum N B 1 * CI at h5_cost
      have hCI_le : CI ≤ (100 * L) * U W2 := by
        apply Nat.mul_le_mul_right; omega
      have hCO_le : CO ≤ (200 * L) * U W2 := by
        have h1 : 14 * W + 50 ≤ 100 * L := by omega
        have h2 := Nat.mul_le_mul_right (U W2) h1
        have h3 : 100 * L * U W2 + 100 * L * U W2 = 200 * L * U W2 := by
          rw [← Nat.add_mul]
          have h200 : 100 * L + 100 * L = 200 * L := by omega
          rw [h200]
        omega
      have hbud_ci : innerBudgetSum N B 1 * CI ≤ 4 * B * (100 * L * U W2) :=
        Nat.mul_le_mul hbud4B hCI_le
      have hB_co : B * CO ≤ B * (200 * L * U W2) := Nat.mul_le_mul_left B hCO_le
      have htd_b : (B + 3) * (8 * U W2) ≤ B * (32 * U W2) := by
        have h1 : B + 3 ≤ 4 * B := by omega
        have h2 := Nat.mul_le_mul_right (8 * U W2) h1
        have h3 : 4 * B * (8 * U W2) = B * (32 * U W2) := by ac_rfl
        omega
      have hsmall : (6 + (8 * L + 20) + 9) * U W2 ≤ B * (40 * L * U W2) := by
        have h1 : 6 + (8 * L + 20) + 9 ≤ 40 * L := by omega
        have h2 := Nat.mul_le_mul_right (U W2) h1
        have h3 : 40 * L * U W2 ≤ B * (40 * L * U W2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h32L : B * (32 * U W2) ≤ B * (16 * L * U W2) :=
        Nat.mul_le_mul_left B (Nat.mul_le_mul_right (U W2) (by omega))
      have htot_U : σ5.cost ≤ 660 * B * L * U W2 := by
        have hadd1 : 4 * B * (100 * L * U W2) = 400 * (B * L * U W2) := by ac_rfl
        have hadd2 : B * (200 * L * U W2) = 200 * (B * L * U W2) := by ac_rfl
        have hadd3 : B * (40 * L * U W2) = 40 * (B * L * U W2) := by ac_rfl
        have hadd4 : B * (16 * L * U W2) = 16 * (B * L * U W2) := by ac_rfl
        have hadd5 : (6 + (8 * L + 20) + 9) * U W2 = 6 * U W2 + (8 * L + 20) * U W2 + 9 * U W2 := by
          rw [Nat.add_mul, Nat.add_mul]
        have h660 : 660 * B * L * U W2 = 660 * (B * L * U W2) := by ac_rfl
        rw [h660]; omega
      calc σ5.cost ≤ 660 * B * L * U W2 := htot_U
        _ ≤ 660 * B * L * (140 * (L * L)) := Nat.mul_le_mul_left _ hUW2_le
        _ = 92400 * B * (L * L * L) := by ac_rfl
        _ ≤ 100000 * B * (L * L * L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (by decide))
  · obtain ⟨hd_gt1, hd_ltN, hd_dvd⟩ := htd_pos htd_hit
    let σ4 := (σ3.tick ((Cond.eq 1 20).cost σ3)).tick 1
    have he_p2 : Exec lehmanPhaseStmt σ3 σ4 :=
      Exec.iteF (by simp [Cond.eval, htd_hit, hfix3.2.1]) (Exec.skip _)
    refine ⟨σ4, Exec.seq he_setup (Exec.seq he_cbrt (Exec.seq he_td he_p2)), ?_, ?_⟩
    · exact ⟨hd_gt1, hd_dvd, fun hEqN => by simp only [σ4, tick_reg] at hEqN; omega⟩
    · apply hcube_bound
      have hc_eq : (Cond.eq 1 20).cost σ3 ≤ U W2 := by
        simp only [Cond.cost, hfix3.2.1]
        exact cost_cond_le (Nat.le_trans (len_mono (by omega : σ3.reg 1 ≤ N)) hlenN_W2) hlen0_W2
      have hc_sk : 1 ≤ U W2 := by unfold U; omega
      have hcs4 : σ4.cost = σ3.cost + (Cond.eq 1 20).cost σ3 + 1 := rfl
      have htd_b : (B + 3) * (8 * U W2) ≤ B * (16 * L * U W2) := by
        have h1 : B + 3 ≤ 4 * B := by omega
        have h2 := Nat.mul_le_mul_right (8 * U W2) h1
        have h3 : 4 * B * (8 * U W2) = B * (32 * U W2) := by ac_rfl
        have h4 : B * (32 * U W2) ≤ B * (16 * L * U W2) :=
          Nat.mul_le_mul_left B (Nat.mul_le_mul_right (U W2) (by omega))
        omega
      have hsmall : (6 + (8 * L + 20) + 2) * U W2 ≤ B * (40 * L * U W2) := by
        have h1 : 6 + (8 * L + 20) + 2 ≤ 40 * L := by omega
        have h2 := Nat.mul_le_mul_right (U W2) h1
        exact Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
      have htot_U : σ4.cost ≤ 60 * B * L * U W2 := by
        have hadd1 : B * (16 * L * U W2) = 16 * (B * L * U W2) := by ac_rfl
        have hadd2 : B * (40 * L * U W2) = 40 * (B * L * U W2) := by ac_rfl
        have hadd3 : (6 + (8 * L + 20) + 2) * U W2 = 6 * U W2 + (8 * L + 20) * U W2 + 2 * U W2 := by
          rw [Nat.add_mul, Nat.add_mul]
        have h60 : 60 * B * L * U W2 = 60 * (B * L * U W2) := by ac_rfl
        rw [h60]; omega
      calc σ4.cost ≤ 60 * B * L * U W2 := htot_U
        _ ≤ 60 * B * L * (140 * (L * L)) := Nat.mul_le_mul_left _ hUW2_le
        _ = 8400 * B * (L * L * L) := by ac_rfl
        _ ≤ 100000 * B * (L * L * L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (by decide))


end QArenaSubmission
