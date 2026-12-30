/-
  ClearSpring Research Lab — AXIOM-OMEGA Auto-Generated Lean 4.36.0 Certificate
  Exact Characteristic-0 (Z) Matrix Multiplication Scheme: <3, 3, 3> at Rank 23
  Zero Mathlib, Zero sorry, Zero native_decide, Standard Lean Axioms Only.
-/

namespace ClearSpring.MM_3_3_3_R23

def M : Nat := 3
def N : Nat := 3
def P : Nat := 3
def R : Nat := 23

def U : Array (Array Int) := #[
  #[1, 1, 0, 1, 0, 0, 0, 0, 0],
  #[0, 1, -1, 0, 0, 0, 0, 0, -1],
  #[1, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 1, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[1, 1, -1, 0, 0, 0, 0, 0, 0],
  #[1, 1, -1, 1, 1, -1, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 1, 0],
  #[0, 1, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 1, 0, -1, 0, 1],
  #[0, 0, 0, 0, 0, 1, 0, 0, -1],
  #[1, 1, -1, 1, 0, 0, 1, 0, 0],
  #[1, 1, 0, 1, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 1],
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[0, 1, -1, 0, 0, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 1, -1]
]

def V : Array (Array Int) := #[
  #[0, 1, 0, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 1, 0, 1, 1, -1, 1],
  #[1, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 1, 0, 1, 0, 0],
  #[0, 0, 0, 1, 0, 1, 1, 0, 1],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[1, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 1, -1, 0, 0, 0],
  #[1, 0, 1, 0, 0, 0, 1, -1, 1],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 1, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[1, 0, 1, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[1, 1, 0, 0, 0, 0, 1, 0, 0],
  #[0, 1, 0, 1, -1, 1, 1, -1, 1],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 1, -1, 0, 0, 0, 0, 0, 0],
  #[1, 0, 1, -1, 0, -1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 1, 0, 0, 0]
]

def W : Array (Array Int) := #[
  #[1, 0, -1, -1, 1, 1, 1, -1, -1],
  #[0, 1, 1, 0, 0, 1, 0, 0, -1],
  #[1, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, -1, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 1, 1],
  #[0, -1, -1, 0, 1, -1, 0, 1, 1],
  #[1, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, -1],
  #[0, 0, -1, 0, 0, -1, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, -1, 1, 1],
  #[0, 0, 0, 0, 0, 1, 1, 0, -1],
  #[0, 1, 1, 0, 0, 1, 0, -1, -1],
  #[-1, 0, 1, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, -1, -1, -1, 1, 1],
  #[1, 0, -1, -1, 0, 1, 1, 0, -1],
  #[0, -1, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 1, 1, 1, -1, -1, -1, 1, 1],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[-1, 0, 1, 1, 0, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, -1],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0]
]

def tensorEntry (a b c : Nat) : Int :=
  let rec go (r : Nat) (acc : Int) : Int :=
    match r with
    | 0 => acc
    | k + 1 =>
      let ur := (U.getD k #[]).getD a 0
      let vr := (V.getD k #[]).getD b 0
      let wr := (W.getD k #[]).getD c 0
      go k (acc + ur * vr * wr)
  go R 0

def targetEntry (a b c : Nat) : Int :=
  let i := a / N
  let j := a % N
  let j2 := b / P
  let k := b % P
  if j == j2 && c == i * P + k then 1 else 0

def checkAll : Bool :=
  let rec loopA (a : Nat) : Bool :=
    match a with
    | 0 => true
    | a' + 1 =>
      let rec loopB (b : Nat) : Bool :=
        match b with
        | 0 => true
        | b' + 1 =>
          let rec loopC (c : Nat) : Bool :=
            match c with
            | 0 => true
            | c' + 1 =>
              if tensorEntry a' b' c' == targetEntry a' b' c' then loopC c' else false
          if loopC 9 then loopB b' else false
      if loopB 9 then loopA a' else false
  loopA 9

theorem mm_3_3_3_rank_23_exact : U.size = 23 ∧ V.size = 23 ∧ W.size = 23 ∧ checkAll = true := by
  decide

#print axioms mm_3_3_3_rank_23_exact

end ClearSpring.MM_3_3_3_R23
