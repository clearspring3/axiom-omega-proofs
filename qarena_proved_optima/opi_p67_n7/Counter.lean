import Std

/- ClearSpring Research. One lane of the AVX2 rejection filter.
   Bool operations encode a single polynomial. -/
namespace Opi67

def fa (a b c : Bool) : Bool × Bool :=
  let x := xor a b
  (xor x c, (a && b) || (x && c))

def step (l m h o a b c : Bool) : Bool × Bool × Bool × Bool :=
  let (s,t) := fa a b c
  let (v,w) := fa m t (s && l)
  (xor l s, v, xor h w, o || (h && w))

def val (l m h : Bool) : Nat := l.toNat + 2*m.toNat + 4*h.toNat

def represents (l m h o : Bool) (n : Nat) : Prop :=
  (o = false ∧ val l m h = n) ∨ (o = true ∧ 8 ≤ n)

theorem step_spec (l m h o a b c : Bool) (n : Nat)
    (hn : represents l m h o n) :
    let (i,j,k,p) := step l m h o a b c
    represents i j k p (n + a.toNat + b.toNat + c.toNat) := by
  rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,hn⟩
  · cases l <;> cases m <;> cases h <;> cases a <;> cases b <;> cases c <;>
      simp [represents, step, fa, val]
  · simp [step, represents, fa]
    omega

theorem keep_spec (l m h o : Bool) (n : Nat) (hn : represents l m h o n) :
    (!(o || (h && m && l))) = true ↔ n ≤ 6 := by
  rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,hn⟩
  · cases l <;> cases m <;> cases h <;> decide
  · simp
    omega

theorem lane_cover (c0 c1 : Nat) (h0 : c0 < 67) (h1 : c1 < 67) :
    ∃ b k : Nat, b < 23 ∧ k < 201 ∧ k % 67 = c0 ∧ 3*b+k/67 = c1 := by
  refine ⟨c1/3, c0 + 67*(c1%3), ?_⟩
  omega

theorem prefix_sound (prefixMiss tailMiss : Nat)
    (h : 60 ≤ 66 - (prefixMiss + tailMiss)) : prefixMiss ≤ 6 := by omega

#print axioms step_spec
#print axioms keep_spec
#print axioms lane_cover
#print axioms prefix_sound
end Opi67
