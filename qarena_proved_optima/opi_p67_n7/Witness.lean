import Std

/- Ascending monomial order, consecutive nonzero residues, exact target masks. -/
namespace Opi67
def c : List Nat := [14,
  39,
  53,
  21,
  6,
  20,
  44]
def targets : List Nat := [0x6ab0386bf0e62a7a2,
  0x0343f8fc73a2a721a,
  0x45dc604d6b30ef2a3,
  0x6d0cf9a455097ae45,
  0x5ba6d941c4ba27839,
  0x65738568684b7e691,
  0x594d95225c1ad4edc,
  0x6b8a4e53da5eb8a04,
  0x21c9d60d745af360e,
  0x40b363311e71eab2b,
  0x7a35fa5893c425272,
  0x43b720fce04eb84f4,
  0x1af3181e905f0ccf3,
  0x45f8198fd30c09f74,
  0x5945fe0919d3106f5,
  0x71964d58755ee4c42,
  0x63c99111a8eb49779,
  0x1c2f52c7069cee06d,
  0x025efc7fc68f40415,
  0x325dfb962e08ced02,
  0x5fc14d38d1744185f,
  0x28d1b220b7c878a7f,
  0x1686b884afc19b5ea,
  0x7161071f6deca82d4,
  0x53ee285f50603aecc,
  0x6d31cda4cd0e236a3,
  0x46c734232bbea58cc,
  0x49f1d0dd172a46137,
  0x781b9cc740bcbf282,
  0x00daf2a8aca33cd97,
  0x1056c890f93db26f3,
  0x1e69035d576aa4f41,
  0x4dc05b10782d19d7f,
  0x62f8c6749c0133f78,
  0x51c1e0cb072f76732,
  0x21c94fc59d6304ce7,
  0x7cc3778b220858d7a,
  0x56e24b66ec0a6f072,
  0x0ab334859fdd168aa,
  0x4ecf904be28cb0dca,
  0x73530efeb7890f004,
  0x06aff548f681441de,
  0x1c41bb3826b705b6b,
  0x5e299d120fb31b386,
  0x0a1d862dfc7954a96,
  0x2a8c79baf189fe600,
  0x7e93c025d1656b2c5,
  0x599374a6cb0798663,
  0x167ebf0263698c1aa,
  0x2f424c9c8d497b5a3,
  0x0a451eef074eed819,
  0x22c091dfd47289f96,
  0x5a846fba0078ef946,
  0x4be9e64140a7e5d4a,
  0x347b8803a9d049fe7,
  0x044df1b7907d02f2d,
  0x190276e2754be8d39,
  0x60e280ecedeb99c68,
  0x444a42dd56379d94d,
  0x1c9e7c01459e9ef18,
  0x3c4ce760aba18e1da,
  0x1052333cffc55c296,
  0x40418a70eebd7877c,
  0x4d7b7f298435e9088,
  0x211b453f6944b8eae,
  0x6e68671252b70ae56]
def atPoint (y : Nat) : Nat := c.foldr (fun a v => (v*y + a)%67) 0
def score : Nat :=
  (targets.zipIdx 1).foldl
    (fun n entry => n + ((entry.1 >>> atPoint entry.2) % 2)) 0

theorem witness_shape : c.length = 7 ∧ (∀ x ∈ c, x < 67) ∧ targets.length = 66 := by
  decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem score_60 : score = 60 := by decide
#print axioms score_60
end Opi67
