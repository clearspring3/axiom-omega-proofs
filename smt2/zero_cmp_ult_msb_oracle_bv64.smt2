; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_ult_msb_oracle_bv64
; 3-op depth-2 zero-const zero-compare unsigned (a < b) MSB oracle over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (and (distinct (bvlshr (ite (bvsgt (_ bv0 64) (bvxor a b)) b (bvsub a b)) (_ bv63 64)) (ite (bvult a b) (_ bv1 64) (_ bv0 64))) true))
(check-sat)

