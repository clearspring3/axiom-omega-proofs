; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_overflow_uavg_floor_bv64
; 4-op depth-3 zero-overflow unsigned floor((a+b)/2) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (and (distinct (bvadd (bvand a b) (bvlshr (bvxor a b) (_ bv1 64))) ((_ extract 63 0) (bvlshr (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b)) (_ bv1 65)))) true))
(check-sat)

