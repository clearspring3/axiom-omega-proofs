; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_overflow_uavg_ceil_bv64
; 4-op depth-3 zero-overflow unsigned ceil((a+b)/2) (vpavguq) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let ((?x131 ((_ extract 63 0) (bvlshr (bvadd (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b)) (_ bv1 65)) (_ bv1 65)))))
(and (distinct (bvsub (bvor a b) (bvlshr (bvxor a b) (_ bv1 64))) ?x131) true)))
(check-sat)

