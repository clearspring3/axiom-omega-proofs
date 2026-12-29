; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_signed_sat_sub_bv64
; 6-op depth-3 zero-vpcmpgt zero-vpsraq signed saturating sub (vpsubsq) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let ((?x96 ((_ sign_extend 1) b)))
(let ((?x95 ((_ sign_extend 1) a)))
(let ((?x110 (bvsub ?x95 ?x96)))
(let ((?x115 ((_ extract 63 0) (ite (bvslt (_ bv9223372036854775807 65) ?x110) (_ bv9223372036854775807 65) (ite (bvsgt (_ bv27670116110564327424 65) ?x110) (_ bv27670116110564327424 65) ?x110)))))
(let ((?x8 (bvsub a b)))
(let ((?x90 (ite (bvsgt (_ bv0 64) a) (_ bv9223372036854775808 64) (_ bv9223372036854775807 64))))
(and (distinct (ite (bvsgt (_ bv0 64) (bvand (bvxor a b) (bvxor a ?x8))) ?x90 ?x8) ?x115) true))))))))
(check-sat)

