; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: mersenne61_mod_add_3op
; 3-op depth-3 zero-compare Mersenne-61 (2^61-1) mod_add
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (bvult a (_ bv2305843009213693951 64)))
(assert
 (bvult b (_ bv2305843009213693951 64)))
(assert
 (let ((?x19 (bvadd a b)))
(let ((?x6115 (bvsub ?x19 (_ bv2305843009213693951 64))))
(and (distinct (ite (bvsgt (_ bv0 64) ?x6115) ?x19 ?x6115) (ite (bvuge ?x19 (_ bv2305843009213693951 64)) ?x6115 ?x19)) true))))
(check-sat)

