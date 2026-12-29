; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: mersenne61_mod_sub_3op
; 3-op depth-2 zero-compare Mersenne-61 (2^61-1) mod_sub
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
 (let ((?x8 (bvsub a b)))
(let ((?x9381 (bvadd ?x8 (_ bv2305843009213693951 64))))
(and (distinct (ite (bvsgt (_ bv0 64) ?x8) ?x9381 ?x8) (ite (bvuge a b) ?x8 ?x9381)) true))))
(check-sat)

