; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: mlkem_kyber_mod_sub_3op
; 3-op depth-2 zero-compare ML-KEM/Kyber (3329) mod_sub
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 16))
(declare-fun b () (_ BitVec 16))
(assert
 (bvult a (_ bv3329 16)))
(assert
 (bvult b (_ bv3329 16)))
(assert
 (let ((?x8243 (bvsub a b)))
(let ((?x3095 (bvadd ?x8243 (_ bv3329 16))))
(and (distinct (ite (bvsgt (_ bv0 16) ?x8243) ?x3095 ?x8243) (ite (bvuge a b) ?x8243 ?x3095)) true))))
(check-sat)

