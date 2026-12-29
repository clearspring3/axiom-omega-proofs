; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: mlkem_kyber_mod_add_3op
; 3-op depth-3 zero-compare ML-KEM/Kyber (3329) mod_add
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
 (let ((?x9356 (bvadd a b)))
(let ((?x8940 (bvsub ?x9356 (_ bv3329 16))))
(and (distinct (ite (bvsgt (_ bv0 16) ?x8940) ?x9356 ?x8940) (ite (bvuge ?x9356 (_ bv3329 16)) ?x8940 ?x9356)) true))))
(check-sat)

