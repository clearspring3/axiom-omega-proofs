; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: koalabear31_mod_sub_3op
; 3-op depth-2 zero-compare KoalaBear (2^31-2^24+1) mod_sub
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 32))
(declare-fun b () (_ BitVec 32))
(assert
 (bvult a (_ bv2130706433 32)))
(assert
 (bvult b (_ bv2130706433 32)))
(assert
 (let ((?x9130 (bvsub a b)))
(let ((?x1827 (bvadd ?x9130 (_ bv2130706433 32))))
(and (distinct (ite (bvsgt (_ bv0 32) ?x9130) ?x1827 ?x9130) (ite (bvuge a b) ?x9130 ?x1827)) true))))
(check-sat)

