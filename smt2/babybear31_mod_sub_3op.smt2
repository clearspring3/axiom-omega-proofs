; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: babybear31_mod_sub_3op
; 3-op depth-2 zero-compare BabyBear (2^31-2^27+1) mod_sub
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 32))
(declare-fun b () (_ BitVec 32))
(assert
 (bvult a (_ bv2013265921 32)))
(assert
 (bvult b (_ bv2013265921 32)))
(assert
 (let ((?x7997 (bvsub a b)))
(let ((?x592 (bvadd ?x7997 (_ bv2013265921 32))))
(and (distinct (ite (bvsgt (_ bv0 32) ?x7997) ?x592 ?x7997) (ite (bvuge a b) ?x7997 ?x592)) true))))
(check-sat)

