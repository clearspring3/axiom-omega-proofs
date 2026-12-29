; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: babybear31_mod_add_3op
; 3-op depth-3 zero-compare BabyBear (2^31-2^27+1) mod_add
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
 (let ((?x5860 (bvadd a b)))
(let ((?x6115 (bvsub ?x5860 (_ bv2013265921 32))))
(and (distinct (ite (bvsgt (_ bv0 32) ?x6115) ?x5860 ?x6115) (ite (bvuge ?x5860 (_ bv2013265921 32)) ?x6115 ?x5860)) true))))
(check-sat)

