; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: koalabear31_mod_add_3op
; 3-op depth-3 zero-compare KoalaBear (2^31-2^24+1) mod_add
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
 (let ((?x5860 (bvadd a b)))
(let ((?x8232 (bvsub ?x5860 (_ bv2130706433 32))))
(and (distinct (ite (bvsgt (_ bv0 32) ?x8232) ?x5860 ?x8232) (ite (bvuge ?x5860 (_ bv2130706433 32)) ?x8232 ?x5860)) true))))
(check-sat)

