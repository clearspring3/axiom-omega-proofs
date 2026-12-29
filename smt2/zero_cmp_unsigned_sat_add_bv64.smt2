; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_sat_add_bv64
; 5-op depth-3 zero-const zero-compare unsigned saturating add min(2^64-1, a+b) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let ((?x19 (bvadd a b)))
(let ((?x56 (ite (bvsgt (_ bv0 64) (ite (bvsgt (_ bv0 64) (bvxor ?x19 a)) a b)) (bvnot (bvxor a a)) ?x19)))
(and (distinct ?x56 (ite (bvult ?x19 a) (_ bv18446744073709551615 64) ?x19)) true))))
(check-sat)

