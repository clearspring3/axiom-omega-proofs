; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_sat_sub_bv64
; 5-op depth-3 zero-const zero-compare unsigned saturating sub max(0, a-b) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let ((?x8 (bvsub a b)))
(let ((?x50 (bvxor a a)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(and (distinct (ite $x32 ?x50 ?x8) (ite (bvuge a b) ?x8 (_ bv0 64))) true))))))))
(check-sat)

