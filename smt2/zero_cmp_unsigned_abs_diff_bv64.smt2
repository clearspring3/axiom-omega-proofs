; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_abs_diff_bv64
; 5-op depth-3 zero-const zero-compare unsigned |a - b| over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (let ((?x8 (bvsub a b)))
(let ((?x40 (bvsub b a)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(and (distinct (ite $x32 ?x40 ?x8) (ite (bvuge a b) ?x8 ?x40)) true))))))))
(check-sat)

