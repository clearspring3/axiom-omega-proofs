; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_signed_abs_diff_bv64
; 5-op depth-3 zero-const zero-compare signed |a - b| (safe at INT_MIN) over BitVec 64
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
(let ((?x27 (ite $x11 a ?x8)))
(let (($x45 (bvsgt (_ bv0 64) ?x27)))
(and (distinct (ite $x45 ?x40 ?x8) (ite (bvsge a b) ?x8 ?x40)) true))))))))
(check-sat)

