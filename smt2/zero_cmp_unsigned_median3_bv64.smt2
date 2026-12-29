; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_median3_bv64
; 13-op zero-const zero-compare 3-input unsigned median(a, b, c) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let ((?x38 (ite (bvugt a b) a b)))
(let (($x15 (bvult a b)))
(let ((?x34 (ite $x15 a b)))
(let ((?x8 (bvsub a b)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(let ((?x33 (ite $x32 a b)))
(let ((?x36 (ite $x32 b a)))
(let ((?x65 (ite (bvsgt (_ bv0 64) (ite (bvsgt (_ bv0 64) (bvxor ?x36 c)) c (bvsub ?x36 c))) ?x36 c)))
(let (($x70 (bvsgt (_ bv0 64) (ite (bvsgt (_ bv0 64) (bvxor ?x33 ?x65)) ?x65 (bvsub ?x33 ?x65)))))
(and (distinct (ite $x70 ?x65 ?x33) (ite (bvult c ?x34) ?x34 (ite (bvugt c ?x38) ?x38 c))) true))))))))))))))
(check-sat)

