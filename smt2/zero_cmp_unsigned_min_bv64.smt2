; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_min_bv64
; 4-op depth-3 zero-const zero-compare unsigned min(a, b) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun b () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(assert
 (let (($x15 (bvult a b)))
(let ((?x34 (ite $x15 a b)))
(let ((?x8 (bvsub a b)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(let ((?x33 (ite $x32 a b)))
(and (distinct ?x33 ?x34) true))))))))))
(check-sat)

