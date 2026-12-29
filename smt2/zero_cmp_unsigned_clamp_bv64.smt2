; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_clamp_bv64
; 8-op depth-6 zero-const zero-compare unsigned min(c, max(b, a)) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (let (($x15 (bvult a b)))
(let ((?x133 (ite $x15 b a)))
(let ((?x8 (bvsub a b)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(let ((?x36 (ite $x32 b a)))
(let ((?x65 (ite (bvsgt (_ bv0 64) (ite (bvsgt (_ bv0 64) (bvxor ?x36 c)) c (bvsub ?x36 c))) ?x36 c)))
(and (distinct ?x65 (ite (bvult ?x133 c) ?x133 c)) true)))))))))))
(check-sat)

