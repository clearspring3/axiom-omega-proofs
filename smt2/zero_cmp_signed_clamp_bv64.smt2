; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_signed_clamp_bv64
; 8-op depth-6 zero-const zero-compare signed min_s(c, max_s(b, a)) over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (let (($x29 (bvslt a b)))
(let ((?x144 (ite $x29 b a)))
(let ((?x8 (bvsub a b)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x27 (ite $x11 a ?x8)))
(let (($x45 (bvsgt (_ bv0 64) ?x27)))
(let ((?x137 (ite $x45 b a)))
(let (($x142 (bvsgt (_ bv0 64) (ite (bvsgt (_ bv0 64) (bvxor ?x137 c)) ?x137 (bvsub ?x137 c)))))
(and (distinct (ite $x142 ?x137 c) (ite (bvslt ?x144 c) ?x144 c)) true)))))))))))
(check-sat)

