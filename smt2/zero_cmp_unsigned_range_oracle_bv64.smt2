; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: zero_cmp_unsigned_range_oracle_bv64
; 7-op depth-3 zero-const zero-compare unsigned range oracle MSB(res)==0 iff b <= a <= c over BitVec 64
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun c () (_ BitVec 64))
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (let ((?x8 (bvsub a b)))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let ((?x82 (bvlshr (bvor ?x12 (ite (bvsgt (_ bv0 64) (bvxor c a)) a (bvsub c a))) (_ bv63 64))))
(and (distinct ?x82 (ite (and (bvuge a b) (bvule a c)) (_ bv0 64) (_ bv1 64))) true)))))))
(check-sat)

