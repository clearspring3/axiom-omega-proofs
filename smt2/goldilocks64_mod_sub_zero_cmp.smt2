; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: goldilocks64_mod_sub_zero_cmp
; 5-op zero-compare Goldilocks-64 (a-b) mod (2^64-2^32+1)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () (_ BitVec 64))
(declare-fun b () (_ BitVec 64))
(assert
 (bvult a (_ bv18446744069414584321 64)))
(assert
 (bvult b (_ bv18446744069414584321 64)))
(assert
 (let ((?x8 (bvsub a b)))
(let ((?x8929 (bvadd ?x8 (_ bv18446744069414584321 64))))
(let ((?x9 (bvxor a b)))
(let (($x11 (bvsgt (_ bv0 64) ?x9)))
(let ((?x12 (ite $x11 b ?x8)))
(let (($x32 (bvsgt (_ bv0 64) ?x12)))
(and (distinct (ite $x32 ?x8929 ?x8) (ite (bvuge a b) ?x8 ?x8929)) true))))))))
(check-sat)

