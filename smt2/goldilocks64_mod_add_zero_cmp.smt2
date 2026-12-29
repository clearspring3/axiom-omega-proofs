; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: goldilocks64_mod_add_zero_cmp
; 7-op zero-compare Goldilocks-64 (a+b) mod (2^64-2^32+1) with 1-op vpandn second-carry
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
 (let ((?x122 (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b))))
(let ((?x19 (bvadd a b)))
(let ((?x5619 (bvadd ?x19 (_ bv4294967295 64))))
(let ((?x22 (ite (bvsgt (_ bv0 64) (bvxor ?x19 a)) a b)))
(and (distinct (ite (bvsgt (_ bv0 64) (bvor ?x22 (bvand (bvnot ?x5619) ?x19))) ?x5619 ?x19) ((_ extract 63 0) (ite (bvuge ?x122 (_ bv18446744069414584321 65)) (bvsub ?x122 (_ bv18446744069414584321 65)) ?x122))) true))))))
(check-sat)

