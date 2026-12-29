; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_bb_18_4_4_3x3_dist_ge_4
; BB_[[18,4,4]]_3x3 weight-6 qLDPC formal UNSAT proof: no X-logical of weight <= 3 exists (proves d_X >= 4)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_15 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_8 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_1) e_3) e_9) e_11) e_15) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_2) e_4) e_9) e_10) e_16) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_2) e_5) e_10) e_11) e_17) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_4) e_6) e_9) e_12) e_14) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_5) e_7) e_10) e_12) e_13) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_5) e_8) e_11) e_13) e_14) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_6) e_7) e_12) e_15) e_17) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_7) e_8) e_13) e_15) e_16) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_6) e_8) e_14) e_16) e_17) false))
(assert
 (= log_0 (xor (xor (xor (xor (xor e_1 e_2) e_3) e_5) e_6) e_7)))
(assert
 (= log_1 (xor (xor (xor (xor (xor e_0 e_1) e_4) e_5) e_6) e_8)))
(assert
 (= log_2 (xor (xor (xor e_0 e_2) e_6) e_9)))
(assert
 (= log_3 (xor (xor (xor (xor (xor e_0 e_2) e_3) e_5) e_6) e_10)))
(assert
 (or log_0 log_1 log_2 log_3))
(assert
 ((_ at-most 3) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17))
(check-sat)

