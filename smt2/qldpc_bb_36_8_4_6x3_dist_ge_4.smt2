; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_bb_36_8_4_6x3_dist_ge_4
; BB_[[36,8,4]]_6x3 weight-6 qLDPC formal UNSAT proof: no X-logical of weight <= 3 exists (proves d_X >= 4)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_30 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_17 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_1) e_6) e_18) e_20) e_30) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_2) e_7) e_18) e_19) e_31) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_2) e_8) e_19) e_20) e_32) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_4) e_9) e_21) e_23) e_33) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_5) e_10) e_21) e_22) e_34) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_5) e_11) e_22) e_23) e_35) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_7) e_12) e_18) e_24) e_26) false))
(assert
 (= (xor (xor (xor (xor (xor e_7 e_8) e_13) e_19) e_24) e_25) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_8) e_14) e_20) e_25) e_26) false))
(assert
 (let (($x8383 (xor (xor (xor (xor (xor e_9 e_10) e_15) e_21) e_27) e_29)))
 (= $x8383 false)))
(assert
 (let (($x2228 (xor (xor (xor (xor (xor e_10 e_11) e_16) e_22) e_27) e_28)))
 (= $x2228 false)))
(assert
 (let (($x3587 (xor (xor (xor (xor (xor e_9 e_11) e_17) e_23) e_28) e_29)))
 (= $x3587 false)))
(assert
 (let (($x5715 (xor (xor (xor (xor (xor e_0 e_12) e_13) e_24) e_30) e_32)))
 (= $x5715 false)))
(assert
 (let (($x6261 (xor (xor (xor (xor (xor e_1 e_13) e_14) e_25) e_30) e_31)))
 (= $x6261 false)))
(assert
 (let (($x5167 (xor (xor (xor (xor (xor e_2 e_12) e_14) e_26) e_31) e_32)))
 (= $x5167 false)))
(assert
 (let (($x649 (xor (xor (xor (xor (xor e_3 e_15) e_16) e_27) e_33) e_35)))
 (= $x649 false)))
(assert
 (let (($x6592 (xor (xor (xor (xor (xor e_4 e_16) e_17) e_28) e_33) e_34)))
 (= $x6592 false)))
(assert
 (let (($x7210 (xor (xor (xor (xor (xor e_5 e_15) e_17) e_29) e_34) e_35)))
 (= $x7210 false)))
(assert
 (= log_0 (xor (xor (xor (xor (xor e_1 e_2) e_6) e_8) e_12) e_13)))
(assert
 (= log_1 (xor (xor (xor (xor (xor e_0 e_1) e_7) e_8) e_12) e_14)))
(assert
 (= log_2 (xor (xor (xor (xor (xor e_4 e_5) e_9) e_11) e_15) e_16)))
(assert
 (= log_3 (xor (xor (xor (xor (xor e_3 e_4) e_10) e_11) e_15) e_17)))
(assert
 (= log_4 (xor (xor (xor e_0 e_2) e_12) e_18)))
(assert
 (= log_5 (xor (xor (xor (xor (xor e_0 e_2) e_6) e_8) e_12) e_19)))
(assert
 (= log_6 (xor (xor (xor e_3 e_5) e_15) e_21)))
(assert
 (= log_7 (xor (xor (xor (xor (xor e_3 e_5) e_9) e_11) e_15) e_22)))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 3) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35))
(check-sat)

