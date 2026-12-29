; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_mixedbb_54_8_6_9x3_dist_ge_6
; MixedBB_[[54,8,6]]_9x3 mixed-monomial weight-6 BB qLDPC formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_52 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_49 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_2) e_10) e_27) e_32) e_52) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_1) e_11) e_28) e_30) e_53) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_2) e_9) e_29) e_31) e_51) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_5) e_13) e_28) e_30) e_35) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_4) e_14) e_29) e_31) e_33) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_5) e_12) e_27) e_32) e_34) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_8) e_16) e_31) e_33) e_38) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_7) e_17) e_32) e_34) e_36) false))
(assert
 (= (xor (xor (xor (xor (xor e_7 e_8) e_15) e_30) e_35) e_37) false))
(assert
 (let (($x179 (xor (xor (xor (xor (xor e_9 e_11) e_19) e_34) e_36) e_41)))
 (= $x179 false)))
(assert
 (let (($x190 (xor (xor (xor (xor (xor e_9 e_10) e_20) e_35) e_37) e_39)))
 (= $x190 false)))
(assert
 (let (($x201 (xor (xor (xor (xor (xor e_10 e_11) e_18) e_33) e_38) e_40)))
 (= $x201 false)))
(assert
 (let (($x212 (xor (xor (xor (xor (xor e_12 e_14) e_22) e_37) e_39) e_44)))
 (= $x212 false)))
(assert
 (let (($x223 (xor (xor (xor (xor (xor e_12 e_13) e_23) e_38) e_40) e_42)))
 (= $x223 false)))
(assert
 (let (($x234 (xor (xor (xor (xor (xor e_13 e_14) e_21) e_36) e_41) e_43)))
 (= $x234 false)))
(assert
 (let (($x245 (xor (xor (xor (xor (xor e_15 e_17) e_25) e_40) e_42) e_47)))
 (= $x245 false)))
(assert
 (let (($x256 (xor (xor (xor (xor (xor e_15 e_16) e_26) e_41) e_43) e_45)))
 (= $x256 false)))
(assert
 (let (($x267 (xor (xor (xor (xor (xor e_16 e_17) e_24) e_39) e_44) e_46)))
 (= $x267 false)))
(assert
 (let (($x278 (xor (xor (xor (xor (xor e_1 e_18) e_20) e_43) e_45) e_50)))
 (= $x278 false)))
(assert
 (let (($x289 (xor (xor (xor (xor (xor e_2 e_18) e_19) e_44) e_46) e_48)))
 (= $x289 false)))
(assert
 (let (($x300 (xor (xor (xor (xor (xor e_0 e_19) e_20) e_42) e_47) e_49)))
 (= $x300 false)))
(assert
 (let (($x311 (xor (xor (xor (xor (xor e_4 e_21) e_23) e_46) e_48) e_53)))
 (= $x311 false)))
(assert
 (let (($x322 (xor (xor (xor (xor (xor e_5 e_21) e_22) e_47) e_49) e_51)))
 (= $x322 false)))
(assert
 (let (($x333 (xor (xor (xor (xor (xor e_3 e_22) e_23) e_45) e_50) e_52)))
 (= $x333 false)))
(assert
 (let (($x344 (xor (xor (xor (xor (xor e_7 e_24) e_26) e_29) e_49) e_51)))
 (= $x344 false)))
(assert
 (let (($x355 (xor (xor (xor (xor (xor e_8 e_24) e_25) e_27) e_50) e_52)))
 (= $x355 false)))
(assert
 (let (($x366 (xor (xor (xor (xor (xor e_6 e_25) e_26) e_28) e_48) e_53)))
 (= $x366 false)))
(assert
 (= log_0 (xor (xor (xor (xor (xor e_1 e_3) e_10) e_12) e_19) e_21)))
(assert
 (= log_1 (xor (xor (xor (xor (xor e_2 e_4) e_11) e_13) e_20) e_22)))
(assert
 (= log_2 (xor (xor (xor (xor (xor e_2 e_6) e_11) e_15) e_20) e_24)))
(assert
 (= log_3 (xor (xor (xor (xor (xor e_0 e_7) e_9) e_16) e_18) e_25)))
(assert
 (= log_4 (xor (xor (xor (xor (xor e_3 e_4) e_6) e_8) e_27) e_28)))
(assert
 (= log_5 (xor (xor (xor (xor (xor e_3 e_5) e_7) e_8) e_27) e_29)))
(assert
 (= log_6 (xor (xor (xor (xor (xor e_6 e_7) e_9) e_11) e_30) e_31)))
(assert
 (= log_7 (xor (xor (xor (xor (xor e_6 e_8) e_10) e_11) e_30) e_32)))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53))
(check-sat)

