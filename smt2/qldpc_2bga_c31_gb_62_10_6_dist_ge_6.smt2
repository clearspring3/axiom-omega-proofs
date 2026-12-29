; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_2bga_c31_gb_62_10_6_dist_ge_6
; 2BGA_C31_GB_[[62,10,6]] (2BGA weight-6 qLDPC) formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_61 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_59 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_60 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_19 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(declare-fun log_8 () Bool)
(declare-fun log_9 () Bool)
(assert
 (let (($x71 (xor (xor (xor (xor (xor e_0 e_20) e_28) e_31) e_43) e_61)))
 (= $x71 false)))
(assert
 (let (($x99 (xor (xor (xor (xor (xor e_1 e_21) e_29) e_31) e_32) e_44)))
 (= $x99 false)))
(assert
 (let (($x110 (xor (xor (xor (xor (xor e_2 e_22) e_30) e_32) e_33) e_45)))
 (= $x110 false)))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_3) e_23) e_33) e_34) e_46) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_4) e_24) e_34) e_35) e_47) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_5) e_25) e_35) e_36) e_48) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_6) e_26) e_36) e_37) e_49) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_7) e_27) e_37) e_38) e_50) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_8) e_28) e_38) e_39) e_51) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_9) e_29) e_39) e_40) e_52) false))
(assert
 (let (($x198 (xor (xor (xor (xor (xor e_7 e_10) e_30) e_40) e_41) e_53)))
 (= $x198 false)))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_8) e_11) e_41) e_42) e_54) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_9) e_12) e_42) e_43) e_55) false))
(assert
 (let (($x231 (xor (xor (xor (xor (xor e_2 e_10) e_13) e_43) e_44) e_56)))
 (= $x231 false)))
(assert
 (let (($x242 (xor (xor (xor (xor (xor e_3 e_11) e_14) e_44) e_45) e_57)))
 (= $x242 false)))
(assert
 (let (($x253 (xor (xor (xor (xor (xor e_4 e_12) e_15) e_45) e_46) e_58)))
 (= $x253 false)))
(assert
 (let (($x264 (xor (xor (xor (xor (xor e_5 e_13) e_16) e_46) e_47) e_59)))
 (= $x264 false)))
(assert
 (let (($x275 (xor (xor (xor (xor (xor e_6 e_14) e_17) e_47) e_48) e_60)))
 (= $x275 false)))
(assert
 (let (($x286 (xor (xor (xor (xor (xor e_7 e_15) e_18) e_48) e_49) e_61)))
 (= $x286 false)))
(assert
 (let (($x297 (xor (xor (xor (xor (xor e_8 e_16) e_19) e_31) e_49) e_50)))
 (= $x297 false)))
(assert
 (let (($x308 (xor (xor (xor (xor (xor e_9 e_17) e_20) e_32) e_50) e_51)))
 (= $x308 false)))
(assert
 (let (($x319 (xor (xor (xor (xor (xor e_10 e_18) e_21) e_33) e_51) e_52)))
 (= $x319 false)))
(assert
 (let (($x330 (xor (xor (xor (xor (xor e_11 e_19) e_22) e_34) e_52) e_53)))
 (= $x330 false)))
(assert
 (let (($x341 (xor (xor (xor (xor (xor e_12 e_20) e_23) e_35) e_53) e_54)))
 (= $x341 false)))
(assert
 (let (($x352 (xor (xor (xor (xor (xor e_13 e_21) e_24) e_36) e_54) e_55)))
 (= $x352 false)))
(assert
 (let (($x363 (xor (xor (xor (xor (xor e_14 e_22) e_25) e_37) e_55) e_56)))
 (= $x363 false)))
(assert
 (let (($x374 (xor (xor (xor (xor (xor e_15 e_23) e_26) e_38) e_56) e_57)))
 (= $x374 false)))
(assert
 (let (($x385 (xor (xor (xor (xor (xor e_16 e_24) e_27) e_39) e_57) e_58)))
 (= $x385 false)))
(assert
 (let (($x396 (xor (xor (xor (xor (xor e_17 e_25) e_28) e_40) e_58) e_59)))
 (= $x396 false)))
(assert
 (let (($x407 (xor (xor (xor (xor (xor e_18 e_26) e_29) e_41) e_59) e_60)))
 (= $x407 false)))
(assert
 (let (($x418 (xor (xor (xor (xor (xor e_19 e_27) e_30) e_42) e_60) e_61)))
 (= $x418 false)))
(assert
 (let (($x431 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_5) e_6) e_8) e_9)))
 (let (($x437 (xor (xor (xor (xor (xor (xor $x431 e_10) e_11) e_12) e_14) e_18) e_21)))
 (= log_0 (xor (xor (xor $x437 e_23) e_25) e_26)))))
(assert
 (let (($x464 (xor (xor (xor (xor (xor (xor e_0 e_3) e_5) e_7) e_8) e_13) e_14)))
 (let (($x470 (xor (xor (xor (xor (xor (xor $x464 e_15) e_18) e_19) e_21) e_22) e_23)))
 (= log_1 (xor (xor (xor $x470 e_24) e_25) e_27)))))
(assert
 (let (($x498 (xor (xor (xor (xor (xor (xor e_0 e_2) e_4) e_5) e_10) e_11) e_12)))
 (let (($x504 (xor (xor (xor (xor (xor (xor $x498 e_15) e_16) e_18) e_19) e_20) e_21)))
 (= log_2 (xor (xor (xor $x504 e_22) e_24) e_28)))))
(assert
 (let (($x532 (xor (xor (xor (xor (xor (xor e_1 e_3) e_5) e_6) e_11) e_12) e_13)))
 (let (($x538 (xor (xor (xor (xor (xor (xor $x532 e_16) e_17) e_19) e_20) e_21) e_22)))
 (= log_3 (xor (xor (xor $x538 e_23) e_25) e_29)))))
(assert
 (let (($x565 (xor (xor (xor (xor (xor (xor e_0 e_1) e_4) e_5) e_7) e_8) e_9)))
 (let (($x571 (xor (xor (xor (xor (xor (xor $x565 e_10) e_11) e_13) e_17) e_20) e_22)))
 (= log_4 (xor (xor (xor $x571 e_24) e_25) e_30)))))
(assert
 (let (($x598 (xor (xor (xor (xor (xor (xor e_1 e_3) e_4) e_7) e_8) e_9) e_10)))
 (let (($x604 (xor (xor (xor (xor (xor (xor $x598 e_11) e_12) e_13) e_16) e_20) e_21)))
 (= log_5 (xor (xor (xor $x604 e_23) e_25) e_31)))))
(assert
 (let (($x630 (xor (xor (xor (xor (xor (xor e_0 e_1) e_4) e_6) e_13) e_17) e_18)))
 (= log_6 (xor (xor (xor (xor (xor $x630 e_22) e_23) e_24) e_25) e_32))))
(assert
 (let (($x654 (xor (xor (xor (xor (xor (xor e_0 e_6) e_7) e_8) e_9) e_10) e_11)))
 (= log_7 (xor (xor (xor (xor (xor $x654 e_12) e_19) e_21) e_24) e_33))))
(assert
 (let (($x680 (xor (xor (xor (xor (xor (xor e_1 e_7) e_8) e_9) e_10) e_11) e_12)))
 (= log_8 (xor (xor (xor (xor (xor $x680 e_13) e_20) e_22) e_25) e_34))))
(assert
 (let (($x705 (xor (xor (xor (xor (xor (xor e_0 e_1) e_5) e_6) e_13) e_18) e_25)))
 (= log_9 (xor $x705 e_35))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7 log_8 log_9))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59 e_60 e_61))
(check-sat)

