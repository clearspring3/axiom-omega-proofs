; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_2bga_a4xc3_72_8_6_dist_ge_6
; 2BGA_A4xC3_[[72,8,6]] (Non-Abelian 2BGA weight-6 qLDPC) formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_39 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_60 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_61 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_62 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_59 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_63 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_64 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_65 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_69 () Bool)
(declare-fun e_70 () Bool)
(declare-fun e_71 () Bool)
(declare-fun e_66 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_67 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_68 () Bool)
(declare-fun e_31 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_7) e_17) e_36) e_38) e_39) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_8) e_15) e_36) e_37) e_40) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_6) e_16) e_37) e_38) e_41) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_3) e_23) e_39) e_41) e_42) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_4) e_21) e_39) e_40) e_43) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_5) e_22) e_40) e_41) e_44) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_6) e_35) e_36) e_42) e_44) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_7) e_33) e_37) e_42) e_43) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_8) e_34) e_38) e_43) e_44) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_9) e_13) e_45) e_47) e_54) false))
(assert
 (let (($x157 (xor (xor (xor (xor (xor e_3 e_10) e_14) e_45) e_46) e_55)))
 (= $x157 false)))
(assert
 (let (($x994 (xor (xor (xor (xor e_4 e_11) e_12) e_46) e_47)))
 (= (xor $x994 e_56) false)))
(assert
 (let (($x1186 (xor (xor (xor (xor (xor e_12 e_16) e_26) e_48) e_50) e_60)))
 (= $x1186 false)))
(assert
 (let (($x1425 (xor (xor (xor (xor (xor e_13 e_17) e_24) e_48) e_49) e_61)))
 (= $x1425 false)))
(assert
 (let (($x201 (xor (xor (xor (xor (xor e_14 e_15) e_25) e_49) e_50) e_62)))
 (= $x201 false)))
(assert
 (let (($x1150 (xor (xor (xor (xor (xor e_10 e_15) e_29) e_51) e_53) e_57)))
 (= $x1150 false)))
(assert
 (let (($x260 (xor (xor (xor (xor (xor e_11 e_16) e_27) e_51) e_52) e_58)))
 (= $x260 false)))
(assert
 (let (($x1120 (xor (xor (xor (xor (xor e_9 e_17) e_28) e_52) e_53) e_59)))
 (= $x1120 false)))
(assert
 (let (($x289 (xor (xor (xor (xor (xor e_8 e_18) e_25) e_54) e_56) e_63)))
 (= $x289 false)))
(assert
 (let (($x359 (xor (xor (xor (xor (xor e_6 e_19) e_26) e_54) e_55) e_64)))
 (= $x359 false)))
(assert
 (let (($x399 (xor (xor (xor (xor (xor e_7 e_20) e_24) e_55) e_56) e_65)))
 (= $x399 false)))
(assert
 (let (($x517 (xor (xor (xor (xor (xor e_11 e_19) e_21) e_57) e_59) e_69)))
 (= $x517 false)))
(assert
 (let (($x512 (xor (xor (xor (xor (xor e_9 e_20) e_22) e_57) e_58) e_70)))
 (= $x512 false)))
(assert
 (let (($x693 (xor (xor (xor (xor (xor e_10 e_18) e_23) e_58) e_59) e_71)))
 (= $x693 false)))
(assert
 (let (($x492 (xor (xor (xor (xor (xor e_22 e_24) e_32) e_60) e_62) e_66)))
 (= $x492 false)))
(assert
 (let (($x665 (xor (xor (xor (xor (xor e_23 e_25) e_30) e_60) e_61) e_67)))
 (= $x665 false)))
(assert
 (let (($x714 (xor (xor (xor (xor (xor e_21 e_26) e_31) e_61) e_62) e_68)))
 (= $x714 false)))
(assert
 (let (($x589 (xor (xor (xor (xor (xor e_2 e_27) e_31) e_45) e_63) e_65)))
 (= $x589 false)))
(assert
 (let (($x580 (xor (xor (xor (xor (xor e_0 e_28) e_32) e_46) e_63) e_64)))
 (= $x580 false)))
(assert
 (let (($x122 (xor (xor (xor (xor (xor e_1 e_29) e_30) e_47) e_64) e_65)))
 (= $x122 false)))
(assert
 (let (($x164 (xor (xor (xor (xor (xor e_14 e_30) e_34) e_48) e_66) e_68)))
 (= $x164 false)))
(assert
 (let (($x209 (xor (xor (xor (xor (xor e_12 e_31) e_35) e_49) e_66) e_67)))
 (= $x209 false)))
(assert
 (let (($x239 (xor (xor (xor (xor (xor e_13 e_32) e_33) e_50) e_67) e_68)))
 (= $x239 false)))
(assert
 (let (($x283 (xor (xor (xor (xor (xor e_20 e_28) e_33) e_51) e_69) e_71)))
 (= $x283 false)))
(assert
 (let (($x329 (xor (xor (xor (xor (xor e_18 e_29) e_34) e_52) e_69) e_70)))
 (= $x329 false)))
(assert
 (let (($x339 (xor (xor (xor (xor (xor e_19 e_27) e_35) e_53) e_70) e_71)))
 (= $x339 false)))
(assert
 (= log_0 (xor (xor (xor (xor (xor e_0 e_2) e_4) e_5) e_6) e_7)))
(assert
 (= log_1 (xor (xor (xor (xor (xor e_1 e_2) e_3) e_4) e_6) e_8)))
(assert
 (let (($x462 (xor (xor (xor (xor (xor e_9 e_11) e_19) e_20) e_27) e_28)))
 (= log_2 $x462)))
(assert
 (let (($x601 (xor (xor (xor (xor (xor e_10 e_11) e_18) e_19) e_27) e_29)))
 (= log_3 $x601)))
(assert
 (let (($x571 (xor (xor (xor (xor (xor (xor e_0 e_2) e_4) e_5) e_12) e_13) e_14)))
 (let (($x565 (xor (xor (xor (xor (xor (xor $x571 e_15) e_16) e_21) e_23) e_24) e_26)))
 (= log_4 (xor (xor (xor (xor (xor $x565 e_30) e_33) e_36) e_37) e_48)))))
(assert
 (let (($x1164 (xor (xor (xor (xor (xor (xor e_3 e_4) e_5) e_6) e_13) e_24) e_26)))
 (= log_5 (xor (xor (xor $x1164 e_30) e_36) e_49))))
(assert
 (let (($x539 (xor (xor (xor (xor (xor (xor e_0 e_2) e_3) e_6) e_9) e_11) e_18)))
 (= log_6 (xor (xor (xor $x539 e_27) e_37) e_51))))
(assert
 (let (($x293 (xor (xor (xor (xor (xor (xor e_0 e_2) e_4) e_5) e_10) e_11) e_15)))
 (let (($x267 (xor (xor (xor (xor (xor (xor $x293 e_16) e_20) e_21) e_23) e_27) e_33)))
 (= log_7 (xor (xor (xor $x267 e_36) e_37) e_52)))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59 e_60 e_61 e_62 e_63 e_64 e_65 e_66 e_67 e_68 e_69 e_70 e_71))
(check-sat)

