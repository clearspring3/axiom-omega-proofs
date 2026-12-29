; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_2bga_c30_gb_60_8_6_dist_ge_6
; 2BGA_C30_GB_[[60,8,6]] (2BGA weight-6 qLDPC) formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_59 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_22 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_2) e_23) e_30) e_48) e_59) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_3) e_24) e_30) e_31) e_49) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_4) e_25) e_31) e_32) e_50) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_5) e_26) e_32) e_33) e_51) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_6) e_27) e_33) e_34) e_52) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_7) e_28) e_34) e_35) e_53) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_8) e_29) e_35) e_36) e_54) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_7) e_9) e_36) e_37) e_55) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_8) e_10) e_37) e_38) e_56) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_9) e_11) e_38) e_39) e_57) false))
(assert
 (let (($x896 (xor (xor (xor (xor (xor e_3 e_10) e_12) e_39) e_40) e_58)))
 (= $x896 false)))
(assert
 (let (($x907 (xor (xor (xor (xor (xor e_4 e_11) e_13) e_40) e_41) e_59)))
 (= $x907 false)))
(assert
 (let (($x918 (xor (xor (xor (xor (xor e_5 e_12) e_14) e_30) e_41) e_42)))
 (= $x918 false)))
(assert
 (let (($x929 (xor (xor (xor (xor (xor e_6 e_13) e_15) e_31) e_42) e_43)))
 (= $x929 false)))
(assert
 (let (($x940 (xor (xor (xor (xor (xor e_7 e_14) e_16) e_32) e_43) e_44)))
 (= $x940 false)))
(assert
 (let (($x951 (xor (xor (xor (xor (xor e_8 e_15) e_17) e_33) e_44) e_45)))
 (= $x951 false)))
(assert
 (let (($x962 (xor (xor (xor (xor (xor e_9 e_16) e_18) e_34) e_45) e_46)))
 (= $x962 false)))
(assert
 (let (($x973 (xor (xor (xor (xor (xor e_10 e_17) e_19) e_35) e_46) e_47)))
 (= $x973 false)))
(assert
 (let (($x984 (xor (xor (xor (xor (xor e_11 e_18) e_20) e_36) e_47) e_48)))
 (= $x984 false)))
(assert
 (let (($x995 (xor (xor (xor (xor (xor e_12 e_19) e_21) e_37) e_48) e_49)))
 (= $x995 false)))
(assert
 (let (($x1006 (xor (xor (xor (xor (xor e_13 e_20) e_22) e_38) e_49) e_50)))
 (= $x1006 false)))
(assert
 (let (($x1017 (xor (xor (xor (xor (xor e_14 e_21) e_23) e_39) e_50) e_51)))
 (= $x1017 false)))
(assert
 (let (($x1028 (xor (xor (xor (xor (xor e_15 e_22) e_24) e_40) e_51) e_52)))
 (= $x1028 false)))
(assert
 (let (($x1039 (xor (xor (xor (xor (xor e_16 e_23) e_25) e_41) e_52) e_53)))
 (= $x1039 false)))
(assert
 (let (($x1050 (xor (xor (xor (xor (xor e_17 e_24) e_26) e_42) e_53) e_54)))
 (= $x1050 false)))
(assert
 (let (($x1061 (xor (xor (xor (xor (xor e_18 e_25) e_27) e_43) e_54) e_55)))
 (= $x1061 false)))
(assert
 (let (($x1072 (xor (xor (xor (xor (xor e_19 e_26) e_28) e_44) e_55) e_56)))
 (= $x1072 false)))
(assert
 (let (($x1083 (xor (xor (xor (xor (xor e_20 e_27) e_29) e_45) e_56) e_57)))
 (= $x1083 false)))
(assert
 (let (($x1094 (xor (xor (xor (xor (xor e_0 e_21) e_28) e_46) e_57) e_58)))
 (= $x1094 false)))
(assert
 (let (($x1105 (xor (xor (xor (xor (xor e_1 e_22) e_29) e_47) e_58) e_59)))
 (= $x1105 false)))
(assert
 (let (($x1115 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_3) e_5) e_7) e_8)))
 (let (($x1121 (xor (xor (xor (xor (xor (xor $x1115 e_11) e_15) e_16) e_17) e_18) e_20)))
 (= log_0 (xor (xor (xor $x1121 e_22) e_23) e_26)))))
(assert
 (let (($x1146 (xor (xor (xor (xor (xor (xor e_1 e_2) e_3) e_4) e_6) e_8) e_9)))
 (let (($x1152 (xor (xor (xor (xor (xor (xor $x1146 e_12) e_16) e_17) e_18) e_19) e_21)))
 (= log_1 (xor (xor (xor $x1152 e_23) e_24) e_27)))))
(assert
 (let (($x1179 (xor (xor (xor (xor (xor (xor e_2 e_3) e_4) e_5) e_7) e_9) e_10)))
 (let (($x1185 (xor (xor (xor (xor (xor (xor $x1179 e_13) e_17) e_18) e_19) e_20) e_22)))
 (= log_2 (xor (xor (xor $x1185 e_24) e_25) e_28)))))
(assert
 (let (($x1210 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_4) e_6) e_7) e_10)))
 (let (($x1216 (xor (xor (xor (xor (xor (xor $x1210 e_14) e_15) e_16) e_17) e_19) e_21)))
 (= log_3 (xor (xor (xor $x1216 e_22) e_25) e_29)))))
(assert
 (let (($x1240 (xor (xor (xor (xor (xor (xor e_0 e_1) e_3) e_4) e_5) e_6) e_7)))
 (let (($x1246 (xor (xor (xor (xor (xor (xor $x1240 e_11) e_12) e_13) e_19) e_22) e_25)))
 (= log_4 (xor $x1246 e_30)))))
(assert
 (let (($x1267 (xor (xor (xor (xor (xor (xor e_0 e_3) e_4) e_6) e_11) e_12) e_13)))
 (let (($x1273 (xor (xor (xor (xor (xor (xor $x1267 e_14) e_15) e_16) e_17) e_18) e_22)))
 (= log_5 (xor $x1273 e_31)))))
(assert
 (let (($x1294 (xor (xor (xor (xor (xor (xor e_1 e_4) e_5) e_7) e_12) e_13) e_14)))
 (let (($x1300 (xor (xor (xor (xor (xor (xor $x1294 e_15) e_16) e_17) e_18) e_19) e_23)))
 (= log_6 (xor $x1300 e_32)))))
(assert
 (let (($x1322 (xor (xor (xor (xor (xor (xor e_2 e_5) e_6) e_8) e_13) e_14) e_15)))
 (let (($x1328 (xor (xor (xor (xor (xor (xor $x1322 e_16) e_17) e_18) e_19) e_20) e_24)))
 (= log_7 (xor $x1328 e_33)))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59))
(check-sat)

