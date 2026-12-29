; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_mixedbb_84_12_6_7x6_dist_ge_6
; MixedBB_[[84,12,6]]_7x6 mixed-monomial weight-6 BB qLDPC formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_82 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_83 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_78 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_79 () Bool)
(declare-fun e_59 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_80 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_81 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_62 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_63 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_64 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_65 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_60 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_61 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_68 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_69 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_70 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_71 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_66 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_67 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_74 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_75 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_76 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_77 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_72 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_73 () Bool)
(declare-fun e_23 () Bool)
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
(declare-fun log_10 () Bool)
(declare-fun log_11 () Bool)
(assert
 (let (($x583 (xor (xor (xor (xor (xor e_0 e_24) e_34) e_42) e_56) e_82)))
 (= $x583 false)))
(assert
 (let (($x597 (xor (xor (xor (xor (xor e_1 e_25) e_35) e_43) e_57) e_83)))
 (= $x597 false)))
(assert
 (let (($x565 (xor (xor (xor (xor (xor e_2 e_26) e_30) e_44) e_58) e_78)))
 (= $x565 false)))
(assert
 (let (($x609 (xor (xor (xor (xor (xor e_3 e_27) e_31) e_45) e_59) e_79)))
 (= $x609 false)))
(assert
 (let (($x620 (xor (xor (xor (xor (xor e_4 e_28) e_32) e_46) e_54) e_80)))
 (= $x620 false)))
(assert
 (let (($x631 (xor (xor (xor (xor (xor e_5 e_29) e_33) e_47) e_55) e_81)))
 (= $x631 false)))
(assert
 (let (($x642 (xor (xor (xor (xor (xor e_6 e_30) e_40) e_46) e_48) e_62)))
 (= $x642 false)))
(assert
 (let (($x653 (xor (xor (xor (xor (xor e_7 e_31) e_41) e_47) e_49) e_63)))
 (= $x653 false)))
(assert
 (let (($x664 (xor (xor (xor (xor (xor e_8 e_32) e_36) e_42) e_50) e_64)))
 (= $x664 false)))
(assert
 (let (($x675 (xor (xor (xor (xor (xor e_9 e_33) e_37) e_43) e_51) e_65)))
 (= $x675 false)))
(assert
 (let (($x686 (xor (xor (xor (xor (xor e_10 e_34) e_38) e_44) e_52) e_60)))
 (= $x686 false)))
(assert
 (let (($x697 (xor (xor (xor (xor (xor e_11 e_35) e_39) e_45) e_53) e_61)))
 (= $x697 false)))
(assert
 (let (($x708 (xor (xor (xor (xor (xor e_4 e_12) e_36) e_52) e_54) e_68)))
 (= $x708 false)))
(assert
 (let (($x719 (xor (xor (xor (xor (xor e_5 e_13) e_37) e_53) e_55) e_69)))
 (= $x719 false)))
(assert
 (let (($x730 (xor (xor (xor (xor (xor e_0 e_14) e_38) e_48) e_56) e_70)))
 (= $x730 false)))
(assert
 (let (($x741 (xor (xor (xor (xor (xor e_1 e_15) e_39) e_49) e_57) e_71)))
 (= $x741 false)))
(assert
 (let (($x752 (xor (xor (xor (xor (xor e_2 e_16) e_40) e_50) e_58) e_66)))
 (= $x752 false)))
(assert
 (let (($x763 (xor (xor (xor (xor (xor e_3 e_17) e_41) e_51) e_59) e_67)))
 (= $x763 false)))
(assert
 (let (($x774 (xor (xor (xor (xor (xor e_0 e_10) e_18) e_58) e_60) e_74)))
 (= $x774 false)))
(assert
 (let (($x785 (xor (xor (xor (xor (xor e_1 e_11) e_19) e_59) e_61) e_75)))
 (= $x785 false)))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_6) e_20) e_54) e_62) e_76) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_7) e_21) e_55) e_63) e_77) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_8) e_22) e_56) e_64) e_72) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_9) e_23) e_57) e_65) e_73) false))
(assert
 (let (($x839 (xor (xor (xor (xor (xor e_6 e_16) e_24) e_64) e_66) e_80)))
 (= $x839 false)))
(assert
 (let (($x850 (xor (xor (xor (xor (xor e_7 e_17) e_25) e_65) e_67) e_81)))
 (= $x850 false)))
(assert
 (let (($x861 (xor (xor (xor (xor (xor e_8 e_12) e_26) e_60) e_68) e_82)))
 (= $x861 false)))
(assert
 (let (($x872 (xor (xor (xor (xor (xor e_9 e_13) e_27) e_61) e_69) e_83)))
 (= $x872 false)))
(assert
 (let (($x883 (xor (xor (xor (xor (xor e_10 e_14) e_28) e_62) e_70) e_78)))
 (= $x883 false)))
(assert
 (let (($x894 (xor (xor (xor (xor (xor e_11 e_15) e_29) e_63) e_71) e_79)))
 (= $x894 false)))
(assert
 (let (($x905 (xor (xor (xor (xor (xor e_12 e_22) e_30) e_44) e_70) e_72)))
 (= $x905 false)))
(assert
 (let (($x916 (xor (xor (xor (xor (xor e_13 e_23) e_31) e_45) e_71) e_73)))
 (= $x916 false)))
(assert
 (let (($x927 (xor (xor (xor (xor (xor e_14 e_18) e_32) e_46) e_66) e_74)))
 (= $x927 false)))
(assert
 (let (($x938 (xor (xor (xor (xor (xor e_15 e_19) e_33) e_47) e_67) e_75)))
 (= $x938 false)))
(assert
 (let (($x949 (xor (xor (xor (xor (xor e_16 e_20) e_34) e_42) e_68) e_76)))
 (= $x949 false)))
(assert
 (let (($x960 (xor (xor (xor (xor (xor e_17 e_21) e_35) e_43) e_69) e_77)))
 (= $x960 false)))
(assert
 (let (($x971 (xor (xor (xor (xor (xor e_18 e_28) e_36) e_50) e_76) e_78)))
 (= $x971 false)))
(assert
 (let (($x982 (xor (xor (xor (xor (xor e_19 e_29) e_37) e_51) e_77) e_79)))
 (= $x982 false)))
(assert
 (let (($x993 (xor (xor (xor (xor (xor e_20 e_24) e_38) e_52) e_72) e_80)))
 (= $x993 false)))
(assert
 (let (($x1004 (xor (xor (xor (xor (xor e_21 e_25) e_39) e_53) e_73) e_81)))
 (= $x1004 false)))
(assert
 (let (($x1015 (xor (xor (xor (xor (xor e_22 e_26) e_40) e_48) e_74) e_82)))
 (= $x1015 false)))
(assert
 (let (($x1026 (xor (xor (xor (xor (xor e_23 e_27) e_41) e_49) e_75) e_83)))
 (= $x1026 false)))
(assert
 (let (($x1037 (xor (xor (xor (xor (xor (xor e_0 e_2) e_4) e_6) e_8) e_10) e_12)))
 (= log_0 (xor (xor (xor (xor (xor $x1037 e_14) e_16) e_24) e_26) e_28))))
(assert
 (let (($x1061 (xor (xor (xor (xor (xor (xor e_1 e_3) e_5) e_7) e_9) e_11) e_13)))
 (= log_1 (xor (xor (xor (xor (xor $x1061 e_15) e_17) e_25) e_27) e_29))))
(assert
 (let (($x1084 (xor (xor (xor (xor (xor (xor e_6 e_8) e_10) e_12) e_14) e_16) e_18)))
 (let (($x1086 (xor (xor $x1084 e_20) e_22)))
 (= log_2 (xor (xor (xor $x1086 e_30) e_32) e_34)))))
(assert
 (let (($x1107 (xor (xor (xor (xor (xor (xor e_7 e_9) e_11) e_13) e_15) e_17) e_19)))
 (let (($x1109 (xor (xor $x1107 e_21) e_23)))
 (= log_3 (xor (xor (xor $x1109 e_31) e_33) e_35)))))
(assert
 (let (($x1131 (xor (xor (xor (xor (xor (xor e_2 e_4) e_6) e_14) e_16) e_20) e_22)))
 (= log_4 (xor (xor (xor $x1131 e_24) e_30) e_36))))
(assert
 (let (($x1150 (xor (xor (xor (xor (xor (xor e_3 e_5) e_7) e_15) e_17) e_21) e_23)))
 (= log_5 (xor (xor (xor $x1150 e_25) e_31) e_37))))
(assert
 (let (($x1084 (xor (xor (xor (xor (xor (xor e_6 e_8) e_10) e_12) e_14) e_16) e_18)))
 (let (($x1086 (xor (xor $x1084 e_20) e_22)))
 (= log_6 (xor (xor (xor $x1086 e_42) e_44) e_46)))))
(assert
 (let (($x1107 (xor (xor (xor (xor (xor (xor e_7 e_9) e_11) e_13) e_15) e_17) e_19)))
 (let (($x1109 (xor (xor $x1107 e_21) e_23)))
 (= log_7 (xor (xor (xor $x1109 e_43) e_45) e_47)))))
(assert
 (let (($x1188 (xor (xor (xor (xor (xor (xor e_0 e_4) e_6) e_20) e_22) e_24) e_42)))
 (= log_8 (xor $x1188 e_48))))
(assert
 (let (($x1206 (xor (xor (xor (xor (xor (xor e_1 e_5) e_7) e_21) e_23) e_25) e_43)))
 (= log_9 (xor $x1206 e_49))))
(assert
 (let (($x1223 (xor (xor (xor (xor (xor (xor e_2 e_6) e_8) e_14) e_16) e_20) e_22)))
 (= log_10 (xor (xor (xor $x1223 e_30) e_42) e_54))))
(assert
 (let (($x1243 (xor (xor (xor (xor (xor (xor e_3 e_7) e_9) e_15) e_17) e_21) e_23)))
 (= log_11 (xor (xor (xor $x1243 e_31) e_43) e_55))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7 log_8 log_9 log_10 log_11))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59 e_60 e_61 e_62 e_63 e_64 e_65 e_66 e_67 e_68 e_69 e_70 e_71 e_72 e_73 e_74 e_75 e_76 e_77 e_78 e_79 e_80 e_81 e_82 e_83))
(check-sat)

