; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_2bga_d18_72_8_6_dist_ge_6
; 2BGA_D18_[[72,8,6]] (Non-Abelian 2BGA weight-6 qLDPC) formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_53 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_71 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_59 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_60 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_61 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_62 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_63 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_64 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_65 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_66 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_67 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_68 () Bool)
(declare-fun e_69 () Bool)
(declare-fun e_70 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_1) e_11) e_36) e_40) e_53) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_2) e_12) e_36) e_37) e_41) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_3) e_13) e_37) e_38) e_42) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_4) e_14) e_38) e_39) e_43) false))
(assert
 (= (xor (xor (xor (xor (xor e_4 e_5) e_15) e_39) e_40) e_44) false))
(assert
 (= (xor (xor (xor (xor (xor e_5 e_6) e_16) e_40) e_41) e_45) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_7) e_17) e_41) e_42) e_46) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_7) e_8) e_42) e_43) e_47) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_8) e_9) e_43) e_44) e_48) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_9) e_10) e_44) e_45) e_49) false))
(assert
 (let (($x1018 (xor (xor (xor (xor (xor e_3 e_10) e_11) e_45) e_46) e_50)))
 (= $x1018 false)))
(assert
 (let (($x995 (xor (xor (xor (xor (xor e_4 e_11) e_12) e_46) e_47) e_51)))
 (= $x995 false)))
(assert
 (let (($x972 (xor (xor (xor (xor (xor e_5 e_12) e_13) e_47) e_48) e_52)))
 (= $x972 false)))
(assert
 (let (($x949 (xor (xor (xor (xor (xor e_6 e_13) e_14) e_48) e_49) e_53)))
 (= $x949 false)))
(assert
 (let (($x925 (xor (xor (xor (xor (xor e_7 e_14) e_15) e_36) e_49) e_50)))
 (= $x925 false)))
(assert
 (let (($x904 (xor (xor (xor (xor (xor e_8 e_15) e_16) e_37) e_50) e_51)))
 (= $x904 false)))
(assert
 (let (($x894 (xor (xor (xor (xor (xor e_9 e_16) e_17) e_38) e_51) e_52)))
 (= $x894 false)))
(assert
 (let (($x874 (xor (xor (xor (xor (xor e_0 e_10) e_17) e_39) e_52) e_53)))
 (= $x874 false)))
(assert
 (let (($x852 (xor (xor (xor (xor (xor e_18 e_25) e_35) e_54) e_58) e_71)))
 (= $x852 false)))
(assert
 (let (($x814 (xor (xor (xor (xor (xor e_18 e_19) e_26) e_54) e_55) e_59)))
 (= $x814 false)))
(assert
 (let (($x829 (xor (xor (xor (xor (xor e_19 e_20) e_27) e_55) e_56) e_60)))
 (= $x829 false)))
(assert
 (let (($x784 (xor (xor (xor (xor (xor e_20 e_21) e_28) e_56) e_57) e_61)))
 (= $x784 false)))
(assert
 (let (($x1255 (xor (xor (xor (xor (xor e_21 e_22) e_29) e_57) e_58) e_62)))
 (= $x1255 false)))
(assert
 (let (($x1278 (xor (xor (xor (xor (xor e_22 e_23) e_30) e_58) e_59) e_63)))
 (= $x1278 false)))
(assert
 (let (($x1287 (xor (xor (xor (xor (xor e_23 e_24) e_31) e_59) e_60) e_64)))
 (= $x1287 false)))
(assert
 (let (($x1340 (xor (xor (xor (xor (xor e_24 e_25) e_32) e_60) e_61) e_65)))
 (= $x1340 false)))
(assert
 (let (($x1304 (xor (xor (xor (xor (xor e_25 e_26) e_33) e_61) e_62) e_66)))
 (= $x1304 false)))
(assert
 (let (($x1316 (xor (xor (xor (xor (xor e_26 e_27) e_34) e_62) e_63) e_67)))
 (= $x1316 false)))
(assert
 (let (($x1111 (xor (xor (xor (xor (xor e_27 e_28) e_35) e_63) e_64) e_68)))
 (= $x1111 false)))
(assert
 (let (($x1074 (xor (xor (xor (xor (xor e_18 e_28) e_29) e_64) e_65) e_69)))
 (= $x1074 false)))
(assert
 (let (($x1054 (xor (xor (xor (xor (xor e_19 e_29) e_30) e_65) e_66) e_70)))
 (= $x1054 false)))
(assert
 (let (($x1031 (xor (xor (xor (xor (xor e_20 e_30) e_31) e_66) e_67) e_71)))
 (= $x1031 false)))
(assert
 (let (($x1011 (xor (xor (xor (xor (xor e_21 e_31) e_32) e_54) e_67) e_68)))
 (= $x1011 false)))
(assert
 (let (($x990 (xor (xor (xor (xor (xor e_22 e_32) e_33) e_55) e_68) e_69)))
 (= $x990 false)))
(assert
 (let (($x953 (xor (xor (xor (xor (xor e_23 e_33) e_34) e_56) e_69) e_70)))
 (= $x953 false)))
(assert
 (let (($x933 (xor (xor (xor (xor (xor e_24 e_34) e_35) e_57) e_70) e_71)))
 (= $x933 false)))
(assert
 (let (($x910 (xor (xor (xor (xor (xor (xor e_0 e_1) e_3) e_4) e_6) e_7) e_9)))
 (= log_0 (xor (xor (xor (xor (xor $x910 e_10) e_12) e_13) e_15) e_16))))
(assert
 (let (($x869 (xor (xor (xor (xor (xor (xor e_0 e_2) e_3) e_5) e_6) e_8) e_9)))
 (= log_1 (xor (xor (xor (xor (xor $x869 e_11) e_12) e_14) e_15) e_17))))
(assert
 (let (($x843 (xor (xor (xor (xor (xor e_18 e_19) e_21) e_22) e_24) e_25)))
 (let (($x823 (xor (xor (xor (xor (xor (xor $x843 e_27) e_28) e_30) e_31) e_33) e_34)))
 (= log_2 $x823))))
(assert
 (let (($x1555 (xor (xor (xor (xor (xor e_18 e_20) e_21) e_23) e_24) e_26)))
 (let (($x1561 (xor (xor (xor (xor (xor (xor $x1555 e_27) e_29) e_30) e_32) e_33) e_35)))
 (= log_3 $x1561))))
(assert
 (let (($x1578 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_3) e_4) e_6) e_8)))
 (= log_4 (xor (xor (xor (xor (xor $x1578 e_11) e_13) e_14) e_15) e_36))))
(assert
 (let (($x1600 (xor (xor (xor (xor (xor (xor e_0 e_2) e_5) e_6) e_10) e_13) e_14)))
 (= log_5 (xor $x1600 e_37))))
(assert
 (let (($x1614 (xor (xor (xor (xor (xor e_18 e_19) e_20) e_21) e_22) e_24)))
 (= log_6 (xor (xor (xor (xor $x1614 e_27) e_28) e_32) e_54))))
(assert
 (let (($x1633 (xor (xor (xor (xor (xor e_19 e_20) e_21) e_22) e_23) e_25)))
 (= log_7 (xor (xor (xor (xor $x1633 e_28) e_29) e_33) e_55))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59 e_60 e_61 e_62 e_63 e_64 e_65 e_66 e_67 e_68 e_69 e_70 e_71))
(check-sat)

