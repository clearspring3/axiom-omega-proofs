; AXIOM-OMEGA Standalone Formal Proof Certificate
; Theorem: qldpc_bb_72_8_6_6x6_dist_ge_6
; BB_[[72,8,6]]_6x6 weight-6 qLDPC formal UNSAT proof: no X-logical of weight <= 5 exists (proves d_X >= 6)
; Expected result: unsat

; benchmark generated from python API
(set-info :status unknown)
(declare-fun e_66 () Bool)
(declare-fun e_41 () Bool)
(declare-fun e_36 () Bool)
(declare-fun e_12 () Bool)
(declare-fun e_2 () Bool)
(declare-fun e_0 () Bool)
(declare-fun e_67 () Bool)
(declare-fun e_37 () Bool)
(declare-fun e_13 () Bool)
(declare-fun e_3 () Bool)
(declare-fun e_1 () Bool)
(declare-fun e_68 () Bool)
(declare-fun e_38 () Bool)
(declare-fun e_14 () Bool)
(declare-fun e_4 () Bool)
(declare-fun e_69 () Bool)
(declare-fun e_39 () Bool)
(declare-fun e_15 () Bool)
(declare-fun e_5 () Bool)
(declare-fun e_70 () Bool)
(declare-fun e_40 () Bool)
(declare-fun e_16 () Bool)
(declare-fun e_71 () Bool)
(declare-fun e_17 () Bool)
(declare-fun e_47 () Bool)
(declare-fun e_42 () Bool)
(declare-fun e_18 () Bool)
(declare-fun e_8 () Bool)
(declare-fun e_6 () Bool)
(declare-fun e_43 () Bool)
(declare-fun e_19 () Bool)
(declare-fun e_9 () Bool)
(declare-fun e_7 () Bool)
(declare-fun e_44 () Bool)
(declare-fun e_20 () Bool)
(declare-fun e_10 () Bool)
(declare-fun e_45 () Bool)
(declare-fun e_21 () Bool)
(declare-fun e_11 () Bool)
(declare-fun e_46 () Bool)
(declare-fun e_22 () Bool)
(declare-fun e_23 () Bool)
(declare-fun e_53 () Bool)
(declare-fun e_48 () Bool)
(declare-fun e_24 () Bool)
(declare-fun e_49 () Bool)
(declare-fun e_25 () Bool)
(declare-fun e_50 () Bool)
(declare-fun e_26 () Bool)
(declare-fun e_51 () Bool)
(declare-fun e_27 () Bool)
(declare-fun e_52 () Bool)
(declare-fun e_28 () Bool)
(declare-fun e_29 () Bool)
(declare-fun e_59 () Bool)
(declare-fun e_54 () Bool)
(declare-fun e_30 () Bool)
(declare-fun e_55 () Bool)
(declare-fun e_31 () Bool)
(declare-fun e_56 () Bool)
(declare-fun e_32 () Bool)
(declare-fun e_57 () Bool)
(declare-fun e_33 () Bool)
(declare-fun e_58 () Bool)
(declare-fun e_34 () Bool)
(declare-fun e_35 () Bool)
(declare-fun e_65 () Bool)
(declare-fun e_60 () Bool)
(declare-fun e_61 () Bool)
(declare-fun e_62 () Bool)
(declare-fun e_63 () Bool)
(declare-fun e_64 () Bool)
(declare-fun log_0 () Bool)
(declare-fun log_1 () Bool)
(declare-fun log_2 () Bool)
(declare-fun log_3 () Bool)
(declare-fun log_4 () Bool)
(declare-fun log_5 () Bool)
(declare-fun log_6 () Bool)
(declare-fun log_7 () Bool)
(assert
 (= (xor (xor (xor (xor (xor e_0 e_2) e_12) e_36) e_41) e_66) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_3) e_13) e_36) e_37) e_67) false))
(assert
 (= (xor (xor (xor (xor (xor e_2 e_4) e_14) e_37) e_38) e_68) false))
(assert
 (= (xor (xor (xor (xor (xor e_3 e_5) e_15) e_38) e_39) e_69) false))
(assert
 (= (xor (xor (xor (xor (xor e_0 e_4) e_16) e_39) e_40) e_70) false))
(assert
 (= (xor (xor (xor (xor (xor e_1 e_5) e_17) e_40) e_41) e_71) false))
(assert
 (= (xor (xor (xor (xor (xor e_6 e_8) e_18) e_36) e_42) e_47) false))
(assert
 (= (xor (xor (xor (xor (xor e_7 e_9) e_19) e_37) e_42) e_43) false))
(assert
 (let (($x1715 (xor (xor (xor (xor (xor e_8 e_10) e_20) e_38) e_43) e_44)))
 (= $x1715 false)))
(assert
 (let (($x611 (xor (xor (xor (xor (xor e_9 e_11) e_21) e_39) e_44) e_45)))
 (= $x611 false)))
(assert
 (let (($x4301 (xor (xor (xor (xor (xor e_6 e_10) e_22) e_40) e_45) e_46)))
 (= $x4301 false)))
(assert
 (let (($x2675 (xor (xor (xor (xor (xor e_7 e_11) e_23) e_41) e_46) e_47)))
 (= $x2675 false)))
(assert
 (let (($x9304 (xor (xor (xor (xor (xor e_12 e_14) e_24) e_42) e_48) e_53)))
 (= $x9304 false)))
(assert
 (let (($x7580 (xor (xor (xor (xor (xor e_13 e_15) e_25) e_43) e_48) e_49)))
 (= $x7580 false)))
(assert
 (let (($x8751 (xor (xor (xor (xor (xor e_14 e_16) e_26) e_44) e_49) e_50)))
 (= $x8751 false)))
(assert
 (let (($x3973 (xor (xor (xor (xor (xor e_15 e_17) e_27) e_45) e_50) e_51)))
 (= $x3973 false)))
(assert
 (let (($x2018 (xor (xor (xor (xor (xor e_12 e_16) e_28) e_46) e_51) e_52)))
 (= $x2018 false)))
(assert
 (let (($x9898 (xor (xor (xor (xor (xor e_13 e_17) e_29) e_47) e_52) e_53)))
 (= $x9898 false)))
(assert
 (let (($x7292 (xor (xor (xor (xor (xor e_18 e_20) e_30) e_48) e_54) e_59)))
 (= $x7292 false)))
(assert
 (let (($x6159 (xor (xor (xor (xor (xor e_19 e_21) e_31) e_49) e_54) e_55)))
 (= $x6159 false)))
(assert
 (let (($x8215 (xor (xor (xor (xor (xor e_20 e_22) e_32) e_50) e_55) e_56)))
 (= $x8215 false)))
(assert
 (let (($x9429 (xor (xor (xor (xor (xor e_21 e_23) e_33) e_51) e_56) e_57)))
 (= $x9429 false)))
(assert
 (let (($x6833 (xor (xor (xor (xor (xor e_18 e_22) e_34) e_52) e_57) e_58)))
 (= $x6833 false)))
(assert
 (let (($x9726 (xor (xor (xor (xor (xor e_19 e_23) e_35) e_53) e_58) e_59)))
 (= $x9726 false)))
(assert
 (let (($x8472 (xor (xor (xor (xor (xor e_0 e_24) e_26) e_54) e_60) e_65)))
 (= $x8472 false)))
(assert
 (let (($x8440 (xor (xor (xor (xor (xor e_1 e_25) e_27) e_55) e_60) e_61)))
 (= $x8440 false)))
(assert
 (let (($x5325 (xor (xor (xor (xor (xor e_2 e_26) e_28) e_56) e_61) e_62)))
 (= $x5325 false)))
(assert
 (let (($x7606 (xor (xor (xor (xor (xor e_3 e_27) e_29) e_57) e_62) e_63)))
 (= $x7606 false)))
(assert
 (let (($x3111 (xor (xor (xor (xor (xor e_4 e_24) e_28) e_58) e_63) e_64)))
 (= $x3111 false)))
(assert
 (let (($x5364 (xor (xor (xor (xor (xor e_5 e_25) e_29) e_59) e_64) e_65)))
 (= $x5364 false)))
(assert
 (let (($x7520 (xor (xor (xor (xor (xor e_6 e_30) e_32) e_60) e_66) e_71)))
 (= $x7520 false)))
(assert
 (let (($x1925 (xor (xor (xor (xor (xor e_7 e_31) e_33) e_61) e_66) e_67)))
 (= $x1925 false)))
(assert
 (let (($x5724 (xor (xor (xor (xor (xor e_8 e_32) e_34) e_62) e_67) e_68)))
 (= $x5724 false)))
(assert
 (let (($x6865 (xor (xor (xor (xor (xor e_9 e_33) e_35) e_63) e_68) e_69)))
 (= $x6865 false)))
(assert
 (let (($x9804 (xor (xor (xor (xor (xor e_10 e_30) e_34) e_64) e_69) e_70)))
 (= $x9804 false)))
(assert
 (let (($x2477 (xor (xor (xor (xor (xor e_11 e_31) e_35) e_65) e_70) e_71)))
 (= $x2477 false)))
(assert
 (let (($x649 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_5) e_8) e_10) e_13)))
 (let (($x1709 (xor (xor (xor (xor (xor (xor $x649 e_14) e_15) e_16) e_18) e_22) e_24)))
 (= log_0 (xor (xor (xor (xor (xor $x1709 e_27) e_28) e_29) e_30) e_32)))))
(assert
 (let (($x5977 (xor (xor (xor (xor (xor (xor e_0 e_1) e_2) e_3) e_9) e_11) e_14)))
 (let (($x9437 (xor (xor (xor (xor (xor (xor $x5977 e_15) e_16) e_17) e_19) e_23) e_24)))
 (= log_1 (xor (xor (xor (xor (xor $x9437 e_25) e_28) e_29) e_31) e_33)))))
(assert
 (let (($x5715 (xor (xor (xor (xor (xor (xor e_0 e_3) e_4) e_5) e_6) e_8) e_12)))
 (let (($x3541 (xor (xor (xor (xor (xor (xor $x5715 e_13) e_14) e_17) e_20) e_22) e_25)))
 (= log_2 (xor (xor (xor (xor (xor $x3541 e_26) e_27) e_28) e_30) e_34)))))
(assert
 (let (($x1279 (xor (xor (xor (xor (xor (xor e_0 e_1) e_4) e_5) e_7) e_9) e_12)))
 (let (($x9714 (xor (xor (xor (xor (xor (xor $x1279 e_13) e_14) e_15) e_21) e_23) e_26)))
 (= log_3 (xor (xor (xor (xor (xor $x9714 e_27) e_28) e_29) e_31) e_35)))))
(assert
 (let (($x6116 (xor (xor (xor (xor (xor (xor e_6 e_8) e_12) e_13) e_14) e_17) e_18)))
 (let (($x7027 (xor (xor (xor (xor (xor (xor $x6116 e_20) e_22) e_24) e_25) e_26) e_27)))
 (= log_4 (xor (xor (xor $x7027 e_28) e_29) e_36)))))
(assert
 (let (($x1922 (xor (xor (xor (xor (xor (xor e_7 e_9) e_12) e_13) e_14) e_15) e_19)))
 (let (($x8798 (xor (xor (xor (xor (xor (xor $x1922 e_21) e_23) e_24) e_25) e_26) e_27)))
 (= log_5 (xor (xor (xor $x8798 e_28) e_29) e_37)))))
(assert
 (let (($x6856 (xor (xor (xor (xor (xor e_8 e_10) e_13) e_14) e_15) e_16)))
 (let (($x219 (xor (xor (xor (xor (xor (xor $x6856 e_18) e_20) e_22) e_24) e_25) e_26)))
 (= log_6 (xor (xor (xor (xor $x219 e_27) e_28) e_29) e_38)))))
(assert
 (let (($x7198 (xor (xor (xor (xor (xor e_9 e_11) e_14) e_15) e_16) e_17)))
 (let (($x6543 (xor (xor (xor (xor (xor (xor $x7198 e_19) e_21) e_23) e_24) e_25) e_26)))
 (= log_7 (xor (xor (xor (xor $x6543 e_27) e_28) e_29) e_39)))))
(assert
 (or log_0 log_1 log_2 log_3 log_4 log_5 log_6 log_7))
(assert
 ((_ at-most 5) e_0 e_1 e_2 e_3 e_4 e_5 e_6 e_7 e_8 e_9 e_10 e_11 e_12 e_13 e_14 e_15 e_16 e_17 e_18 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28 e_29 e_30 e_31 e_32 e_33 e_34 e_35 e_36 e_37 e_38 e_39 e_40 e_41 e_42 e_43 e_44 e_45 e_46 e_47 e_48 e_49 e_50 e_51 e_52 e_53 e_54 e_55 e_56 e_57 e_58 e_59 e_60 e_61 e_62 e_63 e_64 e_65 e_66 e_67 e_68 e_69 e_70 e_71))
(check-sat)

