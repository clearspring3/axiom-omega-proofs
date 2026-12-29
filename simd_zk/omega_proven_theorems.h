/* ==========================================================================
 * AXIOM-OMEGA FORMALLY PROVEN UNIVERSAL BIT-VECTOR THEOREM LIBRARY
 * Generated autonomously by ClearSpring Research Lab (AXIOM-OMEGA).
 * Every function below is formally certified UNSAT in Z3 BitVec(W) across
 * W in {8, 16, 32, 64, 128} with ZERO constant operands.
 * ========================================================================== */
#ifndef AXIOM_OMEGA_PROVEN_THEOREMS_H
#define AXIOM_OMEGA_PROVEN_THEOREMS_H

#include <stdint.h>

/* zero_cmp_unsigned_min: Unsigned min(a,b) with ZERO constants and ZERO vpcmpgt comparisons!
 * Formula (4 ops, depth 3, 0 consts): t0 = msb_blend(b, a, b); t1 = msb_blend(a, b, a); t2 = (t1 - t0); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0154s)', 'W=16': 'UNSAT (0.0166s)', 'W=32': 'UNSAT (0.0284s)', 'W=64': 'UNSAT (0.0524s)', 'W=128': 'UNSAT (0.1485s)'} */
static inline uint64_t omega_zero_cmp_unsigned_min(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)b < 0) ? a : b);
    uint64_t t1 = (((int64_t)a < 0) ? b : a);
    uint64_t t2 = (t1 - t0);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_cmp_unsigned_max: Unsigned max(a,b) with ZERO constants and ZERO vpcmpgt comparisons!
 * Formula (4 ops, depth 3, 0 consts): t0 = msb_blend(b, a, a); t1 = msb_blend(a, b, b); t2 = (t0 - t1); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0129s)', 'W=16': 'UNSAT (0.0148s)', 'W=32': 'UNSAT (0.0337s)', 'W=64': 'UNSAT (0.0463s)', 'W=128': 'UNSAT (0.1193s)'} */
static inline uint64_t omega_zero_cmp_unsigned_max(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)a < 0) ? a : b);
    uint64_t t1 = (((int64_t)b < 0) ? b : a);
    uint64_t t2 = (t0 - t1);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_cmp_unsigned_sat_sub: Unsigned saturating sub max(0, a-b) with ZERO constants and ZERO vpcmpgt!
 * Formula (6 ops, depth 3, 0 consts): t0 = msb_blend(b, a, b); t1 = (a - t0); t2 = msb_blend(a, b, a); t3 = (a - t2); t4 = (t2 - t0); t5 = msb_blend(t1, t3, t4)
 * Proofs: {'W=8': 'UNSAT (0.0171s)', 'W=16': 'UNSAT (0.0410s)', 'W=32': 'UNSAT (0.0557s)', 'W=64': 'UNSAT (0.1281s)', 'W=128': 'UNSAT (0.3603s)'} */
static inline uint64_t omega_zero_cmp_unsigned_sat_sub(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)b < 0) ? a : b);
    uint64_t t1 = (a - t0);
    uint64_t t2 = (((int64_t)a < 0) ? b : a);
    uint64_t t3 = (a - t2);
    uint64_t t4 = (t2 - t0);
    uint64_t t5 = (((int64_t)t4 < 0) ? t3 : t1);
    return t5;
}

/* zero_cmp_signed_min: Signed min(a,b) with ZERO constants and ZERO vpcmpgt!
 * Formula (4 ops, depth 3, 0 consts): t0 = msb_blend(a, b, b); t1 = msb_blend(b, a, a); t2 = (t1 - t0); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0120s)', 'W=16': 'UNSAT (0.0151s)', 'W=32': 'UNSAT (0.0268s)', 'W=64': 'UNSAT (0.0602s)', 'W=128': 'UNSAT (0.1291s)'} */
static inline uint64_t omega_zero_cmp_signed_min(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)b < 0) ? b : a);
    uint64_t t1 = (((int64_t)a < 0) ? a : b);
    uint64_t t2 = (t1 - t0);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_cmp_signed_max: Signed max(a,b) with ZERO constants and ZERO vpcmpgt!
 * Formula (4 ops, depth 3, 0 consts): t0 = msb_blend(a, b, a); t1 = msb_blend(b, a, b); t2 = (t0 - t1); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0152s)', 'W=16': 'UNSAT (0.0169s)', 'W=32': 'UNSAT (0.0263s)', 'W=64': 'UNSAT (0.0606s)', 'W=128': 'UNSAT (0.1293s)'} */
static inline uint64_t omega_zero_cmp_signed_max(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)a < 0) ? b : a);
    uint64_t t1 = (((int64_t)b < 0) ? a : b);
    uint64_t t2 = (t0 - t1);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_const_unsigned_lt_mask: Unsigned (a < b) full-width mask using signed-only SIMD, ZERO constants!
 * Formula (4 ops, depth 2, 0 consts): t0 = (b >_s a); t1 = (a >_s b); t2 = (a ^ b); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0066s)', 'W=16': 'UNSAT (0.0062s)', 'W=32': 'UNSAT (0.0059s)', 'W=64': 'UNSAT (0.0068s)', 'W=128': 'UNSAT (0.0095s)'} */
static inline uint64_t omega_zero_const_unsigned_lt_mask(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)b > (int64_t)a) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t1 = (((int64_t)a > (int64_t)b) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t2 = (a ^ b);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_const_unsigned_gt_mask: Unsigned (a > b) full-width mask using signed-only SIMD, ZERO constants!
 * Formula (4 ops, depth 2, 0 consts): t0 = (a >_s b); t1 = (b >_s a); t2 = (a ^ b); t3 = msb_blend(t0, t1, t2)
 * Proofs: {'W=8': 'UNSAT (0.0068s)', 'W=16': 'UNSAT (0.0076s)', 'W=32': 'UNSAT (0.0089s)', 'W=64': 'UNSAT (0.0106s)', 'W=128': 'UNSAT (0.0131s)'} */
static inline uint64_t omega_zero_const_unsigned_gt_mask(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)a > (int64_t)b) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t1 = (((int64_t)b > (int64_t)a) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t2 = (a ^ b);
    uint64_t t3 = (((int64_t)t2 < 0) ? t1 : t0);
    return t3;
}

/* zero_const_unsigned_carry_mask: Unsigned add carry-out mask (a + b >= 2^W) with ZERO constants!
 * Formula (5 ops, depth 3, 0 consts): t0 = (a + b); t1 = (a >_s t0); t2 = (t0 >_s a); t3 = (a ^ t0); t4 = msb_blend(t1, t2, t3)
 * Proofs: {'W=8': 'UNSAT (0.0080s)', 'W=16': 'UNSAT (0.0080s)', 'W=32': 'UNSAT (0.0080s)', 'W=64': 'UNSAT (0.0076s)', 'W=128': 'UNSAT (0.0086s)'} */
static inline uint64_t omega_zero_const_unsigned_carry_mask(uint64_t a, uint64_t b) {
    uint64_t t0 = (a + b);
    uint64_t t1 = (((int64_t)a > (int64_t)t0) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t2 = (((int64_t)t0 > (int64_t)a) ? ~UINT64_C(0) : UINT64_C(0));
    uint64_t t3 = (a ^ t0);
    uint64_t t4 = (((int64_t)t3 < 0) ? t2 : t1);
    return t4;
}

/* zero_const_signed_add_ovf_msb: Signed overflow MSB detector with ZERO constants/compares!
 * Formula (5 ops, depth 3, 0 consts): t0 = (a & b); t1 = (a ^ b); t2 = (a + b); t3 = (~t1 & t2); t4 = (t0 ^ t3)
 * Proofs: {'W=8': 'UNSAT (0.0111s)', 'W=16': 'UNSAT (0.0136s)', 'W=32': 'UNSAT (0.0237s)', 'W=64': 'UNSAT (0.0367s)', 'W=128': 'UNSAT (0.0414s)'} */
static inline uint64_t omega_zero_const_signed_add_ovf_msb(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    uint64_t t1 = (a ^ b);
    uint64_t t2 = (a + b);
    uint64_t t3 = ((~t1) & t2);
    uint64_t t4 = (t0 ^ t3);
    return t4;
}

/* zero_const_uavg_floor: Overflow-free floor((a+b)/2) unsigned average, ZERO constants!
 * Formula (4 ops, depth 3, 0 consts): t0 = (a & b); t1 = (a ^ b); t2 = (t1 >>_u 1); t3 = (t0 + t2)
 * Proofs: {'W=8': 'UNSAT (0.0017s)', 'W=16': 'UNSAT (0.0014s)', 'W=32': 'UNSAT (0.0017s)', 'W=64': 'UNSAT (0.0015s)', 'W=128': 'UNSAT (0.0014s)'} */
static inline uint64_t omega_zero_const_uavg_floor(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    uint64_t t1 = (a ^ b);
    uint64_t t2 = (t1 >> 1);
    uint64_t t3 = (t0 + t2);
    return t3;
}

/* zero_const_uavg_ceil: Overflow-free ceil((a+b)/2) unsigned average, ZERO constants!
 * Formula (4 ops, depth 3, 0 consts): t0 = (a | b); t1 = (a ^ b); t2 = (t1 >>_u 1); t3 = (t0 - t2)
 * Proofs: {'W=8': 'UNSAT (0.0012s)', 'W=16': 'UNSAT (0.0011s)', 'W=32': 'UNSAT (0.0011s)', 'W=64': 'UNSAT (0.0012s)', 'W=128': 'UNSAT (0.0012s)'} */
static inline uint64_t omega_zero_const_uavg_ceil(uint64_t a, uint64_t b) {
    uint64_t t0 = (a | b);
    uint64_t t1 = (a ^ b);
    uint64_t t2 = (t1 >> 1);
    uint64_t t3 = (t0 - t2);
    return t3;
}

/* zero_const_savg_floor: Overflow-free floor((a+b)/2) signed average, ZERO constants!
 * Formula (4 ops, depth 3, 0 consts): t0 = (a & b); t1 = (a ^ b); t2 = (t1 >>_s 1); t3 = (t0 + t2)
 * Proofs: {'W=8': 'UNSAT (0.0018s)', 'W=16': 'UNSAT (0.0012s)', 'W=32': 'UNSAT (0.0014s)', 'W=64': 'UNSAT (0.0014s)', 'W=128': 'UNSAT (0.0011s)'} */
static inline uint64_t omega_zero_const_savg_floor(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    uint64_t t1 = (a ^ b);
    uint64_t t2 = ((uint64_t)((int64_t)t1 >> 1));
    uint64_t t3 = (t0 + t2);
    return t3;
}

/* zero_const_savg_ceil: Overflow-free ceil((a+b)/2) signed average, ZERO constants!
 * Formula (4 ops, depth 3, 0 consts): t0 = (a | b); t1 = (a ^ b); t2 = (t1 >>_s 1); t3 = (t0 - t2)
 * Proofs: {'W=8': 'UNSAT (0.0008s)', 'W=16': 'UNSAT (0.0009s)', 'W=32': 'UNSAT (0.0016s)', 'W=64': 'UNSAT (0.0015s)', 'W=128': 'UNSAT (0.0010s)'} */
static inline uint64_t omega_zero_const_savg_ceil(uint64_t a, uint64_t b) {
    uint64_t t0 = (a | b);
    uint64_t t1 = (a ^ b);
    uint64_t t2 = ((uint64_t)((int64_t)t1 >> 1));
    uint64_t t3 = (t0 - t2);
    return t3;
}

/* --- Autonomously Mined Cross-Domain Algebraic Reductions --- */
/* omega_auto_thm_01 [BOS -> B]: t0 = (a ^ b); t1 = (a >>_u 1); t2 = msb_blend(t0, a, t1)  ===  t0 = (a ^ b) */
static inline uint64_t omega_auto_thm_01(uint64_t a, uint64_t b) {
    uint64_t t0 = (a ^ b);
    return t0;
}

/* omega_auto_thm_02 [BOS -> B]: t0 = (a & b); t1 = (a >>_u 1); t2 = msb_blend(t0, a, t1)  ===  t0 = (a & b) */
static inline uint64_t omega_auto_thm_02(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    return t0;
}

/* omega_auto_thm_03 [BOS -> B]: t0 = (a | b); t1 = (a >>_u 1); t2 = msb_blend(t0, a, t1)  ===  t0 = (a | b) */
static inline uint64_t omega_auto_thm_03(uint64_t a, uint64_t b) {
    uint64_t t0 = (a | b);
    return t0;
}

/* omega_auto_thm_04 [AOS -> A]: t0 = (a + b); t1 = (a >>_u 1); t2 = msb_blend(t0, a, t1)  ===  t0 = (a + b) */
static inline uint64_t omega_auto_thm_04(uint64_t a, uint64_t b) {
    uint64_t t0 = (a + b);
    return t0;
}

/* omega_auto_thm_05 [AOS -> A]: t0 = (a - b); t1 = (a >>_u 1); t2 = msb_blend(t0, a, t1)  ===  t0 = (a - b) */
static inline uint64_t omega_auto_thm_05(uint64_t a, uint64_t b) {
    uint64_t t0 = (a - b);
    return t0;
}

/* omega_auto_thm_06 [BO -> O]: t0 = (a ^ b); t1 = msb_blend(a, b, a); t2 = (t0 ^ t1)  ===  t0 = msb_blend(b, a, a) */
static inline uint64_t omega_auto_thm_06(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)a < 0) ? a : b);
    return t0;
}

/* omega_auto_thm_07 [BO -> O]: t0 = (a | b); t1 = msb_blend(a, b, a); t2 = (t0 & t1)  ===  t0 = msb_blend(a, b, a) */
static inline uint64_t omega_auto_thm_07(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)a < 0) ? b : a);
    return t0;
}

/* omega_auto_thm_08 [AB -> B]: t0 = (a - b); t1 = (~a & b); t2 = (t0 + t1)  ===  t0 = (~b & a) */
static inline uint64_t omega_auto_thm_08(uint64_t a, uint64_t b) {
    uint64_t t0 = ((~b) & a);
    return t0;
}

/* omega_auto_thm_09 [ABO -> BO]: t0 = (a & b); t1 = msb_blend(a, t0, a); t2 = (a - t1)  ===  t0 = (~b & a); t1 = msb_blend(b, a, a); t2 = (t0 & t1) */
static inline uint64_t omega_auto_thm_09(uint64_t a, uint64_t b) {
    uint64_t t0 = ((~b) & a);
    uint64_t t1 = (((int64_t)a < 0) ? a : b);
    uint64_t t2 = (t0 & t1);
    return t2;
}

/* omega_auto_thm_10 [AO -> BO]: t0 = (a - b); t1 = msb_blend(a, t0, a); t2 = (a - t1)  ===  t0 = (a ^ b); t1 = msb_blend(a, t0, a); t2 = (a ^ t1) */
static inline uint64_t omega_auto_thm_10(uint64_t a, uint64_t b) {
    uint64_t t0 = (a ^ b);
    uint64_t t1 = (((int64_t)a < 0) ? t0 : a);
    uint64_t t2 = (a ^ t1);
    return t2;
}

/* omega_auto_thm_11 [AB -> B]: t0 = (a & b); t1 = (b - t0)  ===  t0 = (~a & b) */
static inline uint64_t omega_auto_thm_11(uint64_t a, uint64_t b) {
    uint64_t t0 = ((~a) & b);
    return t0;
}

/* omega_auto_thm_12 [ABO -> BO]: t0 = (a | b); t1 = msb_blend(a, b, a); t2 = (t0 - t1)  ===  t0 = (a & b); t1 = msb_blend(b, a, a); t2 = (t0 ^ t1) */
static inline uint64_t omega_auto_thm_12(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    uint64_t t1 = (((int64_t)a < 0) ? a : b);
    uint64_t t2 = (t0 ^ t1);
    return t2;
}

/* omega_auto_thm_13 [AO -> O]: t0 = (a + b); t1 = msb_blend(a, b, b); t2 = (t0 - t1)  ===  t0 = msb_blend(b, a, b) */
static inline uint64_t omega_auto_thm_13(uint64_t a, uint64_t b) {
    uint64_t t0 = (((int64_t)b < 0) ? a : b);
    return t0;
}

/* omega_auto_thm_14 [ABO -> BO]: t0 = msb_blend(a, b, a); t1 = (a & b); t2 = (t0 - t1)  ===  t0 = (a & b); t1 = msb_blend(a, b, a); t2 = (t0 ^ t1) */
static inline uint64_t omega_auto_thm_14(uint64_t a, uint64_t b) {
    uint64_t t0 = (a & b);
    uint64_t t1 = (((int64_t)a < 0) ? b : a);
    uint64_t t2 = (t0 ^ t1);
    return t2;
}

/* omega_auto_thm_15 [ABO -> BO]: t0 = (a | b); t1 = msb_blend(a, t0, a); t2 = (t1 - a)  ===  t0 = (~a & b); t1 = msb_blend(a, b, a); t2 = (t0 & t1) */
static inline uint64_t omega_auto_thm_15(uint64_t a, uint64_t b) {
    uint64_t t0 = ((~a) & b);
    uint64_t t1 = (((int64_t)a < 0) ? b : a);
    uint64_t t2 = (t0 & t1);
    return t2;
}

/* omega_auto_thm_16 [ABO -> BO]: t0 = (a | b); t1 = msb_blend(a, t0, t0); t2 = (t1 - a)  ===  t0 = (a | b); t1 = msb_blend(a, t0, t0); t2 = (a ^ t1) */
static inline uint64_t omega_auto_thm_16(uint64_t a, uint64_t b) {
    uint64_t t0 = (a | b);
    uint64_t t1 = (((int64_t)t0 < 0) ? t0 : a);
    uint64_t t2 = (a ^ t1);
    return t2;
}

/* omega_auto_thm_17 [AO -> BO]: t0 = (a + a); t1 = msb_blend(a, t0, b); t2 = (t1 - a)  ===  t0 = (a ^ b); t1 = msb_blend(b, t0, b); t2 = (b ^ t1) */
static inline uint64_t omega_auto_thm_17(uint64_t a, uint64_t b) {
    uint64_t t0 = (a ^ b);
    uint64_t t1 = (((int64_t)b < 0) ? t0 : b);
    uint64_t t2 = (b ^ t1);
    return t2;
}

#endif /* AXIOM_OMEGA_PROVEN_THEOREMS_H */
