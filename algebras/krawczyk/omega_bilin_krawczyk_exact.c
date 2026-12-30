/* ==========================================================================
 * AXIOM-OMEGA Zero-Float-Trust Exact __int128 Krawczyk Proof Verifier
 * for General 3-Way Bilinear Tensors T_{i,j,k} = sum_r U[r,i] V[r,j] W[r,k]
 * ClearSpring Research Lab (clearspring3)
 *
 * Certifies real bilinear tensor rank bounds (e.g. 14D Exceptional Lie g_2,
 * 16D Sedenions S < 100, 15D sl(4), 8D Octonions) with 100% EXACT 128-bit
 * integer arithmetic and explicit overflow guards — ZERO floating-point trust!
 *
 * Exact Lipschitz bound for F_m(U,V,W) = sum_r U_ri V_rj W_rk - T_ijk on B_inf(x_0, rho):
 *   For fixed m=(i,j,k), each active column perturbs ONE of (U_ri, V_rj, W_rk).
 *   For any h with ||h||_inf <= rho, the row-sum of |J_m(x_0 + h) - J_m(x_0)| is bounded by:
 *     sum_r [ (|V_rj|+|W_rk|)*rho + rho^2  (for U_ri col)
 *           + (|U_ri|+|W_rk|)*rho + rho^2  (for V_rj col)
 *           + (|U_ri|+|V_rj|)*rho + rho^2  (for W_rk col) ]
 *     <= (M1_bilin + 3*R*rho) * rho,
 *   where M1_bilin = max_{i,j,k} sum_{r=0}^{R-1} 2 * (|U_ri| + |V_rj| + |W_rk|)
 *                 <= 2 * (max_i sum_r |U_ri| + max_j sum_r |V_rj| + max_k sum_r |W_rk|)!
 *
 * Compile:
 *   gcc -O3 -march=native -Wall -Wextra -o omega_bilin_krawczyk_exact.exe omega_bilin_krawczyk_exact.c -lm
 * Usage:
 *   omega_bilin_krawczyk_exact.exe <input.bin>
 * ========================================================================== */

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static inline u128 abs128(i128 x) {
    return (x < 0) ? (u128)(-(x + 1)) + 1 : (u128)x;
}

int main(int argc, char **argv) {
#ifdef _WIN32
    SetPriorityClass(GetCurrentProcess(), BELOW_NORMAL_PRIORITY_CLASS);
#endif
    if (argc < 2) { fprintf(stderr, "Usage: %s <input.bin>\n", argv[0]); return 1; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", argv[1]); return 1; }

    int32_t hdr[8]; /* da, db, dc, R, M, SHIFT, SY_BITS, total_nnz */
    if (fread(hdr, sizeof(int32_t), 8, f) != 8) { fclose(f); return 1; }
    int da = hdr[0], db = hdr[1], dc = hdr[2], R = hdr[3], M = hdr[4];
    int SHIFT = hdr[5], SY_BITS = hdr[6], total_nnz = hdr[7];

    int64_t *U_i = (int64_t *)malloc((size_t)R * da * sizeof(int64_t));
    int64_t *V_i = (int64_t *)malloc((size_t)R * db * sizeof(int64_t));
    int64_t *W_i = (int64_t *)malloc((size_t)R * dc * sizeof(int64_t));
    int32_t *T_i = (int32_t *)malloc((size_t)M * sizeof(int32_t));
    int64_t *Y_i = (int64_t *)malloc((size_t)M * M * sizeof(int64_t));
    int32_t *col_off = (int32_t *)malloc((size_t)(M + 1) * sizeof(int32_t));
    int32_t *col_row = (int32_t *)malloc((size_t)total_nnz * sizeof(int32_t));
    i128    *col_val = (i128    *)malloc((size_t)total_nnz * sizeof(i128));

    if (fread(U_i, sizeof(int64_t), (size_t)R * da, f) != (size_t)R * da) return 2;
    if (fread(V_i, sizeof(int64_t), (size_t)R * db, f) != (size_t)R * db) return 2;
    if (fread(W_i, sizeof(int64_t), (size_t)R * dc, f) != (size_t)R * dc) return 2;
    if (fread(T_i, sizeof(int32_t), (size_t)M, f) != (size_t)M) return 2;
    if (fread(Y_i, sizeof(int64_t), (size_t)M * M, f) != (size_t)M * M) return 2;
    if (fread(col_off, sizeof(int32_t), (size_t)(M + 1), f) != (size_t)(M + 1)) return 2;
    if (fread(col_row, sizeof(int32_t), (size_t)total_nnz, f) != (size_t)total_nnz) return 2;
    if (fread(col_val, sizeof(i128), (size_t)total_nnz, f) != (size_t)total_nnz) return 2;
    fclose(f);

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    int overflow = 0;
    const u128 LIM = ((u128)1 << 124);

    /* 1. Exact residual f0_i[m] = 2^{3*SHIFT} * (sum_r U_ri V_rj W_rk - T_ijk) */
    i128 *f0_i = (i128 *)malloc((size_t)M * sizeof(i128));
    u128 max_f0 = 0;
    i128 s3 = (i128)1 << (3 * SHIFT);
    int m = 0;
    for (int i = 0; i < da; ++i) {
        for (int j = 0; j < db; ++j) {
            i128 uv[256];
            for (int r = 0; r < R; ++r) uv[r] = (i128)U_i[r * da + i] * (i128)V_i[r * db + j];
            for (int k = 0; k < dc; ++k) {
                i128 acc = -(i128)T_i[m] * s3;
                for (int r = 0; r < R; ++r) {
                    acc += uv[r] * (i128)W_i[r * dc + k];
                    if (abs128(acc) > LIM) overflow = 1;
                }
                f0_i[m] = acc;
                u128 a = abs128(acc);
                if (a > max_f0) max_f0 = a;
                m++;
            }
        }
    }

    /* 2. Exact alpha = ||Y f0||_inf and ||Y||_inf */
    u128 max_alpha = 0, max_yinf = 0;
    for (int row = 0; row < M; ++row) {
        const int64_t *yr = Y_i + (size_t)row * M;
        i128 acc = 0;
        u128 ysum = 0;
        for (int col = 0; col < M; ++col) {
            int64_t yv = yr[col];
            ysum += (yv < 0) ? (u128)(-yv) : (u128)yv;
            acc += (i128)yv * f0_i[col];
            if (abs128(acc) > LIM) overflow = 1;
        }
        if (abs128(acc) > max_alpha) max_alpha = abs128(acc);
        if (ysum > max_yinf) max_yinf = ysum;
    }

    /* 3. Exact defect = ||I - Y J_act(x_0)||_inf (scaled by 2^{2*SHIFT + SY_BITS}) */
    i128 diag_one = (i128)1 << (2 * SHIFT + SY_BITS);
    u128 *row_def = (u128 *)calloc((size_t)M, sizeof(u128));
    for (int col = 0; col < M; ++col) {
        int s = col_off[col], e = col_off[col + 1];
        for (int row = 0; row < M; ++row) {
            const int64_t *yr = Y_i + (size_t)row * M;
            i128 acc = 0;
            for (int p = s; p < e; ++p) {
                acc += (i128)yr[col_row[p]] * col_val[p];
                if (abs128(acc) > LIM) overflow = 1;
            }
            if (row == col) acc = diag_one - acc;
            row_def[row] += abs128(acc);
        }
    }
    u128 max_defect = 0;
    for (int row = 0; row < M; ++row) if (row_def[row] > max_defect) max_defect = row_def[row];

    /* 4. Exact M1_bilin = 2 * (max_i sum_r |U_ri| + max_j sum_r |V_rj| + max_k sum_r |W_rk|) */
    u128 mu = 0, mv = 0, mw = 0;
    for (int i = 0; i < da; ++i) { u128 s = 0; for (int r = 0; r < R; ++r) { int64_t v = U_i[r*da+i]; s += (v<0)?(u128)(-v):(u128)v; } if (s > mu) mu = s; }
    for (int j = 0; j < db; ++j) { u128 s = 0; for (int r = 0; r < R; ++r) { int64_t v = V_i[r*db+j]; s += (v<0)?(u128)(-v):(u128)v; } if (s > mv) mv = s; }
    for (int k = 0; k < dc; ++k) { u128 s = 0; for (int r = 0; r < R; ++r) { int64_t v = W_i[r*dc+k]; s += (v<0)?(u128)(-v):(u128)v; } if (s > mw) mw = s; }
    u128 m1_num = 2 * (mu + mv + mw);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double el = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    printf("OVERFLOW=%d\n", overflow);
    printf("F0_NUM=%llu_%llu\n",     (unsigned long long)(max_f0 >> 64),     (unsigned long long)max_f0);
    printf("ALPHA_NUM=%llu_%llu\n",  (unsigned long long)(max_alpha >> 64),  (unsigned long long)max_alpha);
    printf("DEFECT_NUM=%llu_%llu\n", (unsigned long long)(max_defect >> 64), (unsigned long long)max_defect);
    printf("YINF_NUM=%llu_%llu\n",   (unsigned long long)(max_yinf >> 64),   (unsigned long long)max_yinf);
    printf("M1_NUM=%llu_%llu\n",     (unsigned long long)(m1_num >> 64),     (unsigned long long)m1_num);
    printf("ELAPSED=%.3f\n", el);

    free(U_i); free(V_i); free(W_i); free(T_i); free(Y_i);
    free(col_off); free(col_row); free(col_val); free(f0_i); free(row_def);
    return overflow ? 3 : 0;
}
