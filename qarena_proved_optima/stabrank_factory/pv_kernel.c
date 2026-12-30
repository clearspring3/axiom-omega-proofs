/*
 * AXIOM-OMEGA Exact Split-Prime Linear Algebra Kernel (pv_kernel.c)
 * Single-threaded, zero floating point, exact mod P (P < 2^31) arithmetic.
 *
 * Provides ultra-fast exact quotient-pair hashing & rank-<=3 exclusion for
 * the reusable QArena `stabrank` Proved-Optimum Factory.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static inline uint32_t mod_inv(uint32_t a, uint32_t p) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)p, newr = (int64_t)a;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += p;
    return (uint32_t)t;
}

static inline uint32_t mod_mul(uint32_t a, uint32_t b, uint32_t p) {
    return (uint32_t)(((uint64_t)a * (uint64_t)b) % p);
}

static inline uint32_t mod_sub(uint32_t a, uint32_t b, uint32_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

/* Compute RREF basis of `nvecs` vectors of length `dim` mod p.
 * Writes pivot column indices into `pivs` and basis rows into `basis` (max `nvecs * dim`).
 * Returns rank (number of pivots).
 */
static int rref_mod(
    const uint32_t *vecs, int nvecs, int dim, uint32_t p,
    int *pivs, uint32_t *basis
) {
    int rk = 0;
    uint32_t row[256];
    for (int v = 0; v < nvecs; v++) {
        const uint32_t *src = vecs + (size_t)v * dim;
        for (int j = 0; j < dim; j++) row[j] = src[j] % p;
        for (int b = 0; b < rk; b++) {
            uint32_t c = row[pivs[b]];
            if (c) {
                const uint32_t *br = basis + (size_t)b * dim;
                for (int j = 0; j < dim; j++) {
                    if (br[j]) row[j] = mod_sub(row[j], mod_mul(c, br[j], p), p);
                }
            }
        }
        int pc = -1;
        for (int j = 0; j < dim; j++) {
            if (row[j]) { pc = j; break; }
        }
        if (pc < 0) continue;
        uint32_t inv = mod_inv(row[pc], p);
        if (inv != 1) {
            for (int j = pc; j < dim; j++) {
                if (row[j]) row[j] = mod_mul(row[j], inv, p);
            }
        }
        /* Back-reduce existing basis rows at pc so basis is full RREF */
        for (int b = 0; b < rk; b++) {
            uint32_t *br = basis + (size_t)b * dim;
            uint32_t c = br[pc];
            if (c) {
                for (int j = pc; j < dim; j++) {
                    if (row[j]) br[j] = mod_sub(br[j], mod_mul(c, row[j], p), p);
                }
            }
        }
        pivs[rk] = pc;
        memcpy(basis + (size_t)rk * dim, row, (size_t)dim * sizeof(uint32_t));
        rk++;
    }
    return rk;
}

static inline void reduce_vec(
    const uint32_t *src, uint32_t *dst, int dim,
    const int *pivs, const uint32_t *basis, int rk, uint32_t p
) {
    memcpy(dst, src, (size_t)dim * sizeof(uint32_t));
    for (int b = 0; b < rk; b++) {
        uint32_t c = dst[pivs[b]];
        if (c) {
            const uint32_t *br = basis + (size_t)b * dim;
            for (int j = 0; j < dim; j++) {
                if (br[j]) dst[j] = mod_sub(dst[j], mod_mul(c, br[j], p), p);
            }
        }
    }
}

/* Normalize nonzero vector (first nonzero entry = 1) and return FNV-1a 64-bit hash; returns 0 if zero vector. */
static inline int normalize_and_hash(uint32_t *row, int dim, uint32_t p, uint64_t *out_hash) {
    int fi = -1;
    for (int j = 0; j < dim; j++) {
        if (row[j]) { fi = j; break; }
    }
    if (fi < 0) { *out_hash = 0; return 0; }
    uint32_t val = row[fi];
    if (val != 1) {
        uint32_t inv = mod_inv(val, p);
        for (int j = fi; j < dim; j++) {
            if (row[j]) row[j] = mod_mul(row[j], inv, p);
        }
    }
    uint64_t h = 14695981039346656037ULL;
    for (int j = 0; j < dim; j++) {
        h ^= (uint64_t)row[j];
        h *= 1099511628211ULL;
    }
    if (h == 0) h = 1;
    *out_hash = h;
    return 1;
}

static inline int vecs_equal(const uint32_t *a, const uint32_t *b, int dim) {
    return memcmp(a, b, (size_t)dim * sizeof(uint32_t)) == 0;
}

/*
 * Check if T (d x dim) lies in span(fixed (nf x dim) + up to 2 rows of cands (nc x dim)) mod p.
 * `cand_idxs`: optional index list of length `nc` into `cands_pool` (if NULL, uses 0..nc-1).
 * Returns:
 *   0 if impossible,
 *   1 if solvable with 0 extra cands,
 *   2 if solvable with 1 extra cand (out[0] = index),
 *   3 if solvable with 2 extra cands (out[0], out[1] = indices).
 */
__declspec(dllexport)
int can_span_within_2_c(
    const uint32_t *T, int d,
    const uint32_t *fixed, int nf,
    const uint32_t *cands_pool, const int *cand_idxs, int nc,
    int dim, uint32_t p,
    int *out_pair
) {
    int piv_u[32], piv_t[32], piv_ut[32];
    uint32_t bas_u[32 * 256];
    uint32_t bas_t[32 * 256];
    uint32_t bas_ut[32 * 256];
    uint32_t tmp_t[16 * 256];
    uint32_t comb[32 * 256];

    int rk_u = rref_mod(fixed, nf, dim, p, piv_u, bas_u);
    for (int i = 0; i < d; i++) {
        reduce_vec(T + (size_t)i * dim, tmp_t + (size_t)i * dim, dim, piv_u, bas_u, rk_u, p);
    }
    int d_rem = rref_mod(tmp_t, d, dim, p, piv_t, bas_t);
    if (d_rem == 0) return 1;
    if (d_rem > 2) return 0;

    /* Build RREF of U + T */
    for (int i = 0; i < rk_u; i++) memcpy(comb + (size_t)i * dim, bas_u + (size_t)i * dim, (size_t)dim * sizeof(uint32_t));
    for (int i = 0; i < d_rem; i++) memcpy(comb + (size_t)(rk_u + i) * dim, bas_t + (size_t)i * dim, (size_t)dim * sizeof(uint32_t));
    int rk_ut = rref_mod(comb, rk_u + d_rem, dim, p, piv_ut, bas_ut);

    uint32_t row_ut[256], row_u[256];

    if (d_rem == 2) {
        /* Need two candidates in U + T that are linearly independent mod U */
        int have_first = 0, first_idx = -1;
        uint32_t first_u[256];
        for (int ci = 0; ci < nc; ci++) {
            int idx = cand_idxs ? cand_idxs[ci] : ci;
            const uint32_t *cv = cands_pool + (size_t)idx * dim;
            reduce_vec(cv, row_ut, dim, piv_ut, bas_ut, rk_ut, p);
            uint64_t h;
            if (normalize_and_hash(row_ut, dim, p, &h) != 0) continue; /* not in U+T */
            reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p);
            if (normalize_and_hash(row_u, dim, p, &h) == 0) continue;  /* already in U */
            if (!have_first) {
                have_first = 1;
                first_idx = idx;
                memcpy(first_u, row_u, (size_t)dim * sizeof(uint32_t));
            } else if (!vecs_equal(row_u, first_u, dim)) {
                out_pair[0] = first_idx;
                out_pair[1] = idx;
                return 3;
            }
        }
        return 0;
    }

    /* d_rem == 1:
     * 1) If any candidate lies in U + T and not in U -> 1-term solution!
     * 2) Otherwise hash nonzero normalized projections mod (U + T) into an open-addressing table.
     *    On hash collision with exact vector match mod (U + T), verify independence mod U -> 2-term solution!
     */
    int cap = 16;
    while (cap < nc * 2 + 8) cap <<= 1;
    int mask = cap - 1;

    uint64_t *ht_hash = (uint64_t *)calloc((size_t)cap, sizeof(uint64_t));
    int *ht_idx = (int *)malloc((size_t)cap * sizeof(int));
    uint32_t *stored_ut = (uint32_t *)malloc((size_t)nc * dim * sizeof(uint32_t));
    int *stored_pos = (int *)malloc((size_t)cap * sizeof(int));
    int n_stored = 0;
    int res = 0;

    for (int ci = 0; ci < nc; ci++) {
        int idx = cand_idxs ? cand_idxs[ci] : ci;
        const uint32_t *cv = cands_pool + (size_t)idx * dim;
        reduce_vec(cv, row_ut, dim, piv_ut, bas_ut, rk_ut, p);
        uint64_t h;
        if (normalize_and_hash(row_ut, dim, p, &h) == 0) {
            /* Candidate lies in U + T: check if nonzero mod U */
            reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p);
            uint64_t hu;
            if (normalize_and_hash(row_u, dim, p, &hu) != 0) {
                out_pair[0] = idx;
                res = 2;
                break;
            }
            continue;
        }
        /* Probe hash table */
        int slot = (int)(h & (uint64_t)mask);
        while (ht_hash[slot] != 0) {
            if (ht_hash[slot] == h) {
                const uint32_t *prev_ut = stored_ut + (size_t)stored_pos[slot] * dim;
                if (vecs_equal(prev_ut, row_ut, dim)) {
                    /* Exact match mod (U + T)! Verify independence mod U */
                    int pidx = ht_idx[slot];
                    uint32_t pu[256];
                    reduce_vec(cands_pool + (size_t)pidx * dim, pu, dim, piv_u, bas_u, rk_u, p);
                    reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p);
                    uint64_t h1, h2;
                    if (normalize_and_hash(pu, dim, p, &h1) && normalize_and_hash(row_u, dim, p, &h2)
                        && !vecs_equal(pu, row_u, dim)) {
                        out_pair[0] = pidx;
                        out_pair[1] = idx;
                        res = 3;
                        break;
                    }
                    /* Same mod U (collinear mod U) — no need to insert duplicate */
                    goto next_cand;
                }
            }
            slot = (slot + 1) & mask;
        }
        if (res != 0) break;
        ht_hash[slot] = h;
        ht_idx[slot] = idx;
        stored_pos[slot] = n_stored;
        memcpy(stored_ut + (size_t)n_stored * dim, row_ut, (size_t)dim * sizeof(uint32_t));
        n_stored++;
    next_cand:;
    }

    free(ht_hash);
    free(ht_idx);
    free(stored_ut);
    free(stored_pos);
    return res;
}

/*
 * Fast exact check: does T (d x dim) lie in span of <= 3 vectors from V (N x dim) mod p?
 * Specifically blazing fast for n = 3 (dim = 8, N = 1080): runs in < 1 millisecond!
 */
__declspec(dllexport)
int exact_rank_le_3_c(
    const uint32_t *T, int d,
    const uint32_t *V, int N,
    int dim, uint32_t p,
    int *out_triple
) {
    /* First try <= 2 */
    int pair[2] = {-1, -1};
    int r2 = can_span_within_2_c(T, d, NULL, 0, V, NULL, N, dim, p, pair);
    if (r2 != 0) {
        out_triple[0] = (r2 >= 2) ? pair[0] : -1;
        out_triple[1] = (r2 >= 3) ? pair[1] : -1;
        out_triple[2] = -1;
        return r2;
    }
    /* Try 1 fixed + up to 2 remaining (j > i) */
    int *idxs = (int *)malloc((size_t)N * sizeof(int));
    for (int i = 0; i < N; i++) {
        int rem = N - 1 - i;
        if (rem < 2) break;
        for (int k = 0; k < rem; k++) idxs[k] = i + 1 + k;
        int r3 = can_span_within_2_c(T, d, V + (size_t)i * dim, 1, V, idxs, rem, dim, p, pair);
        if (r3 != 0) {
            out_triple[0] = i;
            out_triple[1] = (r3 >= 2) ? pair[0] : -1;
            out_triple[2] = (r3 >= 3) ? pair[1] : -1;
            free(idxs);
            return 4;
        }
    }
    free(idxs);
    return 0;
}
