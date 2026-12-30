/*
 * AXIOM-OMEGA Ultra-Fast Exact Split-Prime Stabilizer-Rank Kernel (pv_kernel.c v2)
 * Single-threaded, zero floating point, exact mod P (P < 2^31) arithmetic.
 *
 * Key low-level optimizations:
 * 1. Barrett modular multiplication (__uint128_t): zero 64-bit hardware divisions in inner loops.
 * 2. Static reusable epoch-stamped hash workspace: O(1) table reset, zero malloc/free in hot loops.
 * 3. Incremental RREF basis maintenance during recursive clique search (`search_k_c`).
 * 4. L1-cache bitset canonical RREF vocabulary enumerator (`enumerate_vocab_c`) using popcnt.
 * 5. Exact 2-way & 3-way Pauli sharing bitset pruning in C99 (`search_k_c`).
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define PV_EXPORT __declspec(dllexport)
#else
#define PV_EXPORT __attribute__((visibility("default")))
#endif

#define MAX_DIM 512
#define MAX_RK  32
#define MAX_C2  16384

static inline uint64_t barrett_mu(uint32_t p) {
    return ((0ULL - (uint64_t)p) / (uint64_t)p) + 1ULL;
}

static inline uint32_t barrett_mul(uint32_t a, uint32_t b, uint32_t p, uint64_t mu) {
    uint64_t prod = (uint64_t)a * (uint64_t)b;
    uint64_t q = (uint64_t)(((__uint128_t)prod * mu) >> 64);
    uint32_t r = (uint32_t)(prod - q * (uint64_t)p);
    if (r >= p) r -= p;
    return r;
}

static inline uint32_t mod_sub(uint32_t a, uint32_t b, uint32_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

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

/* Reusable epoch-stamped open-addressing hash pool (zero malloc/free in hot loops) */
typedef struct {
    int cap;
    int max_nc;
    int max_dim;
    uint32_t epoch;
    uint32_t *ht_epoch;
    uint64_t *ht_hash;
    int *ht_idx;
    int *ht_pos;
    uint32_t *stored_ut;
} HashPool;

static HashPool g_pool = {0, 0, 0, 0, NULL, NULL, NULL, NULL, NULL};

static int ensure_pool(int nc, int dim) {
    int need_cap = 16;
    while (need_cap < nc * 2 + 8) need_cap <<= 1;
    if (need_cap > g_pool.cap) {
        free(g_pool.ht_epoch);
        free(g_pool.ht_hash);
        free(g_pool.ht_idx);
        free(g_pool.ht_pos);
        g_pool.ht_epoch = (uint32_t *)calloc((size_t)need_cap, sizeof(uint32_t));
        g_pool.ht_hash  = (uint64_t *)malloc((size_t)need_cap * sizeof(uint64_t));
        g_pool.ht_idx   = (int *)malloc((size_t)need_cap * sizeof(int));
        g_pool.ht_pos   = (int *)malloc((size_t)need_cap * sizeof(int));
        g_pool.cap = need_cap;
        g_pool.epoch = 1;
    }
    if (nc > g_pool.max_nc || dim > g_pool.max_dim) {
        int new_nc = (nc > g_pool.max_nc) ? nc : g_pool.max_nc;
        int new_dim = (dim > g_pool.max_dim) ? dim : g_pool.max_dim;
        free(g_pool.stored_ut);
        g_pool.stored_ut = (uint32_t *)malloc((size_t)new_nc * (size_t)new_dim * sizeof(uint32_t));
        g_pool.max_nc = new_nc;
        g_pool.max_dim = new_dim;
    }
    g_pool.epoch++;
    if (g_pool.epoch == 0) {
        memset(g_pool.ht_epoch, 0, (size_t)g_pool.cap * sizeof(uint32_t));
        g_pool.epoch = 1;
    }
    return need_cap;
}

/* Append 1 vector `src` to an existing RREF basis `(pivs, basis, *rk)` mod p.
 * Returns 1 if rank increased, 0 if dependent.
 */
static inline int rref_append_vec(
    const uint32_t *src, int dim, uint32_t p, uint64_t mu,
    int *pivs, uint32_t *basis, int *rk_ptr
) {
    int rk = *rk_ptr;
    uint32_t row[MAX_DIM];
    for (int j = 0; j < dim; j++) {
        uint32_t v = src[j];
        row[j] = (v >= p) ? (v % p) : v;
    }
    for (int b = 0; b < rk; b++) {
        int pb = pivs[b];
        if (pb >= dim) continue;
        uint32_t c = row[pb];
        if (c) {
            const uint32_t *br = basis + (size_t)b * dim;
            row[pb] = 0;
            for (int j = pb + 1; j < dim; j++) {
                uint32_t bj = br[j];
                if (bj) row[j] = mod_sub(row[j], barrett_mul(c, bj, p, mu), p);
            }
        }
    }
    int pc = -1;
    for (int j = 0; j < dim; j++) {
        if (row[j]) { pc = j; break; }
    }
    if (pc < 0) return 0;
    uint32_t val = row[pc];
    if (val != 1) {
        uint32_t inv = mod_inv(val, p);
        row[pc] = 1;
        for (int j = pc + 1; j < dim; j++) {
            uint32_t rj = row[j];
            if (rj) row[j] = barrett_mul(rj, inv, p, mu);
        }
    }
    /* Back-reduce existing basis rows at pc so basis stays full RREF */
    for (int b = 0; b < rk; b++) {
        uint32_t *br = basis + (size_t)b * dim;
        uint32_t c = br[pc];
        if (c) {
            br[pc] = 0;
            for (int j = pc + 1; j < dim; j++) {
                uint32_t rj = row[j];
                if (rj) br[j] = mod_sub(br[j], barrett_mul(c, rj, p, mu), p);
            }
        }
    }
    pivs[rk] = pc;
    memcpy(basis + (size_t)rk * dim, row, (size_t)dim * sizeof(uint32_t));
    *rk_ptr = rk + 1;
    return 1;
}

static int rref_mod(
    const uint32_t *vecs, int nvecs, int dim, uint32_t p, uint64_t mu,
    int *pivs, uint32_t *basis
) {
    int rk = 0;
    for (int v = 0; v < nvecs; v++) {
        rref_append_vec(vecs + (size_t)v * dim, dim, p, mu, pivs, basis, &rk);
    }
    return rk;
}

static inline void reduce_vec(
    const uint32_t *src, uint32_t *dst, int dim,
    const int *pivs, const uint32_t *basis, int rk, uint32_t p, uint64_t mu
) {
    memcpy(dst, src, (size_t)dim * sizeof(uint32_t));
    for (int b = 0; b < rk; b++) {
        int pb = pivs[b];
        uint32_t c = dst[pb];
        if (c) {
            const uint32_t *br = basis + (size_t)b * dim;
            dst[pb] = 0;
            for (int j = pb + 1; j < dim; j++) {
                uint32_t bj = br[j];
                if (bj) dst[j] = mod_sub(dst[j], barrett_mul(c, bj, p, mu), p);
            }
        }
    }
}

/* Normalize nonzero vector (first nonzero entry = 1) and return FNV-1a 64-bit hash; returns 0 if zero vector. */
static inline int normalize_and_hash(uint32_t *row, int dim, uint32_t p, uint64_t mu, uint64_t *out_hash) {
    int fi = -1;
    for (int j = 0; j < dim; j++) {
        if (row[j]) { fi = j; break; }
    }
    if (fi < 0) { *out_hash = 0; return 0; }
    uint32_t val = row[fi];
    if (val != 1) {
        uint32_t inv = mod_inv(val, p);
        row[fi] = 1;
        for (int j = fi + 1; j < dim; j++) {
            uint32_t rj = row[j];
            if (rj) row[j] = barrett_mul(rj, inv, p, mu);
        }
    }
    uint64_t h = 14695981039346656037ULL ^ (uint64_t)fi;
    h *= 1099511628211ULL;
    for (int j = fi + 1; j < dim; j++) {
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

/* Fast internal quotient-pair check using precomputed RREF basis `(piv_u, bas_u, rk_u)` of U! */
static int can_span_within_2_pre(
    const uint32_t *T, int d,
    const int *piv_u, const uint32_t *bas_u, int rk_u,
    const uint32_t *cands_pool, const int *cand_idxs, int nc,
    int dim, uint32_t p, uint64_t mu,
    int *out_pair
) {
    int piv_ut[MAX_RK];
    uint32_t bas_ut[MAX_RK * MAX_DIM];
    int rk_ut = rk_u;
    if (rk_u > 0) {
        memcpy(piv_ut, piv_u, (size_t)rk_u * sizeof(int));
        memcpy(bas_ut, bas_u, (size_t)rk_u * (size_t)dim * sizeof(uint32_t));
    }
    /* Append T rows directly into bas_ut to get d_rem = rk_ut - rk_u! */
    for (int i = 0; i < d; i++) {
        rref_append_vec(T + (size_t)i * dim, dim, p, mu, piv_ut, bas_ut, &rk_ut);
    }
    int d_rem = rk_ut - rk_u;
    if (d_rem == 0) return 1;
    if (d_rem > 2) return 0;

    uint32_t row_ut[MAX_DIM], row_u[MAX_DIM];

    if (d_rem == 2) {
        int have_first = 0, first_idx = -1;
        uint32_t first_u[MAX_DIM];
        for (int ci = 0; ci < nc; ci++) {
            int idx = cand_idxs ? cand_idxs[ci] : ci;
            const uint32_t *cv = cands_pool + (size_t)idx * dim;
            reduce_vec(cv, row_ut, dim, piv_ut, bas_ut, rk_ut, p, mu);
            uint64_t h;
            if (normalize_and_hash(row_ut, dim, p, mu, &h) != 0) continue;
            reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p, mu);
            if (normalize_and_hash(row_u, dim, p, mu, &h) == 0) continue;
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

    /* d_rem == 1: O(1) epoch-reset open-addressing hash table */
    int cap = ensure_pool(nc, dim);
    int mask = cap - 1;
    uint32_t ep = g_pool.epoch;
    uint32_t *ht_epoch = g_pool.ht_epoch;
    uint64_t *ht_hash  = g_pool.ht_hash;
    int *ht_idx        = g_pool.ht_idx;
    int *ht_pos        = g_pool.ht_pos;
    uint32_t *stored   = g_pool.stored_ut;
    int n_stored = 0;

    for (int ci = 0; ci < nc; ci++) {
        int idx = cand_idxs ? cand_idxs[ci] : ci;
        const uint32_t *cv = cands_pool + (size_t)idx * dim;
        reduce_vec(cv, row_ut, dim, piv_ut, bas_ut, rk_ut, p, mu);
        uint64_t h;
        if (normalize_and_hash(row_ut, dim, p, mu, &h) == 0) {
            reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p, mu);
            uint64_t hu;
            if (normalize_and_hash(row_u, dim, p, mu, &hu) != 0) {
                out_pair[0] = idx;
                return 2;
            }
            continue;
        }
        int slot = (int)(h & (uint64_t)mask);
        while (ht_epoch[slot] == ep) {
            if (ht_hash[slot] == h) {
                const uint32_t *prev_ut = stored + (size_t)ht_pos[slot] * dim;
                if (vecs_equal(prev_ut, row_ut, dim)) {
                    int pidx = ht_idx[slot];
                    uint32_t pu[MAX_DIM];
                    reduce_vec(cands_pool + (size_t)pidx * dim, pu, dim, piv_u, bas_u, rk_u, p, mu);
                    reduce_vec(cv, row_u, dim, piv_u, bas_u, rk_u, p, mu);
                    uint64_t h1, h2;
                    if (normalize_and_hash(pu, dim, p, mu, &h1) && normalize_and_hash(row_u, dim, p, mu, &h2)
                        && !vecs_equal(pu, row_u, dim)) {
                        out_pair[0] = pidx;
                        out_pair[1] = idx;
                        return 3;
                    }
                    goto next_cand;
                }
            }
            slot = (slot + 1) & mask;
        }
        ht_epoch[slot] = ep;
        ht_hash[slot]  = h;
        ht_idx[slot]   = idx;
        ht_pos[slot]   = n_stored;
        memcpy(stored + (size_t)n_stored * dim, row_ut, (size_t)dim * sizeof(uint32_t));
        n_stored++;
    next_cand:;
    }
    return 0;
}

PV_EXPORT
int can_span_within_2_c(
    const uint32_t *T, int d,
    const uint32_t *fixed, int nf,
    const uint32_t *cands_pool, const int *cand_idxs, int nc,
    int dim, uint32_t p,
    int *out_pair
) {
    uint64_t mu = barrett_mu(p);
    int piv_u[MAX_RK];
    uint32_t bas_u[MAX_RK * MAX_DIM];
    int rk_u = rref_mod(fixed, nf, dim, p, mu, piv_u, bas_u);
    return can_span_within_2_pre(T, d, piv_u, bas_u, rk_u, cands_pool, cand_idxs, nc, dim, p, mu, out_pair);
}

PV_EXPORT
int exact_rank_le_3_c(
    const uint32_t *T, int d,
    const uint32_t *V, int N,
    int dim, uint32_t p,
    int *out_triple
) {
    uint64_t mu = barrett_mu(p);
    int pair[2] = {-1, -1};
    int piv_u[MAX_RK];
    uint32_t bas_u[MAX_RK * MAX_DIM];
    int r2 = can_span_within_2_pre(T, d, piv_u, bas_u, 0, V, NULL, N, dim, p, mu, pair);
    if (r2 != 0) {
        out_triple[0] = (r2 >= 2) ? pair[0] : -1;
        out_triple[1] = (r2 >= 3) ? pair[1] : -1;
        out_triple[2] = -1;
        return r2;
    }
    for (int i = 0; i < N - 2; i++) {
        int rk_u = 0;
        rref_append_vec(V + (size_t)i * dim, dim, p, mu, piv_u, bas_u, &rk_u);
        int rem = N - 1 - i;
        int r3 = can_span_within_2_pre(T, d, piv_u, bas_u, rk_u, V + (size_t)(i + 1) * dim, NULL, rem, dim, p, mu, pair);
        if (r3 != 0) {
            out_triple[0] = i;
            out_triple[1] = (r3 >= 2) ? (i + 1 + pair[0]) : -1;
            out_triple[2] = (r3 >= 3) ? (i + 1 + pair[1]) : -1;
            return 4;
        }
    }
    return 0;
}

/* ============================================================================
 * L1-Cache Bitset Canonical RREF Stabilizer Vocabulary Enumerator
 * ============================================================================ */

typedef struct {
    int x;
    int z;
    int s;
    int u;
} PauliElem;

typedef struct {
    int n;
    int n_mask;
    uint64_t *cheap_bits;
    PauliElem *by_piv[16];
    int by_piv_cnt[16];
    int *out_gens;
    int max_groups;
    int found;
    int overflow;
    PauliElem gens[8];
    PauliElem grp[256]; /* up to 2^8 = 256 elements in current abelian subgroup */
} VocabEnumCtx;

static inline int pauli_code_c(int x, int z, int s, int n) {
    return (((x << n) | z) << 1) | (s & 1);
}

static inline int test_cheap(const uint64_t *bits, int code) {
    return (int)((bits[code >> 6] >> (code & 63)) & 1ULL);
}

static inline int pauli_commute_c(int x1, int z1, int x2, int z2) {
    return ((__builtin_popcount((unsigned)(x1 & z2)) ^ __builtin_popcount((unsigned)(z1 & x2))) & 1) == 0;
}

static inline void pauli_mul_comm_c(int x1, int z1, int s1, int x2, int z2, int s2, int *ox, int *oz, int *os) {
    int x3 = x1 ^ x2;
    int z3 = z1 ^ z2;
    int y1 = __builtin_popcount((unsigned)(x1 & z1));
    int y2 = __builtin_popcount((unsigned)(x2 & z2));
    int y3 = __builtin_popcount((unsigned)(x3 & z3));
    int cross = __builtin_popcount((unsigned)(z1 & x2));
    *ox = x3;
    *oz = z3;
    *os = (s1 ^ s2 ^ cross ^ ((y1 + y2 - y3) >> 1)) & 1;
}

static void vocab_rec(VocabEnumCtx *ctx, int depth, int min_piv, int piv_mask, int grp_sz) {
    if (ctx->overflow) return;
    int n = ctx->n;
    int rem = n - depth;
    if (rem == 0) {
        if (ctx->found >= ctx->max_groups) {
            ctx->overflow = 1;
            return;
        }
        int *dst = ctx->out_gens + (size_t)ctx->found * (size_t)(3 * n);
        for (int i = 0; i < n; i++) {
            dst[3 * i]     = ctx->gens[i].x;
            dst[3 * i + 1] = ctx->gens[i].z;
            dst[3 * i + 2] = ctx->gens[i].s;
        }
        ctx->found++;
        return;
    }
    int max_piv = 2 * n - rem;
    const uint64_t *cbits = ctx->cheap_bits;
    for (int pbit = min_piv; pbit <= max_piv; pbit++) {
        int cnt = ctx->by_piv_cnt[pbit];
        const PauliElem *cands = ctx->by_piv[pbit];
        for (int ci = 0; ci < cnt; ci++) {
            int u = cands[ci].u;
            if (u & piv_mask) continue;
            int x = cands[ci].x, z = cands[ci].z, s = cands[ci].s;
            int ok = 1;
            for (int g = 0; g < depth; g++) {
                if (!pauli_commute_c(x, z, ctx->gens[g].x, ctx->gens[g].z)) {
                    ok = 0;
                    break;
                }
            }
            if (!ok) continue;
            /* Check all new coset elements g * h lie in cheap_bits */
            for (int h = 0; h < grp_sz; h++) {
                int nx, nz, ns;
                pauli_mul_comm_c(x, z, s, ctx->grp[h].x, ctx->grp[h].z, ctx->grp[h].s, &nx, &nz, &ns);
                int code = pauli_code_c(nx, nz, ns, n);
                if (!test_cheap(cbits, code)) {
                    ok = 0;
                    break;
                }
                ctx->grp[grp_sz + h].x = nx;
                ctx->grp[grp_sz + h].z = nz;
                ctx->grp[grp_sz + h].s = ns;
            }
            if (!ok) continue;
            ctx->gens[depth].x = x;
            ctx->gens[depth].z = z;
            ctx->gens[depth].s = s;
            vocab_rec(ctx, depth + 1, pbit + 1, piv_mask | (1 << pbit), grp_sz << 1);
            if (ctx->overflow) return;
        }
    }
}

PV_EXPORT
int enumerate_vocab_c(
    int n,
    const int *cheap_codes, int n_cheap,
    int *out_gens, int max_groups
) {
    if (n < 1 || n > 8) return -2;
    int total_codes = 2 * (1 << (2 * n));
    int n_words = (total_codes + 63) >> 6;
    uint64_t *cbits = (uint64_t *)calloc((size_t)n_words, sizeof(uint64_t));
    VocabEnumCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n = n;
    ctx.n_mask = (1 << n) - 1;
    ctx.cheap_bits = cbits;
    ctx.out_gens = out_gens;
    ctx.max_groups = max_groups;

    int piv_cnts[16] = {0};
    for (int i = 0; i < n_cheap; i++) {
        int c = cheap_codes[i];
        if (c < 0 || c >= total_codes) continue;
        cbits[c >> 6] |= (1ULL << (c & 63));
        int u = c >> 1;
        if (u == 0) continue;
        int pbit = 31 - __builtin_clz((unsigned)u);
        piv_cnts[pbit]++;
    }
    for (int p = 0; p < 2 * n; p++) {
        if (piv_cnts[p] > 0) {
            ctx.by_piv[p] = (PauliElem *)malloc((size_t)piv_cnts[p] * sizeof(PauliElem));
        }
    }
    for (int i = 0; i < n_cheap; i++) {
        int c = cheap_codes[i];
        if (c < 0 || c >= total_codes) continue;
        int s = c & 1;
        int u = c >> 1;
        if (u == 0) continue;
        int x = (u >> n) & ctx.n_mask;
        int z = u & ctx.n_mask;
        int pbit = 31 - __builtin_clz((unsigned)u);
        int idx = ctx.by_piv_cnt[pbit]++;
        ctx.by_piv[pbit][idx].x = x;
        ctx.by_piv[pbit][idx].z = z;
        ctx.by_piv[pbit][idx].s = s;
        ctx.by_piv[pbit][idx].u = u;
    }

    ctx.grp[0].x = 0; ctx.grp[0].z = 0; ctx.grp[0].s = 0;
    vocab_rec(&ctx, 0, 0, 0, 1);

    for (int p = 0; p < 2 * n; p++) free(ctx.by_piv[p]);
    free(cbits);
    return ctx.overflow ? -1 : ctx.found;
}

/* ============================================================================
 * Ultra-Fast Recursive Clique + Incremental-RREF + Quotient-Pair Search (search_k_c)
 * ============================================================================ */

typedef struct {
    const uint32_t *T;
    int d;
    const uint32_t *V;
    int nv;
    int dim;
    uint32_t p;
    uint64_t mu;
    int r;
    const uint64_t *compat_bits;
    int words;
    /* Optional 3-way Pauli sharing pruning (C_{r-2} \ C_{r-3}) */
    const uint64_t *c2_masks;
    int n_c2;
    const int *state_c2_off;
    const int *state_c2_list;
    uint8_t *c2_cnt;
    /* Working buffers */
    int *cand_idxs;
    int chosen[16];
    int *out_sol;
    uint64_t leaves;
    int found;
} SearchCtx;

static void search_rec(
    SearchCtx *ctx,
    int depth,
    const uint64_t *avail,
    const int *piv_u, const uint32_t *bas_u, int rk_u
) {
    if (ctx->found) return;
    int words = ctx->words;
    int need = ctx->r - depth;

    if (need == 2) {
        int nc = 0;
        for (int w = 0; w < words; w++) {
            uint64_t bits = avail[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                ctx->cand_idxs[nc++] = (w << 6) + b;
                bits &= bits - 1;
            }
        }
        if (nc == 0) return;
        ctx->leaves++;
        int pair[2] = {-1, -1};
        int rc = can_span_within_2_pre(
            ctx->T, ctx->d,
            piv_u, bas_u, rk_u,
            ctx->V, ctx->cand_idxs, nc,
            ctx->dim, ctx->p, ctx->mu, pair
        );
        if (rc != 0) {
            ctx->found = 1;
            for (int k = 0; k < depth; k++) ctx->out_sol[k] = ctx->chosen[k];
            for (int k = depth; k < ctx->r; k++) ctx->out_sol[k] = -1;
            if (rc >= 2) ctx->out_sol[depth] = pair[0];
            if (rc >= 3) ctx->out_sol[depth + 1] = pair[1];
        }
        return;
    }

    uint64_t *cur = (uint64_t *)malloc((size_t)words * sizeof(uint64_t));
    uint64_t *nxt = (uint64_t *)malloc((size_t)words * sizeof(uint64_t));
    memcpy(cur, avail, (size_t)words * sizeof(uint64_t));

    int next_piv[MAX_RK];
    uint32_t next_bas[MAX_RK * MAX_DIM];

    for (int w = 0; w < words && !ctx->found; w++) {
        while (cur[w] && !ctx->found) {
            int b = __builtin_ctzll(cur[w]);
            int i = (w << 6) + b;
            /* Clear bit i in cur so remaining bits in cur are strictly > i! */
            cur[w] &= cur[w] - 1;

            /* Build nxt = cur & compat_bits[i] (only indices > i compatible with i) */
            const uint64_t *ci_bits = ctx->compat_bits + (size_t)i * words;
            int pop_cnt = 0;
            for (int ww = 0; ww < w; ww++) nxt[ww] = 0;
            for (int ww = w; ww < words; ww++) {
                uint64_t v = cur[ww] & ci_bits[ww];
                nxt[ww] = v;
                pop_cnt += __builtin_popcountll(v);
            }
            if (pop_cnt < need - 1) continue;

            /* Optional exact 3-way Pauli sharing pruning */
            if (ctx->n_c2 > 0) {
                int s0 = ctx->state_c2_off[i], s1 = ctx->state_c2_off[i + 1];
                for (int p_idx = s0; p_idx < s1; p_idx++) {
                    int ci = ctx->state_c2_list[p_idx];
                    uint8_t cnew = ++ctx->c2_cnt[ci];
                    if (cnew == 2) {
                        const uint64_t *cm = ctx->c2_masks + (size_t)ci * words;
                        for (int ww = w; ww < words; ww++) nxt[ww] &= ~cm[ww];
                    }
                }
            }

            /* Incremental RREF update on stack */
            int next_rk = rk_u;
            if (rk_u > 0) {
                memcpy(next_piv, piv_u, (size_t)rk_u * sizeof(int));
                memcpy(next_bas, bas_u, (size_t)rk_u * (size_t)ctx->dim * sizeof(uint32_t));
            }
            rref_append_vec(ctx->V + (size_t)i * ctx->dim, ctx->dim, ctx->p, ctx->mu, next_piv, next_bas, &next_rk);

            ctx->chosen[depth] = i;
            search_rec(ctx, depth + 1, nxt, next_piv, next_bas, next_rk);

            /* Undo c2 counts */
            if (ctx->n_c2 > 0) {
                int s0 = ctx->state_c2_off[i], s1 = ctx->state_c2_off[i + 1];
                for (int p_idx = s0; p_idx < s1; p_idx++) {
                    ctx->c2_cnt[ctx->state_c2_list[p_idx]]--;
                }
            }
        }
    }

    free(cur);
    free(nxt);
}

PV_EXPORT
int search_k_c(
    const uint32_t *T, int d,
    const uint32_t *V, int nv, int dim,
    uint32_t p, int r,
    const uint64_t *compat_bits, int words,
    const int *seed_tuples, int n_seeds, int seed_len,
    const uint64_t *c2_masks, int n_c2,
    const int *state_c2_off, const int *state_c2_list,
    int *out_sol, uint64_t *out_leaves
) {
    if (nv <= 0 || words <= 0 || dim <= 0 || dim > MAX_DIM || r < 2 || r > 16) return 0;
    SearchCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.T = T; ctx.d = d;
    ctx.V = V; ctx.nv = nv; ctx.dim = dim;
    ctx.p = p; ctx.mu = barrett_mu(p);
    ctx.r = r;
    ctx.compat_bits = compat_bits;
    ctx.words = words;
    ctx.c2_masks = c2_masks;
    ctx.n_c2 = n_c2;
    ctx.state_c2_off = state_c2_off;
    ctx.state_c2_list = state_c2_list;
    ctx.out_sol = out_sol;
    ctx.cand_idxs = (int *)malloc((size_t)nv * sizeof(int));
    if (n_c2 > 0) ctx.c2_cnt = (uint8_t *)calloc((size_t)n_c2, sizeof(uint8_t));

    uint64_t *init_avail = (uint64_t *)malloc((size_t)words * sizeof(uint64_t));
    int piv_u[MAX_RK];
    uint32_t bas_u[MAX_RK * MAX_DIM];

    if (seed_len == 0) {
        for (int w = 0; w < words; w++) init_avail[w] = ~0ULL;
        int extra = (words << 6) - nv;
        if (extra > 0) init_avail[words - 1] >>= extra;
        search_rec(&ctx, 0, init_avail, piv_u, bas_u, 0);
    } else {
        for (int si = 0; si < n_seeds && !ctx.found; si++) {
            const int *st = seed_tuples + (size_t)si * seed_len;
            for (int w = 0; w < words; w++) init_avail[w] = ~0ULL;
            int extra = (words << 6) - nv;
            if (extra > 0) init_avail[words - 1] >>= extra;

            int rk_u = 0;
            for (int t = 0; t < seed_len; t++) {
                int v = st[t];
                ctx.chosen[t] = v;
                const uint64_t *cv = compat_bits + (size_t)v * words;
                for (int w = 0; w < words; w++) init_avail[w] &= cv[w];
                rref_append_vec(V + (size_t)v * dim, dim, p, ctx.mu, piv_u, bas_u, &rk_u);
                if (n_c2 > 0) {
                    int s0 = state_c2_off[v], s1 = state_c2_off[v + 1];
                    for (int p_idx = s0; p_idx < s1; p_idx++) {
                        int ci = state_c2_list[p_idx];
                        uint8_t cnew = ++ctx.c2_cnt[ci];
                        if (cnew == 2) {
                            const uint64_t *cm = c2_masks + (size_t)ci * words;
                            for (int w = 0; w < words; w++) init_avail[w] &= ~cm[w];
                        }
                    }
                }
            }
            search_rec(&ctx, seed_len, init_avail, piv_u, bas_u, rk_u);
            if (n_c2 > 0) {
                for (int t = 0; t < seed_len; t++) {
                    int v = st[t];
                    int s0 = state_c2_off[v], s1 = state_c2_off[v + 1];
                    for (int p_idx = s0; p_idx < s1; p_idx++) {
                        ctx.c2_cnt[state_c2_list[p_idx]]--;
                    }
                }
            }
        }
    }

    if (out_leaves) *out_leaves = ctx.leaves;
    free(init_avail);
    free(ctx.cand_idxs);
    free(ctx.c2_cnt);
    return ctx.found;
}

/* ============================================================================
 * Native C99 n=4 Batch Pauli-Projection + Exact n=3 Rank Classifier
 * Eliminates Python/NumPy overhead on the hottest recursive layer (n=4 -> n=3).
 * ============================================================================ */

static inline uint32_t mul_ipow(uint32_t v, int e, uint32_t p, uint32_t im_u, uint64_t mu) {
    if (v == 0) return 0;
    switch (e & 3) {
        case 0: return v;
        case 1: return barrett_mul(v, im_u, p, mu);
        case 2: return p - v;
        default: {
            uint32_t r = barrett_mul(v, im_u, p, mu);
            return r ? (p - r) : 0;
        }
    }
}

/* Project a 4-qubit target T_fp (d x 16) by signed Pauli (x, z, s) to 3 qubits (d x 8) mod p. */
static inline void project_n4_to_n3(
    const uint32_t *T, int d, int x, int z, int s,
    uint32_t p, uint32_t im_u, uint64_t mu,
    uint32_t *out
) {
    if (x == 0) {
        int q = __builtin_ctz((unsigned)z);
        int low = (1 << q) - 1;
        int want = 1 - (s & 1);
        int xs[8];
        for (int y = 0; y < 8; y++) {
            int base = (y & low) | ((y & ~low) << 1);
            int par = __builtin_popcount((unsigned)(base & z)) & 1;
            xs[y] = base | ((par ^ want) << q);
        }
        for (int c = 0; c < d; c++) {
            const uint32_t *tc = T + (size_t)c * 16;
            uint32_t *oc = out + (size_t)c * 8;
            for (int y = 0; y < 8; y++) oc[y] = tc[xs[y]];
        }
    } else {
        int q = __builtin_ctz((unsigned)x);
        int low = (1 << q) - 1;
        int yc = __builtin_popcount((unsigned)(x & z));
        int xs[8], srcs[8], es[8];
        for (int y = 0; y < 8; y++) {
            int xv = (y & low) | ((y & ~low) << 1);
            int sv = xv ^ x;
            xs[y] = xv;
            srcs[y] = sv;
            es[y] = (yc + 2 * ((s & 1) + (__builtin_popcount((unsigned)(sv & z)) & 1))) & 3;
        }
        for (int c = 0; c < d; c++) {
            const uint32_t *tc = T + (size_t)c * 16;
            uint32_t *oc = out + (size_t)c * 8;
            for (int y = 0; y < 8; y++) {
                uint32_t gv = mul_ipow(tc[srcs[y]], es[y], p, im_u, mu);
                oc[y] = mod_sub(tc[xs[y]], gv, p);
            }
        }
    }
}

/* Exact check: does P_bas (d_sub x 8) have stabilizer rank <= r_sub (r_sub in {0,1,2,3}) over V3 (1080 x 8)? */
static int exact_n3_le_r(
    const uint32_t *P_bas, int d_sub, int r_sub,
    const uint32_t *V3, int N3,
    uint32_t p, uint64_t mu
) {
    if (d_sub == 0) return 1;
    if (d_sub > r_sub) return 0;
    if (r_sub == 1) {
        /* P_bas[0] is already normalized (first nonzero == 1). Compare against normalized V3 rows! */
        uint32_t tmp[8];
        for (int i = 0; i < N3; i++) {
            const uint32_t *vi = V3 + (size_t)i * 8;
            /* Fast leading-zero check before full normalize */
            int fi = 0;
            while (fi < 8 && vi[fi] == 0) fi++;
            if (fi == 8) continue;
            if (P_bas[fi] != 1) continue;
            int prev_nz = 0;
            for (int j = 0; j < fi; j++) if (P_bas[j]) { prev_nz = 1; break; }
            if (prev_nz) continue;
            uint32_t val = vi[fi];
            if (val == 1) {
                if (vecs_equal(P_bas, vi, 8)) return 1;
            } else {
                uint32_t inv = mod_inv(val, p);
                for (int j = 0; j < 8; j++) tmp[j] = vi[j] ? barrett_mul(vi[j], inv, p, mu) : 0;
                if (vecs_equal(P_bas, tmp, 8)) return 1;
            }
        }
        return 0;
    }
    int pair[2] = {-1, -1};
    int piv_u[MAX_RK];
    uint32_t bas_u[MAX_RK * 8];
    if (r_sub == 2) {
        return can_span_within_2_pre(P_bas, d_sub, piv_u, bas_u, 0, V3, NULL, N3, 8, p, mu, pair) != 0;
    }
    /* r_sub == 3 */
    if (can_span_within_2_pre(P_bas, d_sub, piv_u, bas_u, 0, V3, NULL, N3, 8, p, mu, pair) != 0) return 1;
    for (int i = 0; i < N3 - 2; i++) {
        int rk_u = 0;
        rref_append_vec(V3 + (size_t)i * 8, 8, p, mu, piv_u, bas_u, &rk_u);
        if (can_span_within_2_pre(P_bas, d_sub, piv_u, bas_u, rk_u, V3 + (size_t)(i + 1) * 8, NULL, N3 - 1 - i, 8, p, mu, pair) != 0) {
            return 1;
        }
    }
    return 0;
}

/*
 * Batch-classify all 4-qubit Pauli orbit reps for excluding rank `r` (r in {2, 3, 4}).
 * For each orbit rep `i`, computes lower bound `out_lb[i]` in {r, r-1, r-2}:
 *   - r     : chi((I-g)T) >= r     (NOT cheap!)
 *   - r - 1 : chi((I-g)T) == r - 1 (cheap, NOT pair-shareable!)
 *   - r - 2 : chi((I-g)T) <= r - 2 (cheap AND pair-shareable!)
 * Returns 0 on completion, or 1 if total cheap Paulis exceeded `cheap_cap` (sound early abort!).
 */
PV_EXPORT
int batch_proj_exact_n4_c(
    const uint32_t *T_fp, int d, int r,
    const int *rep_codes, const int *orb_sizes, int n_orbs,
    const uint32_t *V3, int N3,
    uint32_t p, uint32_t im_u, int cheap_cap,
    int *out_lb
) {
    if (r < 2 || r > 4 || d <= 0 || d > 16) return -1;
    uint64_t mu = barrett_mu(p);
    uint32_t proj[16 * 8];
    int piv_p[16];
    uint32_t bas_p[16 * 8];
    int cheap_total = 0;

    for (int oi = 0; oi < n_orbs; oi++) {
        int code = rep_codes[oi];
        int s = code & 1;
        int xz = code >> 1;
        int x = (xz >> 4) & 15;
        int z = xz & 15;
        project_n4_to_n3(T_fp, d, x, z, s, p, im_u, mu, proj);
        int d_sub = rref_mod(proj, d, 8, p, mu, piv_p, bas_p);
        /* Test if rank <= r - 1 */
        if (!exact_n3_le_r(bas_p, d_sub, r - 1, V3, N3, p, mu)) {
            out_lb[oi] = r;
        } else {
            cheap_total += orb_sizes[oi];
            if (cheap_total > cheap_cap) {
                return 1; /* sound early abort */
            }
            if (r >= 3 && exact_n3_le_r(bas_p, d_sub, r - 2, V3, N3, p, mu)) {
                out_lb[oi] = r - 2;
            } else {
                out_lb[oi] = r - 1;
            }
        }
    }
    return 0;
}

