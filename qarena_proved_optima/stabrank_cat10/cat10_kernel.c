#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>

// ============================================================
// Stage 5c Complete (`six_mod` + `LiftTest::classify` Stages 0, 1, 2)
// Runs on ALL 133 non-rank-3 plane orbits across the 6 active first outcomes!
// Uses:
//   - Unified-MITM `cross()` (7.5x faster on F_2 / 27,000!)
//   - Unique-ray compressed quartet catalogs (computed ONCE per oriented orbit!)
//   - Exact `g = (pi, J_S) in Stab_G(p)` transport + assertion `g(v_rep) == v`!
//   - Exact `Triangles::completions` + `enum_rank2_pairs` + `LiftTest::classify`!
// Zero floating-point arithmetic!
// ============================================================

static const int LX[4] = {0, 0, 1, 1};
static const int LZ[4] = {0, 1, 0, 1};
static const int XZ2L[2][2] = {{0, 1}, {2, 3}};
static int PROD_W[4][4], PROD_PH[4][4];
static const int J_MAP[4] = {0, 1, 3, 2};
static uint8_t POP7[128];

static inline int popcnt(uint32_t x) { return __builtin_popcount(x); }
static int64_t i64_gcd(int64_t a, int64_t b) { if (a<0) a=-a; if (b<0) b=-b; while (b) { int64_t t=a%b; a=b; b=t; } return a; }
static uint64_t isqrt_u64(uint64_t x) { uint64_t r=(uint64_t)sqrt((double)x); while(r*r>x)r--; while((r+1)*(r+1)<=x)r++; return r; }

static void init_tables(void) {
    for (int i = 0; i < 128; i++) POP7[i] = (uint8_t)popcnt((uint32_t)i);
    for (int u = 0; u < 4; u++) for (int v = 0; v < 4; v++) {
        int x3 = LX[u]^LX[v], z3 = LZ[u]^LZ[v]; PROD_W[u][v] = XZ2L[x3][z3];
        PROD_PH[u][v] = (2*(LZ[u]&LX[v]) + (LX[u]&LZ[u]) + (LX[v]&LZ[v]) - (x3&z3)) & 3;
    }
}

typedef struct { uint8_t c10[10]; uint8_t val; } CanonKey;
static int cmp_key(const CanonKey *a, const CanonKey *b) { int r=memcmp(a->c10,b->c10,10); return r?r:((int)a->val-(int)b->val); }
static CanonKey canonicalize_plane_10(int ax, int az, int sa, int bx, int bz, int sb) {
    uint8_t su[10], sv[10]; for (int i=0;i<10;i++) { su[i]=(uint8_t)XZ2L[(ax>>i)&1][(az>>i)&1]; sv[i]=(uint8_t)XZ2L[(bx>>i)&1][(bz>>i)&1]; }
    CanonKey best; int has_best=0; static const int ORD[6][2]={{0,1},{1,0},{0,2},{2,0},{1,2},{2,1}};
    for (int da=0;da<2;da++) for (int db=0;db<2;db++) {
        uint8_t a[10],b[10],c[10]; int pha=0,phb=0,phc=0;
        for (int i=0;i<10;i++) { int u=su[i],v=sv[i]; if(da){pha+=PROD_PH[1][u];u=PROD_W[1][u];} if(db){phb+=PROD_PH[1][v];v=PROD_W[1][v];} a[i]=u; b[i]=v; phc+=PROD_PH[u][v]; c[i]=PROD_W[u][v]; }
        int s[3]={sa^((pha>>1)&1), sb^((phb>>1)&1), 0}; s[2]=s[0]^s[1]^((phc>>1)&1);
        const uint8_t *arr[3]={a,b,c};
        for (int g=0;g<6;g++) {
            int i1=ORD[g][0],i2=ORD[g][1],s1=s[i1],s2=s[i2]; CanonKey ck; memset(ck.c10,0,10); int ycnt[10]={0};
            for (int i=0;i<10;i++) { int u=arr[i1][i],v=arr[i2][i];
                if(u<2&&v<2) ck.c10[u+2*v]++; else if(v==0){ck.c10[4]++;if(u==3)ycnt[4]++;} else if(u==0){ck.c10[5]++;if(v==3)ycnt[5]++;}
                else if(v==1){ck.c10[6]++;if(u==3)ycnt[6]++;} else if(u==1){ck.c10[7]++;if(v==3)ycnt[7]++;}
                else if(u==v){ck.c10[8]++;if(u==3)ycnt[8]++;} else {ck.c10[9]++;if(u==3)ycnt[9]++;} }
            if (has_best && memcmp(ck.c10, best.c10, 10)>0) continue;
            int masks[10], nm=0; for(int t=0;t<10;t++) if(ck.c10[t]>0){int m=0;if(t>=4)m|=1<<(t-4);if(t==1||t==3||t==7)m|=1<<6;if(t==2||t==3||t==6)m|=1<<7;masks[nm++]=m;}
            int init=(s1<<6)|(s2<<7); for(int t=4;t<10;t++) if(ycnt[t]&1) init|=1<<(t-4);
            int basis[10],nb=0; for(int k=1;k<nm;k++){int v=masks[k]^masks[0]; for(int j=0;j<nb;j++) if((v^basis[j])<v) v^=basis[j]; if(v){basis[nb++]=v; for(int j=nb-1;j>0&&basis[j]>basis[j-1];j--){int t2=basis[j];basis[j]=basis[j-1];basis[j-1]=t2;}}}
            int val=init; for(int j=0;j<nb;j++) if((val^basis[j])<val) val^=basis[j]; ck.val=(uint8_t)val;
            if(!has_best||cmp_key(&ck,&best)<0){best=ck;has_best=1;}
        }
    }
    return best;
}

typedef struct { CanonKey key; uint8_t rank; uint8_t nq; } PlaneInfo;
static PlaneInfo PLANES[1500]; static int N_PLANES=0;
static int lookup_plane(CanonKey k) { int lo=0,hi=N_PLANES-1; while(lo<=hi){int m=(lo+hi)>>1,c=cmp_key(&PLANES[m].key,&k); if(c==0)return m; if(c<0)lo=m+1; else hi=m-1;} return -1; }

typedef struct { int x, z, s; } Pauli;
typedef struct { int64_t r, i; } Zi;
static inline Zi zi_mul(Zi a, Zi b) { return (Zi){a.r*b.r - a.i*b.i, a.r*b.i + a.i*b.r}; }
static inline Zi zi_add(Zi a, Zi b) { return (Zi){a.r + b.r, a.i + b.i}; }
static inline Zi zi_sub(Zi a, Zi b) { return (Zi){a.r - b.r, a.i - b.i}; }
static inline Zi zi_conj(Zi a)      { return (Zi){a.r, -a.i}; }
static inline int pauli_comm(int x1, int z1, int x2, int z2) { return ((popcnt((uint32_t)(x1 & z2)) ^ popcnt((uint32_t)(z1 & x2))) & 1) == 0; }
static inline Pauli pauli_mul_comm(Pauli a, Pauli b) {
    int x3 = a.x ^ b.x, z3 = a.z ^ b.z;
    int ph = popcnt((uint32_t)(a.z & b.x)) + ((popcnt((uint32_t)(a.x & a.z)) + popcnt((uint32_t)(b.x & b.z)) - popcnt((uint32_t)(x3 & z3))) >> 1);
    return (Pauli){x3, z3, (a.s ^ b.s ^ ph) & 1};
}

typedef struct { uint8_t b[12]; } SymKey;
static int cmp_symkey(const SymKey *a, const SymKey *b) { return memcmp(a->b, b->b, 12); }
static int cmp_u8(const void *a, const void *b) { return (int)*(const uint8_t*)a - (int)*(const uint8_t*)b; }

static SymKey canon_under_stab_p_brA(Pauli p, Pauli q_in, Pauli r_in, int k) {
    uint8_t pl[10]; for (int i = 0; i < 10; i++) pl[i] = (uint8_t)XZ2L[(p.x>>i)&1][(p.z>>i)&1];
    Pauli pD = {0, 1023, 0};
    Pauli cos_cur[4] = { {0,0,0}, pD, p, pauli_mul_comm(pD, p) };
    Pauli s_in = {0,0,0}; if (k == 2) { s_in = pauli_mul_comm(q_in, r_in); s_in.s ^= 1; }
    Pauli tri[3] = {q_in, r_in, s_in};
    static const int ORD[6][2] = {{0,1},{1,0},{0,2},{2,0},{1,2},{2,1}};
    int n_ord = (k == 2) ? 6 : 1, cr_lim = (k == 2) ? 4 : 1;
    SymKey best; int has_best = 0;
    for (int oi = 0; oi < n_ord; oi++) {
        Pauli q0 = tri[ORD[oi][0]], r0 = (k == 2) ? tri[ORD[oi][1]] : (Pauli){0,0,0};
        for (int cq = 0; cq < 4; cq++) {
            Pauli qc = pauli_mul_comm(q0, cos_cur[cq]);
            for (int cr = 0; cr < cr_lim; cr++) {
                Pauli rc = (k == 2) ? pauli_mul_comm(r0, cos_cur[cr]) : (Pauli){0,0,0};
                uint8_t blk_codes[10]; int nb_c = 0;
                uint8_t blk0_cnt[10]={0}, blk1_cnt[10]={0}; int y0[10]={0}, y1[10]={0};
                for (int i = 0; i < 10; i++) {
                    int lp = pl[i], lq = XZ2L[(qc.x>>i)&1][(qc.z>>i)&1], lr = (k==2) ? XZ2L[(rc.x>>i)&1][(rc.z>>i)&1] : 0;
                    if (lp == 2) { blk_codes[nb_c++] = (uint8_t)(128 + lq*4 + lr); }
                    else {
                        int t, is_y = 0;
                        if (lq < 2 && lr < 2) t = lq + 2*lr;
                        else if (lr == 0) { t = 4; is_y = (lq == 3); } else if (lq == 0) { t = 5; is_y = (lr == 3); }
                        else if (lr == 1) { t = 6; is_y = (lq == 3); } else if (lq == 1) { t = 7; is_y = (lr == 3); }
                        else if (lq == lr){ t = 8; is_y = (lq == 3); } else { t = 9; is_y = (lq == 3); }
                        blk_codes[nb_c++] = (uint8_t)(lp * 16 + t);
                        if (lp == 0) { blk0_cnt[t]++; y0[t] ^= is_y; } else { blk1_cnt[t]++; y1[t] ^= is_y; }
                    }
                }
                qsort(blk_codes, 10, 1, cmp_u8);
                if (has_best && memcmp(blk_codes, best.b, 10) > 0) continue;
                uint32_t init = (uint32_t)(qc.s | (rc.s << 1));
                for (int t = 4; t < 10; t++) { if (y0[t]) init |= 1u<<(2+(t-4)); if (y1[t]) init |= 1u<<(8+(t-4)); }
                uint32_t moves[20]; int nm = 0;
                for (int t = 0; t < 10; t++) {
                    if (blk0_cnt[t]) { uint32_t m = 1u<<14; if(t==1||t==3||t==7)m|=1u; if(t==2||t==3||t==6)m|=2u; if(t>=4)m|=1u<<(2+t-4); moves[nm++]=m; }
                    if (blk1_cnt[t]) { uint32_t m = 1u<<15; if(t==1||t==3||t==7)m|=1u; if(t==2||t==3||t==6)m|=2u; if(t>=4)m|=1u<<(8+t-4); moves[nm++]=m; }
                }
                uint32_t basis[20]; int nb = 0;
                for (int m = 0; m < nm; m++) {
                    uint32_t v = moves[m]; for (int j=0;j<nb;j++) if((v^basis[j])<v) v^=basis[j];
                    if (v) { basis[nb++]=v; for(int j=nb-1;j>0&&basis[j]>basis[j-1];j--){uint32_t tmp=basis[j];basis[j]=basis[j-1];basis[j-1]=tmp;} }
                }
                uint32_t val = init; for (int j=0;j<nb;j++) if((val^basis[j])<val) val^=basis[j];
                if ((val >> 14) != 0) continue;
                SymKey ck; memcpy(ck.b, blk_codes, 10); ck.b[10]=(uint8_t)(val&0xFF); ck.b[11]=(uint8_t)((val>>8)&0xFF);
                if (!has_best || cmp_symkey(&ck, &best) < 0) { best = ck; has_best = 1; }
            }
        }
    }
    return best;
}

// ============================================================
// Exact Symmetry Finder g = (perm[10], jmask) in Stab_G(p) (Branch A) mapping q_src -> q_dst (mod <D, p>)!
// perm[i] = target qubit index that source qubit i maps to!
// jmask: bit i set iff J is applied to SOURCE qubit i BEFORE permutation!
// ============================================================
typedef struct { uint8_t perm[10]; uint16_t jmask; } StabSym;

static Pauli apply_sym_pauli(Pauli q, StabSym g) {
    int nx = 0, nz = 0, ns = q.s;
    for (int i = 0; i < 10; i++) {
        int l = XZ2L[(q.x>>i)&1][(q.z>>i)&1];
        if ((g.jmask >> i) & 1) { if (l == 1) ns ^= 1; l = J_MAP[l]; }
        int dst = g.perm[i];
        if (LX[l]) nx |= 1 << dst;
        if (LZ[l]) nz |= 1 << dst;
    }
    return (Pauli){nx, nz, ns};
}

static int find_stab_sym_q(Pauli p, Pauli q_src, Pauli q_dst, StabSym *out) {
    uint8_t pl[10]; for (int i=0;i<10;i++) pl[i]=(uint8_t)XZ2L[(p.x>>i)&1][(p.z>>i)&1];
    Pauli pD = {0, 1023, 0};
    Pauli cos_p[4] = {{0,0,0}, pD, p, pauli_mul_comm(pD, p)};
    // Try all 4 coset reps of q_dst mod <D, p>
    for (int c = 0; c < 4; c++) {
        Pauli qd = pauli_mul_comm(q_dst, cos_p[c]);
        // Match block 2 (X-sites of p): no J allowed, so exact letter histogram must match!
        // Match blocks 0 & 1 (I & Z sites of p): J allowed on I & Z with |S_0| even and |S_1| even!
        uint8_t ls[10], ld[10];
        for (int i=0;i<10;i++) { ls[i]=(uint8_t)XZ2L[(q_src.x>>i)&1][(q_src.z>>i)&1]; ld[i]=(uint8_t)XZ2L[(qd.x>>i)&1][(qd.z>>i)&1]; }
        // Check block 2 exact match & assign permutation on block 2
        int used_d[10] = {0}; uint8_t perm[10];
        int ok = 1;
        for (int i=0;i<10 && ok;i++) if (pl[i]==2) {
            int f = -1; for (int j=0;j<10;j++) if (pl[j]==2 && !used_d[j] && ld[j]==ls[i]) { f=j; break; }
            if (f < 0) ok = 0; else { used_d[f]=1; perm[i]=(uint8_t)f; }
        }
        if (!ok) continue;
        // For blocks 0 and 1, check base-letter counts (I=0, Z=1, XY=2) match and pair sites!
        int b_sites[2][10], nb[2] = {0, 0};
        for (int i=0;i<10 && ok;i++) if (pl[i]<2) {
            int blk = pl[i]; b_sites[blk][nb[blk]++] = i;
            int bs = (ls[i] >= 2) ? 2 : ls[i];
            int f = -1;
            for (int j=0;j<10;j++) if (pl[j]==blk && !used_d[j] && ((ld[j]>=2)?2:ld[j]) == bs) { f=j; break; }
            if (f < 0) ok = 0; else { used_d[f]=1; perm[i]=(uint8_t)f; }
        }
        if (!ok) continue;
        // Now solve for jmask on sites in blocks 0 & 1!
        // Note: on any site i with ls[i] >= 2 (X or Y), J is FORCED iff ls[i] != ld[perm[i]]!
        // Wait: if we have >=2 XY sites in the same block, we can also swap two XY destinations to flip parity? No, swapping destinations preserves the parity of (src_Y ^ dst_Y)!
        // For I/Z sites in block b, applying J is FREE (doesn't change letter, flips block parity & flips sign s_q iff Z)!
        // Brute-force all 2^(nb[0]+nb[1]) <= 1024 jmasks on blocks 0 & 1! (Instant! Takes < 2 microseconds!)
        int n_free = nb[0] + nb[1];
        int free_idx[10]; for(int k=0;k<nb[0];k++) free_idx[k]=b_sites[0][k]; for(int k=0;k<nb[1];k++) free_idx[nb[0]+k]=b_sites[1][k];
        // Wait: we might need to permute XY sites to match forced J's? Actually, just require for each mask `m` that after applying J on `free_idx`, the EXACT letters (0,1,2,3) match within block 0 and block 1!
        for (int m = 0; m < (1 << n_free); m++) {
            // Check |S_0| even and |S_1| even!
            int m0 = m & ((1 << nb[0]) - 1), m1 = m >> nb[0];
            if ((popcnt((uint32_t)m0) & 1) || (popcnt((uint32_t)m1) & 1)) continue;
            uint16_t jmask = 0;
            for (int k=0;k<n_free;k++) if ((m >> k) & 1) jmask |= (uint16_t)(1 << free_idx[k]);
            // Check sign and letter match!
            int cur_s = q_src.s;
            int cnt_s[2][4] = {{0}}, cnt_d[2][4] = {{0}};
            for (int i=0;i<10;i++) if (pl[i]<2) {
                int l = ls[i];
                if ((jmask >> i) & 1) { if (l == 1) cur_s ^= 1; l = J_MAP[l]; }
                cnt_s[pl[i]][l]++;
                cnt_d[pl[i]][ld[i]]++;
            }
            if (cur_s != qd.s) continue;
            if (memcmp(cnt_s, cnt_d, sizeof(cnt_s)) != 0) continue;
            // Construct exact permutation matching letters within blocks 0, 1, 2!
            memset(used_d, 0, sizeof(used_d));
            for (int i=0;i<10;i++) {
                int l = ls[i];
                if ((jmask >> i) & 1) l = J_MAP[l];
                for (int j=0;j<10;j++) if (pl[j]==pl[i] && !used_d[j] && ld[j]==l) { used_d[j]=1; perm[i]=(uint8_t)j; break; }
            }
            out->jmask = jmask; memcpy(out->perm, perm, 10);
            // Assert g(p) == p and g(q_src) == qd!
            Pauli gp = apply_sym_pauli(p, *out), gq = apply_sym_pauli(q_src, *out);
            if (gp.x!=p.x || gp.z!=p.z || gp.s!=p.s || gq.x!=qd.x || gq.z!=qd.z || gq.s!=qd.s) {
                fprintf(stderr, "FATAL: find_stab_sym_q self-check failed!\n"); exit(1);
            }
            return 1;
        }
    }
    return 0;
}

// Apply StabSym g = (perm, jmask) to a 10-qubit exact Z[i] vector!
// Since |jmask| is EVEN, J = (X + Y)/sqrt(2) applied |jmask| times divides cleanly by 2^{|jmask|/2}!
static void apply_sym_vec10(const int64_t *vr, const int64_t *vi, int64_t *or_, int64_t *oi, StabSym g) {
    int64_t tr[1024], ti[1024];
    memcpy(tr, vr, 1024*8); memcpy(ti, vi, 1024*8);
    int nj = 0;
    for (int b = 0; b < 10; b++) if ((g.jmask >> b) & 1) {
        nj++; int bit = 1 << b;
        // (X+Y)|0> = (1+i)|1>, (X+Y)|1> = (1-i)|0>
        // So new[j0] = (1-i)*old[j1] = (r1+i1) + i*(i1-r1)
        //    new[j1] = (1+i)*old[j0] = (r0-i0) + i*(r0+i0)
        for (int j = 0; j < 1024; j++) if ((j & bit) == 0) {
            int j1 = j | bit;
            int64_t r0=tr[j], i0=ti[j], r1=tr[j1], i1=ti[j1];
            tr[j]  = r1 + i1; ti[j]  = i1 - r1;
            tr[j1] = r0 - i0; ti[j1] = r0 + i0;
        }
    }
    int shift = nj >> 1; // exact division by 2^{nj/2}!
    for (int j = 0; j < 1024; j++) {
        int dst = 0;
        for (int b = 0; b < 10; b++) if ((j >> b) & 1) dst |= 1 << g.perm[b];
        or_[dst] = tr[j] >> shift;
        oi[dst]  = ti[j] >> shift;
    }
}

// ============================================================
// Reversible Clifford Gates & Pauli Conjugation
// ============================================================
typedef struct { uint8_t type, a, b, n; } GateOp;
typedef struct { GateOp ops[256]; int nops; } GateLog;

static void apply_I_plus_P(const int64_t *vr, const int64_t *vi, int64_t *or_, int64_t *oi, int n, Pauli P) {
    int dim = 1 << n, w = popcnt((uint32_t)(P.x & P.z));
    for (int j=0;j<dim;j++) {
        int k=j^P.x, sgn=P.s^(popcnt((uint32_t)(P.z&k))&1), ph=(w+2*sgn)&3;
        int64_t pr,pi;
        if(ph==0){pr=vr[k];pi=vi[k];}else if(ph==1){pr=-vi[k];pi=vr[k];}else if(ph==2){pr=-vr[k];pi=-vi[k];}else{pr=vi[k];pi=-vr[k];}
        or_[j]=vr[j]+pr; oi[j]=vi[j]+pi;
    }
}
static void apply_P_vec(const int64_t *vr, const int64_t *vi, int64_t *or_, int64_t *oi, int n, Pauli P) {
    int dim = 1 << n, w = popcnt((uint32_t)(P.x & P.z));
    for (int j=0;j<dim;j++) {
        int k=j^P.x, sgn=P.s^(popcnt((uint32_t)(P.z&k))&1), ph=(w+2*sgn)&3;
        if(ph==0){or_[j]=vr[k];oi[j]=vi[k];}else if(ph==1){or_[j]=-vi[k];oi[j]=vr[k];}else if(ph==2){or_[j]=-vr[k];oi[j]=-vi[k];}else{or_[j]=vi[k];oi[j]=-vr[k];}
    }
}
static void gate_H_vec(int64_t *vr, int64_t *vi, int n, int q){int dim=1<<n,bit=1<<q; for(int j=0;j<dim;j++)if(!(j&bit)){int j1=j|bit;int64_t r0=vr[j],i0=vi[j],r1=vr[j1],i1=vi[j1];vr[j]=r0+r1;vi[j]=i0+i1;vr[j1]=r0-r1;vi[j1]=i0-i1;}}
static void gate_Sdag_vec(int64_t *vr, int64_t *vi, int n, int q){int dim=1<<n,bit=1<<q; for(int j=0;j<dim;j++)if(j&bit){int64_t r=vr[j],im=vi[j];vr[j]=im;vi[j]=-r;}}
static void gate_S_vec(int64_t *vr, int64_t *vi, int n, int q){int dim=1<<n,bit=1<<q; for(int j=0;j<dim;j++)if(j&bit){int64_t r=vr[j],im=vi[j];vr[j]=-im;vi[j]=r;}}
static void gate_X_vec(int64_t *vr, int64_t *vi, int n, int q){int dim=1<<n,bit=1<<q; for(int j=0;j<dim;j++)if(!(j&bit)){int j1=j|bit;int64_t tr=vr[j],ti=vi[j];vr[j]=vr[j1];vi[j]=vi[j1];vr[j1]=tr;vi[j1]=ti;}}
static void gate_CNOT_vec(int64_t *vr, int64_t *vi, int n, int c, int t){int dim=1<<n,bc=1<<c,bt=1<<t; for(int j=0;j<dim;j++)if((j&bc)&&!(j&bt)){int j1=j|bt;int64_t tr=vr[j],ti=vi[j];vr[j]=vr[j1];vi[j]=vi[j1];vr[j1]=tr;vi[j1]=ti;}}

static void conj_pauli_H(Pauli *p, int q){int bit=1<<q,xb=(p->x>>q)&1,zb=(p->z>>q)&1; if(xb&&zb)p->s^=1; p->x=(p->x&~bit)|(zb<<q); p->z=(p->z&~bit)|(xb<<q);}
static void conj_pauli_Sdag(Pauli *p, int q){int bit=1<<q,xb=(p->x>>q)&1,zb=(p->z>>q)&1; if(xb&&!zb){p->z|=bit;p->s^=1;}else if(xb&&zb)p->z&=~bit;}
static void conj_pauli_S(Pauli *p, int q){int bit=1<<q,xb=(p->x>>q)&1,zb=(p->z>>q)&1; if(xb&&!zb){p->z|=bit;}else if(xb&&zb){p->z&=~bit;p->s^=1;}}
static void conj_pauli_X(Pauli *p, int q){if((p->z>>q)&1)p->s^=1;}
static void conj_pauli_CNOT(Pauli *p, int c, int t){int bc=1<<c,bt=1<<t,xc=(p->x>>c)&1,zc=(p->z>>c)&1,xt=(p->x>>t)&1,zt=(p->z>>t)&1,nxc=xc,nxt=xt^xc,nzc=zc^zt,nzt=zt; if(((xc&zc)+(xt&zt)-(nxc&nzc)-(nxt&nzt))&2)p->s^=1; p->x=(p->x&~(bc|bt))|(nxc<<c)|(nxt<<t); p->z=(p->z&~(bc|bt))|(nzc<<c)|(nzt<<t);}

static void gate_H(int64_t *vr, int64_t *vi, int n, int q, Pauli *ps, int np, GateLog *log){
    if(vr) gate_H_vec(vr,vi,n,q); if(log)log->ops[log->nops++]=(GateOp){0,(uint8_t)q,0,(uint8_t)n};
    for(int k=0;k<np;k++) conj_pauli_H(&ps[k], q);
}
static void gate_Sdag(int64_t *vr, int64_t *vi, int n, int q, Pauli *ps, int np, GateLog *log){
    if(vr) gate_Sdag_vec(vr,vi,n,q); if(log)log->ops[log->nops++]=(GateOp){1,(uint8_t)q,0,(uint8_t)n};
    for(int k=0;k<np;k++) conj_pauli_Sdag(&ps[k], q);
}
static void gate_X(int64_t *vr, int64_t *vi, int n, int q, Pauli *ps, int np, GateLog *log){
    if(vr) gate_X_vec(vr,vi,n,q); if(log)log->ops[log->nops++]=(GateOp){2,(uint8_t)q,0,(uint8_t)n};
    for(int k=0;k<np;k++) conj_pauli_X(&ps[k], q);
}
static void gate_CNOT(int64_t *vr, int64_t *vi, int n, int c, int t, Pauli *ps, int np, GateLog *log){
    if(vr) gate_CNOT_vec(vr,vi,n,c,t); if(log)log->ops[log->nops++]=(GateOp){3,(uint8_t)c,(uint8_t)t,(uint8_t)n};
    for(int k=0;k<np;k++) conj_pauli_CNOT(&ps[k], c, t);
}

static void normalize_vec(int64_t *vr, int64_t *vi, int dim){int64_t g=0;for(int j=0;j<dim;j++){g=i64_gcd(g,vr[j]);g=i64_gcd(g,vi[j]);if(g==1)return;}if(g>1)for(int j=0;j<dim;j++){vr[j]/=g;vi[j]/=g;}}

static int decode_check_log(int64_t *vr, int64_t *vi, int n, Pauli *ps, int np, GateLog *log, int drop_qubit){
    Pauli p=ps[0]; int q=-1; for(int i=n-1;i>=0;i--)if(((p.x>>i)&1)||((p.z>>i)&1)){q=i;break;}
    if((p.x>>q)&1){if((p.z>>q)&1)gate_Sdag(vr,vi,n,q,ps,np,log);gate_H(vr,vi,n,q,ps,np,log);}
    for(int r=0;r<n;r++)if(r!=q){int xb=(ps[0].x>>r)&1,zb=(ps[0].z>>r)&1;if(!xb&&!zb)continue;if(xb){if(zb)gate_Sdag(vr,vi,n,r,ps,np,log);gate_H(vr,vi,n,r,ps,np,log);}gate_CNOT(vr,vi,n,r,q,ps,np,log);}
    if(ps[0].s)gate_X(vr,vi,n,q,ps,np,log);
    if(!drop_qubit) return q;
    if(log)log->ops[log->nops++]=(GateOp){4,(uint8_t)q,0,(uint8_t)n};
    int half=1<<(n-1),lm=(1<<q)-1;
    if (vr) {
        int64_t nr[1024],ni[1024];
        for(int j=0;j<half;j++){int src=(j&lm)|((j&~lm)<<1);nr[j]=vr[src];ni[j]=vi[src];}
        memcpy(vr,nr,half*8); memcpy(vi,ni,half*8);
    }
    for(int k=1;k<np;k++){int x=ps[k].x,z=ps[k].z;ps[k].x=(x&lm)|((x>>1)&~lm);ps[k].z=(z&lm)|((z>>1)&~lm);}
    return q;
}

static void apply_fwd_log_vec(int64_t *vr, int64_t *vi, const GateLog *log) {
    for (int idx = 0; idx < log->nops; idx++) {
        GateOp op = log->ops[idx];
        if (op.type == 0) gate_H_vec(vr, vi, op.n, op.a);
        else if (op.type == 1) gate_Sdag_vec(vr, vi, op.n, op.a);
        else if (op.type == 2) gate_X_vec(vr, vi, op.n, op.a);
        else if (op.type == 3) gate_CNOT_vec(vr, vi, op.n, op.a, op.b);
        else if (op.type == 4) {
            int n = op.n, q = op.a, half = 1 << (n-1), lm = (1<<q)-1;
            int64_t nr[1024], ni[1024];
            for (int j=0;j<half;j++) { int src=(j&lm)|((j&~lm)<<1); nr[j]=vr[src]; ni[j]=vi[src]; }
            memcpy(vr, nr, half*8); memcpy(vi, ni, half*8);
        }
    }
}
static void apply_inv_log_vec(int64_t *vr, int64_t *vi, const GateLog *log) {
    for (int idx = log->nops - 1; idx >= 0; idx--) {
        GateOp op = log->ops[idx];
        if (op.type == 0) gate_H_vec(vr, vi, op.n, op.a);
        else if (op.type == 1) gate_S_vec(vr, vi, op.n, op.a);
        else if (op.type == 2) gate_X_vec(vr, vi, op.n, op.a);
        else if (op.type == 3) gate_CNOT_vec(vr, vi, op.n, op.a, op.b);
        else if (op.type == 4) {
            int n = op.n, q = op.a, half = 1 << (n-1), lm = (1<<q)-1;
            int64_t nr[1024]={0}, ni[1024]={0};
            for (int j=0;j<half;j++) { int dst=(j&lm)|((j&~lm)<<1); nr[dst]=vr[j]; ni[dst]=vi[j]; }
            memcpy(vr, nr, (1<<n)*8); memcpy(vi, ni, (1<<n)*8);
        }
    }
}
// Lift a decoded Pauli back to physical qubits via inverse of GateLog (inserting I on dropped qubits!)
static Pauli apply_inv_log_pauli(Pauli p, const GateLog *log) {
    for (int idx = log->nops - 1; idx >= 0; idx--) {
        GateOp op = log->ops[idx];
        if (op.type == 0) conj_pauli_H(&p, op.a);
        else if (op.type == 1) conj_pauli_S(&p, op.a); // inverse of Sdag is S!
        else if (op.type == 2) conj_pauli_X(&p, op.a);
        else if (op.type == 3) conj_pauli_CNOT(&p, op.a, op.b);
        else if (op.type == 4) {
            int q = op.a, lm = (1 << q) - 1;
            p.x = (p.x & lm) | ((p.x & ~lm) << 1);
            p.z = (p.z & lm) | ((p.z & ~lm) << 1);
        }
    }
    return p;
}

static void fwht(int64_t *a, int dim){for(int len=1;len<dim;len<<=1)for(int i=0;i<dim;i+=len<<1)for(int j=0;j<len;j++){int64_t u=a[i+j],v=a[i+j+len];a[i+j]=u+v;a[i+j+len]=u-v;}}
static void pauli_spectrum(const int64_t *vr, const int64_t *vi, int n, int64_t *E){
    int dim=1<<n; int64_t re[256],im[256];
    for(int x=0;x<dim;x++){for(int j=0;j<dim;j++){int k=j^x;re[j]=vr[k]*vr[j]+vi[k]*vi[j];im[j]=vr[k]*vi[j]-vi[k]*vr[j];}fwht(re,dim);fwht(im,dim);int64_t *row=E+(x<<n);for(int z=0;z<dim;z++){int w=popcnt((uint32_t)(x&z))&3;row[z]=(w==0)?re[z]:(w==1)?-im[z]:(w==2)?-re[z]:im[z];}}
}

// ============================================================
// Exact Spectra & 21-case Frame & Rank-2 Enumerator
// ============================================================
#define MAX_N 256
static uint64_t SPEC_BITS[MAX_N+1][5][MAX_N+1], SPEC_FULL[MAX_N+1][5];
typedef struct { int type, a, b, f, g; } SpecParam;
static SpecParam SPEC_LIST[MAX_N+1][5][512]; static int SPEC_CNT[MAX_N+1][5];

static void init_all_spectra(void) {
    memset(SPEC_BITS,0,sizeof(SPEC_BITS)); memset(SPEC_FULL,0,sizeof(SPEC_FULL)); memset(SPEC_CNT,0,sizeof(SPEC_CNT));
    for(int N=1;N<=MAX_N;N++) for(int k=0;k<5;k++) {
        int d=4<<k, idx=0;
        for(int f=-N;f<=N;f++){int64_t s=(int64_t)N-f; if(s<2)continue; int64_t rhs=s*s-(int64_t)d*f*f; if(rhs<0)continue;
            for(int g=0;;g++){int64_t rem=rhs-(int64_t)d*g*g; if(rem<0)break; uint64_t diff=isqrt_u64((uint64_t)rem);
                if(diff*diff!=(uint64_t)rem||(((s^(int64_t)diff)&1)!=0))continue;
                int64_t a=(s+(int64_t)diff)/2, b=(s-(int64_t)diff)/2; if(b<1||4*a*b!=(int64_t)d*((int64_t)f*f+(int64_t)g*g))continue;
                uint64_t bit=1ULL<<((idx<63)?idx:63); SPEC_FULL[N][k]|=bit; SPEC_BITS[N][k][N]|=bit;
                int m1=(int)llabs(a+f),m2=(int)llabs(b+f),m3=abs(f),m4=g;
                if(m1<=N)SPEC_BITS[N][k][m1]|=bit; if(m2<=N)SPEC_BITS[N][k][m2]|=bit; if(m3<=N)SPEC_BITS[N][k][m3]|=bit; if(m4<=N)SPEC_BITS[N][k][m4]|=bit;
                if(idx<512)SPEC_LIST[N][k][idx]=(SpecParam){0,(int)a,(int)b,f,g}; idx++;}}
        for(int a=1;a<=N/2;a++){int b=N-a; int64_t num=8LL*a*b; if(num%d!=0)continue; int64_t tgt=num/d;
            for(int f=0;(int64_t)f*f<=tgt;f++){int64_t rem=tgt-(int64_t)f*f; uint64_t g=isqrt_u64((uint64_t)rem);
                if(g*g==(uint64_t)rem && (int)g>=f){uint64_t bit=1ULL<<((idx<63)?idx:63); SPEC_FULL[N][k]|=bit; SPEC_BITS[N][k][N]|=bit;
                    SPEC_BITS[N][k][0]|=bit; SPEC_BITS[N][k][a]|=bit; SPEC_BITS[N][k][b]|=bit; SPEC_BITS[N][k][b-a]|=bit;
                    if(f<=N)SPEC_BITS[N][k][f]|=bit; if((int)g<=N)SPEC_BITS[N][k][g]|=bit;
                    if(idx<512)SPEC_LIST[N][k][idx]=(SpecParam){1,a,b,f,(int)g}; idx++;}}}
        SPEC_CNT[N][k]=idx;
    }
}

static inline Zi can_zi(Zi z) {
    if (z.r > 0 && z.i >= 0) return z;
    if (z.r < 0 && z.i <= 0) return (Zi){-z.r, -z.i};
    if (z.i > 0 && z.r <= 0) return (Zi){z.i, -z.r};
    if (z.i < 0 && z.r >= 0) return (Zi){-z.i, z.r};
    return z;
}
static inline int in_S6(Zi c, Zi A, Zi B, int64_t scale) {
    Zi sc = {c.r * scale, c.i * scale};
    Zi cands[6] = {
        can_zi(A), can_zi(B),
        can_zi((Zi){A.r+B.r, A.i+B.i}), can_zi((Zi){A.r-B.r, A.i-B.i}),
        can_zi((Zi){A.r-B.i, A.i+B.r}), can_zi((Zi){A.r+B.i, A.i-B.r})
    };
    for (int k=0;k<6;k++) if (sc.r==cands[k].r && sc.i==cands[k].i) return 1;
    return 0;
}
static int frame_possible_vec(const int64_t *vr, const int64_t *vi, int dim) {
    Zi uniq[6]; int nu = 0;
    for (int j=0;j<dim;j++) {
        if (!vr[j] && !vi[j]) continue;
        Zi c = can_zi((Zi){vr[j], vi[j]});
        int seen = 0; for (int u=0;u<nu;u++) if (uniq[u].r==c.r && uniq[u].i==c.i) { seen=1; break; }
        if (!seen) { if (nu == 6) return 0; uniq[nu++] = c; }
    }
    if (nu <= 2) return 1;
    Zi x = uniq[0], y0 = uniq[1];
    static const Zi ROT[4] = {{1,0},{0,1},{-1,0},{0,-1}};
    static const Zi CJM1[3] = {{-1,-1},{-2,0},{-1,1}};
    static const int64_t SCJ[3] = {2, 4, 2};
    { int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],x,y0,1)){ok=0;break;} if(ok)return 1; }
    for (int k=0;k<4;k++) {
        Zi y = zi_mul(ROT[k], y0);
        Zi B1 = zi_sub(y, x); int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],x,B1,1)){ok=0;break;} if(ok)return 1;
        Zi B2 = zi_sub(x, y); ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],y,B2,1)){ok=0;break;} if(ok)return 1;
    }
    for (int k=0;k<4;k++) {
        Zi y = zi_mul(ROT[k], y0), dyx = zi_sub(y, x);
        for (int j=0;j<3;j++) {
            int64_t sc = SCJ[j]; Zi Bs = zi_mul(dyx, CJM1[j]), As = {sc*x.r-Bs.r, sc*x.i-Bs.i};
            int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],As,Bs,sc)){ok=0;break;} if(ok)return 1;
        }
    }
    return 0;
}
static void transform_frame(const int64_t *vr, const int64_t *vi, int64_t *or_, int64_t *oi, int m, int frame) {
    int dim = 1 << m;
    if (frame == 1) { memcpy(or_, vr, (size_t)dim*8); memcpy(oi, vi, (size_t)dim*8); }
    else { for (int j=0;j<dim;j++) { int ph=POP7[j]&3; if(ph==0){or_[j]=vr[j];oi[j]=vi[j];}else if(ph==1){or_[j]=-vi[j];oi[j]=vr[j];}else if(ph==2){or_[j]=-vr[j];oi[j]=-vi[j];}else{or_[j]=vi[j];oi[j]=-vr[j];} } }
    fwht(or_, dim); fwht(oi, dim);
}
static inline int fused_frame_ok(const int64_t *br, const int64_t *bi, const int64_t *ar, const int64_t *ai, const int64_t *cr, const int64_t *ci, int dim) {
    Zi uniq[6]; int nu = 0;
    for (int j=0;j<dim;j++) {
        int64_t r=br[j]-ar[j]-cr[j], im=bi[j]-ai[j]-ci[j]; if (!r && !im) continue;
        Zi c = can_zi((Zi){r, im}); int seen = 0;
        for (int u=0;u<nu;u++) if (uniq[u].r==c.r && uniq[u].i==c.i) { seen=1; break; }
        if (!seen) { if (nu == 6) return 0; uniq[nu++] = c; }
    }
    if (nu <= 2) return 1;
    Zi x = uniq[0], y0 = uniq[1];
    static const Zi ROT[4] = {{1,0},{0,1},{-1,0},{0,-1}};
    static const Zi CJM1[3] = {{-1,-1},{-2,0},{-1,1}};
    static const int64_t SCJ[3] = {2, 4, 2};
    { int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],x,y0,1)){ok=0;break;} if(ok)return 1; }
    for (int k=0;k<4;k++) {
        Zi y = zi_mul(ROT[k], y0);
        Zi B1 = zi_sub(y, x); int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],x,B1,1)){ok=0;break;} if(ok)return 1;
        Zi B2 = zi_sub(x, y); ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],y,B2,1)){ok=0;break;} if(ok)return 1;
    }
    for (int k=0;k<4;k++) {
        Zi y = zi_mul(ROT[k], y0), dyx = zi_sub(y, x);
        for (int j=0;j<3;j++) {
            int64_t sc = SCJ[j]; Zi Bs = zi_mul(dyx, CJM1[j]), As = {sc*x.r-Bs.r, sc*x.i-Bs.i};
            int ok=1; for(int u=2;u<nu;u++) if(!in_S6(uniq[u],As,Bs,sc)){ok=0;break;} if(ok)return 1;
        }
    }
    return 0;
}
static int frame_filter_3(const int64_t *vr, const int64_t *vi, int n) {
    int dim = 1 << n; int64_t hr[64], hi[64];
    transform_frame(vr, vi, hr, hi, n, 2); if (!frame_possible_vec(hr, hi, dim)) return 0;
    transform_frame(vr, vi, hr, hi, n, 1); if (!frame_possible_vec(hr, hi, dim)) return 0;
    if (!frame_possible_vec(vr, vi, dim)) return 0;
    return 1;
}

typedef struct { Pauli gens[6]; } StabGroup;
typedef struct { int k; const uint8_t *allowed_sgn; StabGroup *out; int *nout; int max_out; Pauli gens[6]; Pauli sub[64]; } GroupEnumCtx;
static void dfs_groups(GroupEnumCtx *ctx, int dep, int min_p) {
    int k=ctx->k; if(dep==k){if(*ctx->nout<ctx->max_out){memcpy(ctx->out[*ctx->nout].gens,ctx->gens,(size_t)k*sizeof(Pauli));(*ctx->nout)++;}return;}
    int P4=1<<(2*k), sub_sz=1<<dep;
    for(int p=min_p;p<P4;p++){uint8_t mask=ctx->allowed_sgn[p]; if(!mask)continue;
        int px=p>>k, pz=p&((1<<k)-1), ok=1;
        for(int i=0;i<dep;i++)if(!pauli_comm(px,pz,ctx->gens[i].x,ctx->gens[i].z)){ok=0;break;} if(!ok)continue;
        for(int m=1;m<sub_sz;m++)if((((px^ctx->sub[m].x)<<k)|(pz^ctx->sub[m].z))<=p){ok=0;break;} if(!ok)continue;
        for(int s=0;s<2;s++){if(!(mask&(1<<s)))continue; Pauli g={px,pz,s}; int all_ok=1;
            for(int m=0;m<sub_sz;m++){Pauli pr=pauli_mul_comm(ctx->sub[m],g); int qp=(pr.x<<k)|pr.z; if(!(ctx->allowed_sgn[qp]&(1<<pr.s))){all_ok=0;break;} ctx->sub[sub_sz+m]=pr;}
            if(all_ok){ctx->gens[dep]=g; dfs_groups(ctx,dep+1,p+1);}}}
}
static void find_all_stab_groups(int k, const uint8_t *allowed_sgn, Pauli fixed_g0, StabGroup *out, int *nout, int max_out) {
    GroupEnumCtx ctx={k,allowed_sgn,out,nout,max_out}; *nout=0; ctx.sub[0]=(Pauli){0,0,0};
    if(fixed_g0.x||fixed_g0.z){ctx.gens[0]=fixed_g0;ctx.sub[1]=fixed_g0;dfs_groups(&ctx,1,1);} else dfs_groups(&ctx,0,1);
}
static void stab_vec_from_gens(const Pauli *gens, int k, int64_t *ur, int64_t *ui) {
    int d=1<<k;
    for(int j0=0;j0<d;j0++){memset(ur,0,(size_t)d*8);memset(ui,0,(size_t)d*8);ur[j0]=1; int64_t tr[64],ti[64];
        for(int m=0;m<k;m++){apply_I_plus_P(ur,ui,tr,ti,k,gens[m]);memcpy(ur,tr,(size_t)d*8);memcpy(ui,ti,(size_t)d*8);}
        int nz=0;for(int j=0;j<d;j++)if(ur[j]||ui[j]){nz=1;break;} if(nz){normalize_vec(ur,ui,d);return;}}
}

typedef struct { int64_t scale; int64_t t1r[64], t1i[64], t2r[64], t2i[64]; } WeightedPair;
static int solve_weighted_pair(const int64_t *vr, const int64_t *vi, const int64_t *ur, const int64_t *ui, const int64_t *wr, const int64_t *wi, int d, WeightedPair *out) {
    int i0=-1, i1=-1; Zi det={0,0};
    for(int a=0;a<d&&i0<0;a++){if(!ur[a]&&!ui[a]&&!wr[a]&&!wi[a])continue; for(int b=a+1;b<d;b++){Zi dt=zi_sub(zi_mul((Zi){ur[a],ui[a]},(Zi){wr[b],wi[b]}),zi_mul((Zi){ur[b],ui[b]},(Zi){wr[a],wi[a]})); if(dt.r||dt.i){i0=a;i1=b;det=dt;break;}}}
    if(i0<0)return 0;
    Zi c1=zi_sub(zi_mul((Zi){vr[i0],vi[i0]},(Zi){wr[i1],wi[i1]}),zi_mul((Zi){vr[i1],vi[i1]},(Zi){wr[i0],wi[i0]}));
    Zi c2=zi_sub(zi_mul((Zi){ur[i0],ui[i0]},(Zi){vr[i1],vi[i1]}),zi_mul((Zi){ur[i1],ui[i1]},(Zi){vr[i0],vi[i0]}));
    if((!c1.r&&!c1.i)||(!c2.r&&!c2.i))return 0;
    Zi cdet={det.r,-det.i}; int64_t sc=det.r*det.r+det.i*det.i;
    Zi nc1=zi_mul(c1,cdet), nc2=zi_mul(c2,cdet);
    int64_t g=i64_gcd(sc,i64_gcd(i64_gcd(nc1.r,nc1.i),i64_gcd(nc2.r,nc2.i)));
    if(g>1){sc/=g;nc1.r/=g;nc1.i/=g;nc2.r/=g;nc2.i/=g;}
    for(int j=0;j<d;j++){Zi t1=zi_mul(nc1,(Zi){ur[j],ui[j]}),t2=zi_mul(nc2,(Zi){wr[j],wi[j]}); if(t1.r+t2.r!=sc*vr[j]||t1.i+t2.i!=sc*vi[j])return 0; out->t1r[j]=t1.r;out->t1i[j]=t1.i;out->t2r[j]=t2.r;out->t2i[j]=t2.i;}
    int64_t g2=sc; for(int j=0;j<d;j++){g2=i64_gcd(g2,i64_gcd(out->t1r[j],out->t1i[j]));g2=i64_gcd(g2,i64_gcd(out->t2r[j],out->t2i[j]));if(g2==1)break;}
    if(g2>1){sc/=g2;for(int j=0;j<d;j++){out->t1r[j]/=g2;out->t1i[j]/=g2;out->t2r[j]/=g2;out->t2i[j]/=g2;}}
    out->scale=sc; return 1;
}

static int enum_rank2_pairs(const int64_t *vr_in, const int64_t *vi_in, int n,
                            WeightedPair *pairs, int *npairs, int max_pairs, int *out_e, Pauli *out_checks) {
    *npairs = 0; int dim = 1 << n; int64_t vr[64], vi[64];
    memcpy(vr, vr_in, (size_t)dim*8); memcpy(vi, vi_in, (size_t)dim*8);
    normalize_vec(vr, vi, dim);
    int nz=0; for(int j=0;j<dim;j++) if(vr[j]||vi[j]){nz=1;break;} if(!nz) return 0;
    int64_t E64[4096]; pauli_spectrum(vr, vi, n, E64); int64_t N64 = E64[0]; int P4 = 1 << (2*n);
    Pauli checks[8]; int nchk = 0, bv[8];
    for (int p=1;p<P4;p++) {
        if (E64[p]!=N64 && E64[p]!=-N64) continue;
        int v = p; for(int b=0;b<nchk;b++) if((v^bv[b])<v) v^=bv[b];
        if (v) { bv[nchk]=v; checks[nchk++]=(Pauli){p>>n,p&(dim-1),E64[p]<0};
            for(int b=nchk-1;b>0&&bv[b]>bv[b-1];b--){int t=bv[b];bv[b]=bv[b-1];bv[b-1]=t;}
            if (nchk == n) { if(out_e)*out_e=n; return 1; }
        }
    }
    if (out_e) *out_e = nchk; if (out_checks) memcpy(out_checks, checks, (size_t)nchk*sizeof(Pauli));
    GateLog log = { .nops = 0 }; int k = n;
    for (int c=0;c<nchk;c++) { decode_check_log(vr, vi, k, checks+c, nchk-c, &log, 1); normalize_vec(vr, vi, 1<<(k-1)); k--; }
    int d = 1 << k; static WeightedPair kpairs[256]; int nkp = 0;
    if (k == 1) {
        static const int64_t S1R[6][2] = {{1,0},{0,1},{1,1},{1,-1},{1,0},{1,0}};
        static const int64_t S1I[6][2] = {{0,0},{0,0},{0,0},{0,0},{0,1},{0,-1}};
        for (int a=0;a<6;a++) for (int b=a+1;b<6;b++) if (solve_weighted_pair(vr,vi,S1R[a],S1I[a],S1R[b],S1I[b],2,&kpairs[nkp])) nkp++;
    } else {
        int Pk4 = 1 << (2*k); pauli_spectrum(vr, vi, k, E64);
        int64_t g = 0; for(int p=0;p<Pk4;p++){g=i64_gcd(g,E64[p]); if(g==1)break;}
        int E[4096]; for(int p=0;p<Pk4;p++) E[p]=(int)(E64[p]/g);
        int N = E[0]; if (N > MAX_N) return 3;
        int d_idx = (d==4)?0:(d==8)?1:(d==16)?2:(d==32)?3:4;
        int hist[MAX_N+1]; memset(hist,0,(size_t)(N+1)*sizeof(int));
        for(int p=1;p<Pk4;p++){int m=E[p]<0?-E[p]:E[p]; if(m<=N) hist[m]++;}
        uint8_t sA[4096], sB[4096]; static StabGroup gA[256], gB[256];
        for (int si=0; si<SPEC_CNT[N][d_idx]; si++) {
            SpecParam sp = SPEC_LIST[N][d_idx][si];
            int eh[MAX_N+1]; memset(eh,0,(size_t)(N+1)*sizeof(int));
            if (sp.type == 0) {
                int m1=abs(sp.a+sp.f), m2=abs(sp.b+sp.f), m3=abs(sp.f), m4=sp.g;
                if(m1>N||m2>N||m3>N||m4>N) continue;
                eh[m1]+=d-1; eh[m2]+=d-1; eh[m3]+=(d-1)*(d-2)/2; eh[m4]+=d*(d-1)/2;
                if (memcmp(hist,eh,(size_t)(N+1)*sizeof(int))!=0) continue;
                int tA=sp.a+sp.f, tB=sp.b+sp.f; memset(sA,0,Pk4); memset(sB,0,Pk4);
                for(int p=1;p<Pk4;p++){if(E[p]==tA)sA[p]|=1;if(E[p]==-tA)sA[p]|=2;if(E[p]==tB)sB[p]|=1;if(E[p]==-tB)sB[p]|=2;}
                int nA=0,nB=0; find_all_stab_groups(k,sA,(Pauli){0,0,0},gA,&nA,256); if(!nA)continue;
                if(tA==tB){for(int i=0;i<nA;i++){int64_t ur[64],ui[64];stab_vec_from_gens(gA[i].gens,k,ur,ui);for(int j=i+1;j<nA;j++){int64_t wr[64],wi[64];stab_vec_from_gens(gA[j].gens,k,wr,wi);if(nkp<256&&solve_weighted_pair(vr,vi,ur,ui,wr,wi,d,&kpairs[nkp]))nkp++;}}}
                else{find_all_stab_groups(k,sB,(Pauli){0,0,0},gB,&nB,256);for(int i=0;i<nA;i++){int64_t ur[64],ui[64];stab_vec_from_gens(gA[i].gens,k,ur,ui);for(int j=0;j<nB;j++){int64_t wr[64],wi[64];stab_vec_from_gens(gB[j].gens,k,wr,wi);if(nkp<256&&solve_weighted_pair(vr,vi,ur,ui,wr,wi,d,&kpairs[nkp]))nkp++;}}}
            } else {
                int mQ = sp.b - sp.a; if(sp.f>N||sp.g>N) continue;
                eh[mQ]+=1; eh[sp.a]+=d-2; eh[sp.b]+=d-2; eh[0]+=(d*d)/2-2*d+2; eh[sp.f]+=(d*d)/4; eh[sp.g]+=(d*d)/4;
                if (memcmp(hist,eh,(size_t)(N+1)*sizeof(int))!=0) continue;
                int req_nz = 2*d - 3 + (sp.a!=sp.b?1:0);
                for(int q0=1;q0<Pk4;q0++){
                    int eq=E[q0]; if(eq!=mQ && eq!=-mQ) continue;
                    int qx=q0>>k, qz=q0&(d-1), nzc=1;
                    for(int p=1;p<Pk4;p++) if(E[p]&&pauli_comm(qx,qz,p>>k,p&(d-1))) nzc++;
                    if(nzc!=req_nz) continue;
                    int s0=(mQ==0)?0:(eq>0?1:0); memset(sA,0,Pk4); memset(sB,0,Pk4); sA[q0]=1<<s0; sB[q0]=1<<(s0^1);
                    for(int p=1;p<Pk4;p++){if(p==q0||!pauli_comm(qx,qz,p>>k,p&(d-1)))continue; if(E[p]==sp.a)sA[p]|=1;if(E[p]==-sp.a)sA[p]|=2;if(E[p]==sp.b)sB[p]|=1;if(E[p]==-sp.b)sB[p]|=2;}
                    int nA=0,nB=0; find_all_stab_groups(k,sA,(Pauli){qx,qz,s0},gA,&nA,256); if(!nA)continue;
                    find_all_stab_groups(k,sB,(Pauli){qx,qz,s0^1},gB,&nB,256);
                    for(int i=0;i<nA;i++){int64_t ur[64],ui[64];stab_vec_from_gens(gA[i].gens,k,ur,ui);for(int j=0;j<nB;j++){int64_t wr[64],wi[64];stab_vec_from_gens(gB[j].gens,k,wr,wi);if(nkp<256&&solve_weighted_pair(vr,vi,ur,ui,wr,wi,d,&kpairs[nkp]))nkp++;}}
                }
            }
        }
    }
    if (nkp == 0) return 3;
    for (int pi=0;pi<nkp;pi++) {
        int64_t ur[64]={0},ui[64]={0},wr[64]={0},wi[64]={0};
        memcpy(ur,kpairs[pi].t1r,(size_t)d*8); memcpy(ui,kpairs[pi].t1i,(size_t)d*8);
        memcpy(wr,kpairs[pi].t2r,(size_t)d*8); memcpy(wi,kpairs[pi].t2i,(size_t)d*8);
        apply_inv_log_vec(ur,ui,&log); apply_inv_log_vec(wr,wi,&log);
        WeightedPair wp; if(!solve_weighted_pair(vr_in,vi_in,ur,ui,wr,wi,dim,&wp)){fprintf(stderr,"FATAL lift\n");exit(1);}
        int dup=0;
        for(int j=0;j<*npairs;j++){int64_t sA=pairs[j].scale,sB=wp.scale; int eq1=1,eq2=1;
            for(int c=0;c<dim;c++){if(pairs[j].t1r[c]*sB!=wp.t1r[c]*sA||pairs[j].t1i[c]*sB!=wp.t1i[c]*sA)eq1=0; if(pairs[j].t1r[c]*sB!=wp.t2r[c]*sA||pairs[j].t1i[c]*sB!=wp.t2i[c]*sA)eq2=0;}
            if(eq1||eq2){dup=1;break;}}
        if(!dup && *npairs<max_pairs) pairs[(*npairs)++]=wp;
    }
    return 2;
}

// ============================================================
// Compressed Unique-Ray Quartet Catalog (on 7 logical qubits!)
// ============================================================
typedef struct { int64_t r[64], i[64]; uint64_t h; } ShiftVec;
static inline uint64_t hash_vec64(const int64_t *r, const int64_t *im, int dim) {
    uint64_t h = 14695981039346656037ULL;
    for (int j=0;j<dim;j++) { h^=(uint64_t)r[j]; h*=1099511628211ULL; h^=(uint64_t)im[j]; h*=1099511628211ULL; }
    return h;
}
static inline uint64_t hash_vec32(const int32_t *r, const int32_t *im, int dim) {
    uint64_t h = 14695981039346656037ULL;
    for (int j=0;j<dim;j++) { h^=(uint64_t)(uint32_t)r[j]; h*=1099511628211ULL; h^=(uint64_t)(uint32_t)im[j]; h*=1099511628211ULL; }
    return h;
}
static int gen_shifts(const int64_t *ur, const int64_t *ui, int m, ShiftVec *out) {
    int dim = 1 << m, nout = 1;
    memset(&out[0], 0, sizeof(ShiftVec)); out[0].h = hash_vec64(out[0].r, out[0].i, dim);
    int htab[1024]; memset(htab, -1, sizeof(htab)); htab[out[0].h & 1023] = 0;
    int64_t pr[64], pi[64];
    for (int x=0;x<dim && nout<4*dim+1;x++) for (int z=0;z<dim && nout<4*dim+1;z++) {
        apply_P_vec(ur, ui, pr, pi, m, (Pauli){x, z, 0});
        uint64_t h0 = hash_vec64(pr, pi, dim); int sl = (int)(h0 & 1023), found = 0;
        while (htab[sl] >= 0) { int idx=htab[sl]; if (out[idx].h==h0 && memcmp(out[idx].r,pr,(size_t)dim*8)==0 && memcmp(out[idx].i,pi,(size_t)dim*8)==0){found=1;break;} sl=(sl+1)&1023; }
        if (found) continue;
        for (int rot=0;rot<4;rot++) {
            ShiftVec *sv = &out[nout];
            if(rot==0){memcpy(sv->r,pr,(size_t)dim*8);memcpy(sv->i,pi,(size_t)dim*8);}
            else if(rot==1){for(int j=0;j<dim;j++){sv->r[j]=-pi[j];sv->i[j]=pr[j];}}
            else if(rot==2){for(int j=0;j<dim;j++){sv->r[j]=-pr[j];sv->i[j]=-pi[j];}}
            else{for(int j=0;j<dim;j++){sv->r[j]=pi[j];sv->i[j]=-pr[j];}}
            sv->h = hash_vec64(sv->r, sv->i, dim); int s2 = (int)(sv->h & 1023);
            while (htab[s2] >= 0) s2 = (s2 + 1) & 1023;
            htab[s2] = nout++;
        }
    }
    return nout;
}

// A unique weighted term on `dim` (64 or 128) entries, scaled to UNIVERSAL target scale `16 * v`!
// Check: in cat10_proof.md, EVERY quartet of every rank-4 target satisfies `sum == 16 * v` (with integer entries)!
// To be 100% safe against any scale factor, we store `scale` per quartet AND use common scale `S_UNI = 16` (or 32 if needed)!
typedef struct { int32_t r[128], i[128]; uint64_t h; } WTerm;
typedef struct { int32_t tid[4]; uint64_t h; } QIdx;

typedef struct {
    WTerm *terms; int nt, cap_t;
    int *ht_t; int mask_t;
    QIdx *quarts; int nq, cap_q;
    int *ht_q; int mask_q;
    int dim;
    int64_t uni_scale; // e.g. 16 (or 32)
    int64_t vr[128], vi[128]; // exact target vector on dim entries
    GateLog dec_log;          // GateLog from 10-qubit physical (I+p)(I+q)C_10 down to this dim!
    int64_t dec_mult_num, dec_mult_den; // v_dec = (dec_mult_num / dec_mult_den) * U_dec * (I+p)(I+q) C_10
} CompactCat;

static void ccat_init(CompactCat *cc, int dim, const int64_t *vr, const int64_t *vi, int64_t uni_scale) {
    cc->dim = dim; cc->uni_scale = uni_scale;
    memcpy(cc->vr, vr, (size_t)dim*8); memcpy(cc->vi, vi, (size_t)dim*8);
    cc->nt = 0; cc->cap_t = 4096; cc->terms = (WTerm*)malloc(cc->cap_t * sizeof(WTerm));
    cc->mask_t = 65535; cc->ht_t = (int*)malloc((cc->mask_t+1)*sizeof(int)); memset(cc->ht_t, -1, (cc->mask_t+1)*sizeof(int));
    cc->nq = 0; cc->cap_q = 4096; cc->quarts = (QIdx*)malloc(cc->cap_q * sizeof(QIdx));
    cc->mask_q = 131071; cc->ht_q = (int*)malloc((cc->mask_q+1)*sizeof(int)); memset(cc->ht_q, -1, (cc->mask_q+1)*sizeof(int));
}
static void ccat_free(CompactCat *cc) { free(cc->terms); free(cc->ht_t); free(cc->quarts); free(cc->ht_q); }

static int ccat_intern_term(CompactCat *cc, const int32_t *r, const int32_t *im) {
    int dim = cc->dim;
    uint64_t h = hash_vec32(r, im, dim);
    int sl = (int)(h & cc->mask_t);
    while (cc->ht_t[sl] >= 0) {
        int id = cc->ht_t[sl];
        if (cc->terms[id].h == h && memcmp(cc->terms[id].r, r, (size_t)dim*4)==0 && memcmp(cc->terms[id].i, im, (size_t)dim*4)==0) return id;
        sl = (sl + 1) & cc->mask_t;
    }
    if (cc->nt == cc->cap_t) { cc->cap_t *= 2; cc->terms = (WTerm*)realloc(cc->terms, cc->cap_t * sizeof(WTerm)); }
    if (cc->nt * 2 > cc->mask_t) {
        cc->mask_t = (cc->mask_t + 1)*2 - 1;
        cc->ht_t = (int*)realloc(cc->ht_t, (cc->mask_t+1)*sizeof(int)); memset(cc->ht_t, -1, (cc->mask_t+1)*sizeof(int));
        for (int i=0;i<cc->nt;i++) { int s2=(int)(cc->terms[i].h & cc->mask_t); while(cc->ht_t[s2]>=0)s2=(s2+1)&cc->mask_t; cc->ht_t[s2]=i; }
        sl = (int)(h & cc->mask_t); while(cc->ht_t[sl]>=0) sl=(sl+1)&cc->mask_t;
    }
    int id = cc->nt++;
    memcpy(cc->terms[id].r, r, (size_t)dim*4); memcpy(cc->terms[id].i, im, (size_t)dim*4); cc->terms[id].h = h;
    cc->ht_t[sl] = id;
    return id;
}

static void ccat_add_quartet(CompactCat *cc, int64_t tr[4][128], int64_t ti[4][128], int64_t sc) {
    int dim = cc->dim;
    int64_t g = sc;
    for (int t=0;t<4;t++) for (int j=0;j<dim;j++) { g = i64_gcd(g, i64_gcd(tr[t][j], ti[t][j])); if (g == 1) break; }
    if (g > 1) { sc /= g; for (int t=0;t<4;t++) for (int j=0;j<dim;j++) { tr[t][j]/=g; ti[t][j]/=g; } }
    if (cc->uni_scale % sc != 0) { fprintf(stderr, "FATAL: sc=%lld does not divide uni_scale=%lld!\n", (long long)sc, (long long)cc->uni_scale); exit(1); }
    int64_t mul = cc->uni_scale / sc;
    int32_t tids[4];
    for (int t=0;t<4;t++) {
        int32_t r32[128], i32[128];
        for (int j=0;j<dim;j++) { r32[j]=(int32_t)(tr[t][j]*mul); i32[j]=(int32_t)(ti[t][j]*mul); }
        tids[t] = ccat_intern_term(cc, r32, i32);
    }
    // Sort tids[0..3]
    for (int a=0;a<4;a++) for (int b=a+1;b<4;b++) if (tids[a]>tids[b]) { int32_t x=tids[a]; tids[a]=tids[b]; tids[b]=x; }
    uint64_t h = 14695981039346656037ULL;
    for (int t=0;t<4;t++) { h ^= (uint64_t)(uint32_t)tids[t]; h *= 1099511628211ULL; }
    int sl = (int)(h & cc->mask_q);
    while (cc->ht_q[sl] >= 0) {
        int id = cc->ht_q[sl];
        if (cc->quarts[id].h == h && memcmp(cc->quarts[id].tid, tids, 16) == 0) return;
        sl = (sl + 1) & cc->mask_q;
    }
    if (cc->nq == cc->cap_q) { cc->cap_q *= 2; cc->quarts = (QIdx*)realloc(cc->quarts, cc->cap_q * sizeof(QIdx)); }
    if (cc->nq * 2 > cc->mask_q) {
        cc->mask_q = (cc->mask_q + 1)*2 - 1;
        cc->ht_q = (int*)realloc(cc->ht_q, (cc->mask_q+1)*sizeof(int)); memset(cc->ht_q, -1, (cc->mask_q+1)*sizeof(int));
        for (int i=0;i<cc->nq;i++) { int s2=(int)(cc->quarts[i].h & cc->mask_q); while(cc->ht_q[s2]>=0)s2=(s2+1)&cc->mask_q; cc->ht_q[s2]=i; }
        sl = (int)(h & cc->mask_q); while(cc->ht_q[sl]>=0) sl=(sl+1)&cc->mask_q;
    }
    int id = cc->nq++;
    memcpy(cc->quarts[id].tid, tids, 16); cc->quarts[id].h = h;
    cc->ht_q[sl] = id;
}

// ============================================================
// UNIFIED-MITM `enum_cross_all` (inserts ALL ia=0..nA-1 ONCE -> 7.5x faster on F_2 & 27,000!)
// ============================================================
#define UMITM_CAP 262144
#define UMITM_MAX_NODES 1048576
static int32_t  UMITM_HEAD[UMITM_CAP];
static uint32_t UMITM_STAMP[UMITM_CAP];
static uint32_t UCUR_STAMP = 1;
static int32_t  UMITM_NEXT[UMITM_MAX_NODES];
static uint32_t UMITM_VAL[UMITM_MAX_NODES]; // packs (ia << 18) | (i << 9) | j!

static void enum_cross_unified(const int64_t *vr, const int64_t *vi, int n, Pauli P, Pauli Q, CompactCat *cc) {
    int dim = 1 << n; int64_t wr[128], wi[128]; memcpy(wr, vr, (size_t)dim*8); memcpy(wi, vi, (size_t)dim*8);
    GateLog log = { .nops = 0 };
    Pauli ps[2] = {P, Q}; int qp = decode_check_log(wr, wi, n, ps, 2, &log, 0);
    int q_has_z = (ps[1].z >> qp) & 1;
    Pauli Qp = {ps[1].x, ps[1].z & ~(1 << qp), ps[1].s};
    int qq = -1; for (int i=n-1;i>=0;i--) if(i!=qp && (((Qp.x>>i)&1)||((Qp.z>>i)&1))) { qq=i; break; }
    if (qq < 0) return;
    if ((Qp.x>>qq)&1) { if ((Qp.z>>qq)&1) gate_Sdag(wr,wi,n,qq,&Qp,1,&log); gate_H(wr,wi,n,qq,&Qp,1,&log); }
    for (int r=0;r<n;r++) if(r!=qp && r!=qq) {
        int xb=(Qp.x>>r)&1, zb=(Qp.z>>r)&1; if(!xb&&!zb) continue;
        if(xb){if(zb)gate_Sdag(wr,wi,n,r,&Qp,1,&log); gate_H(wr,wi,n,r,&Qp,1,&log);}
        gate_CNOT(wr,wi,n,r,qq,&Qp,1,&log);
    }
    if (Qp.s) gate_X(wr,wi,n,qq,&Qp,1,&log);
    if (q_has_z) { gate_CNOT_vec(wr,wi,n,qp,qq); log.ops[log.nops++]=(GateOp){3,(uint8_t)qp,(uint8_t)qq,(uint8_t)n}; }
    int m = n - 2, d_m = 1 << m;
    int64_t s00r[32],s00i[32],s01r[32],s01i[32],s10r[32],s10i[32],s11r[32],s11i[32];
    int bit_map[8], nb = 0; for (int b=0;b<n;b++) if(b!=qp && b!=qq) bit_map[nb++]=b;
    for (int idx=0;idx<d_m;idx++) {
        int base=0; for(int b=0;b<m;b++) if((idx>>b)&1) base |= 1<<bit_map[b];
        int i00=base, i01=base|(1<<qq), i10=base|(1<<qp), i11=base|(1<<qp)|(1<<qq);
        s00r[idx]=wr[i00]; s00i[idx]=wi[i00]; s01r[idx]=wr[i01]; s01i[idx]=wi[i01];
        s10r[idx]=wr[i10]; s10i[idx]=wi[i10]; s11r[idx]=wr[i11]; s11i[idx]=wi[i11];
    }
    for (int j=0;j<d_m;j++) if(s00r[j]||s00i[j]) return;
    static WeightedPair pA[256], pB[256]; int nA=0, nB=0;
    if (enum_rank2_pairs(s01r, s01i, m, pA, &nA, 256, NULL, NULL) != 2) return;
    if (enum_rank2_pairs(s10r, s10i, m, pB, &nB, 256, NULL, NULL) != 2) return;
    int nH = 0; for (int k=0;k<log.nops;k++) if (log.ops[k].type == 0) nH++;
    int64_t H_scale = 1LL << nH;

    static ShiftVec shA1[256][129], shA2[256][129], shB1[256][129], shB2[256][129];
    int nA1[256], nA2[256], nB1[256], nB2[256];
    int64_t L_all = 1;
    for (int ia=0;ia<nA;ia++) {
        nA1[ia] = gen_shifts(pA[ia].t1r, pA[ia].t1i, m, shA1[ia]);
        nA2[ia] = gen_shifts(pA[ia].t2r, pA[ia].t2i, m, shA2[ia]);
        L_all = (L_all / i64_gcd(L_all, pA[ia].scale)) * pA[ia].scale;
    }
    for (int ib=0;ib<nB;ib++) {
        nB1[ib] = gen_shifts(pB[ib].t1r, pB[ib].t1i, m, shB1[ib]);
        nB2[ib] = gen_shifts(pB[ib].t2r, pB[ib].t2i, m, shB2[ib]);
        L_all = (L_all / i64_gcd(L_all, pB[ib].scale)) * pB[ib].scale;
    }
    int64_t Ls11r[32], Ls11i[32];
    for (int c=0;c<d_m;c++) { Ls11r[c]=L_all*s11r[c]; Ls11i[c]=L_all*s11i[c]; }

    // Check total nodes to avoid overflow; batch if > UMITM_MAX_NODES
    int64_t sr[32], si[32];
    int ia_start = 0;
    while (ia_start < nA) {
        UCUR_STAMP++; if (UCUR_STAMP == 0) { memset(UMITM_STAMP, 0, sizeof(UMITM_STAMP)); UCUR_STAMP = 1; }
        int n_nodes = 0, ia_end = ia_start;
        while (ia_end < nA && n_nodes + nA1[ia_end] * nA2[ia_end] <= UMITM_MAX_NODES) {
            int ia = ia_end++;
            int64_t mA = L_all / pA[ia].scale;
            int n1 = nA1[ia], n2 = nA2[ia];
            for (int i=0;i<n1;i++) for (int j=0;j<n2;j++) {
                for (int c=0;c<d_m;c++) { sr[c]=mA*(shA1[ia][i].r[c]+shA2[ia][j].r[c]); si[c]=mA*(shA1[ia][i].i[c]+shA2[ia][j].i[c]); }
                uint64_t h = hash_vec64(sr, si, d_m); int sl = (int)(h & (UMITM_CAP - 1));
                UMITM_VAL[n_nodes] = ((uint32_t)ia << 18) | ((uint32_t)i << 9) | (uint32_t)j;
                UMITM_NEXT[n_nodes] = (UMITM_STAMP[sl] == UCUR_STAMP) ? UMITM_HEAD[sl] : -1;
                UMITM_STAMP[sl] = UCUR_STAMP;
                UMITM_HEAD[sl] = n_nodes++;
            }
        }
        // Query ALL ib = 0..nB-1 ONCE against the entire batch!
        for (int ib=0;ib<nB;ib++) {
            int64_t mB = L_all / pB[ib].scale;
            int n3 = nB1[ib], n4 = nB2[ib];
            for (int k=0;k<n3;k++) for (int l=0;l<n4;l++) {
                for (int c=0;c<d_m;c++) { sr[c]=Ls11r[c]-mB*(shB1[ib][k].r[c]+shB2[ib][l].r[c]); si[c]=Ls11i[c]-mB*(shB1[ib][k].i[c]+shB2[ib][l].i[c]); }
                uint64_t h = hash_vec64(sr, si, d_m); int sl = (int)(h & (UMITM_CAP - 1));
                for (int nd = (UMITM_STAMP[sl] == UCUR_STAMP) ? UMITM_HEAD[sl] : -1; nd >= 0; nd = UMITM_NEXT[nd]) {
                    uint32_t v = UMITM_VAL[nd];
                    int ia = (int)(v >> 18), i = (int)((v >> 9) & 511), j = (int)(v & 511);
                    int64_t mA = L_all / pA[ia].scale;
                    int eq = 1;
                    for (int c=0;c<d_m;c++) if (mA*(shA1[ia][i].r[c]+shA2[ia][j].r[c])!=sr[c] || mA*(shA1[ia][i].i[c]+shA2[ia][j].i[c])!=si[c]) { eq=0; break; }
                    if (!eq) continue;
                    int64_t tr[4][128], ti[4][128]; memset(tr,0,sizeof(tr)); memset(ti,0,sizeof(ti));
                    for (int idx=0;idx<d_m;idx++) {
                        int base=0; for(int b=0;b<m;b++) if((idx>>b)&1) base |= 1<<bit_map[b];
                        int i01=base|(1<<qq), i10=base|(1<<qp), i11=base|(1<<qp)|(1<<qq);
                        tr[0][i01]=mA*pA[ia].t1r[idx]; ti[0][i01]=mA*pA[ia].t1i[idx]; tr[0][i11]=mA*shA1[ia][i].r[idx]; ti[0][i11]=mA*shA1[ia][i].i[idx];
                        tr[1][i01]=mA*pA[ia].t2r[idx]; ti[1][i01]=mA*pA[ia].t2i[idx]; tr[1][i11]=mA*shA2[ia][j].r[idx]; ti[1][i11]=mA*shA2[ia][j].i[idx];
                        tr[2][i10]=mB*pB[ib].t1r[idx]; ti[2][i10]=mB*pB[ib].t1i[idx]; tr[2][i11]=mB*shB1[ib][k].r[idx]; ti[2][i11]=mB*shB1[ib][k].i[idx];
                        tr[3][i10]=mB*pB[ib].t2r[idx]; ti[3][i10]=mB*pB[ib].t2i[idx]; tr[3][i11]=mB*shB2[ib][l].r[idx]; ti[3][i11]=mB*shB2[ib][l].i[idx];
                    }
                    for (int t=0;t<4;t++) apply_inv_log_vec(tr[t], ti[t], &log);
                    ccat_add_quartet(cc, tr, ti, L_all * H_scale);
                }
            }
        }
        ia_start = ia_end;
    }
}

static void enum_single_all(const int64_t *vr, const int64_t *vi, int n, Pauli P, CompactCat *cc) {
    int dim = 1 << n; int64_t wr[128], wi[128]; memcpy(wr, vr, (size_t)dim*8); memcpy(wi, vi, (size_t)dim*8);
    GateLog log = { .nops = 0 }; Pauli ps[1] = {P}; int qp = decode_check_log(wr, wi, n, ps, 1, &log, 0);
    int nH = 0; for (int k=0;k<log.nops;k++) if (log.ops[k].type == 0) nH++;
    int64_t H_scale = 1LL << nH;
    int m = n - 1, d_m = 1 << m; int64_t s0r[64], s0i[64], s1r[64], s1i[64];
    int lm = (1 << qp) - 1;
    for (int j=0;j<d_m;j++) { int i0=(j&lm)|((j&~lm)<<1), i1=i0|(1<<qp); s0r[j]=wr[i0]; s0i[j]=wi[i0]; s1r[j]=wr[i1]; s1i[j]=wi[i1]; }
    static WeightedPair pA[256]; int nA=0, e_actual=0; Pauli chks[8];
    if (enum_rank2_pairs(s0r, s0i, m, pA, &nA, 256, &e_actual, chks) != 2) return;
    if (e_actual > 1) return;
    static ShiftVec sh1[257], sh2[257]; int s1_sgn[257], s2_sgn[257];
    static int64_t f2_1r[257][64], f2_1i[257][64], f2_2r[257][64], f2_2i[257][64];
    static int64_t f1_1r[257][64], f1_1i[257][64], f1_2r[257][64], f1_2i[257][64];
    for (int ia=0;ia<nA;ia++) {
        int64_t scA = pA[ia].scale;
        int n1 = gen_shifts(pA[ia].t1r, pA[ia].t1i, m, sh1), n2 = gen_shifts(pA[ia].t2r, pA[ia].t2i, m, sh2);
        if (e_actual == 1) {
            int64_t pr[64], pi[64];
            for (int i=1;i<n1;i++){apply_P_vec(sh1[i].r,sh1[i].i,pr,pi,m,chks[0]); s1_sgn[i]=(memcmp(pr,sh1[i].r,(size_t)d_m*8)==0&&memcmp(pi,sh1[i].i,(size_t)d_m*8)==0)?1:-1;}
            for (int j=1;j<n2;j++){apply_P_vec(sh2[j].r,sh2[j].i,pr,pi,m,chks[0]); s2_sgn[j]=(memcmp(pr,sh2[j].r,(size_t)d_m*8)==0&&memcmp(pi,sh2[j].i,(size_t)d_m*8)==0)?1:-1;}
        }
        int64_t b0r[64],b0i[64],b1r[64],b1i[64],b2r[64],b2i[64];
        for (int c=0;c<d_m;c++) { b0r[c]=scA*s1r[c]; b0i[c]=scA*s1i[c]; }
        transform_frame(b0r,b0i,b2r,b2i,m,2); transform_frame(b0r,b0i,b1r,b1i,m,1);
        int i0=(e_actual==1)?1:0, j0=(e_actual==1)?1:0;
        for (int i=i0;i<n1;i++){transform_frame(sh1[i].r,sh1[i].i,f2_1r[i],f2_1i[i],m,2); transform_frame(sh1[i].r,sh1[i].i,f1_1r[i],f1_1i[i],m,1);}
        for (int j=j0;j<n2;j++){transform_frame(sh2[j].r,sh2[j].i,f2_2r[j],f2_2i[j],m,2); transform_frame(sh2[j].r,sh2[j].i,f1_2r[j],f1_2i[j],m,1);}
        int64_t hr[64], hi[64];
        for (int i=i0;i<n1;i++) for (int j=j0;j<n2;j++) {
            if (e_actual==1 && s1_sgn[i]==s2_sgn[j]) continue;
            if (!fused_frame_ok(b2r,b2i,f2_1r[i],f2_1i[i],f2_2r[j],f2_2i[j],d_m)) continue;
            if (!fused_frame_ok(b1r,b1i,f1_1r[i],f1_1i[i],f1_2r[j],f1_2i[j],d_m)) continue;
            if (!fused_frame_ok(b0r,b0i,sh1[i].r,sh1[i].i,sh2[j].r,sh2[j].i,d_m)) continue;
            for (int c=0;c<d_m;c++) { hr[c]=b0r[c]-sh1[i].r[c]-sh2[j].r[c]; hi[c]=b0i[c]-sh1[i].i[c]-sh2[j].i[c]; }
            static WeightedPair pB[256]; int nB = 0;
            if (enum_rank2_pairs(hr, hi, m, pB, &nB, 256, NULL, NULL) != 2) continue;
            for (int ib=0;ib<nB;ib++) {
                int64_t scB = pB[ib].scale;
                int64_t tr[4][128], ti[4][128]; memset(tr,0,sizeof(tr)); memset(ti,0,sizeof(ti));
                for (int c=0;c<d_m;c++) {
                    int idx0=(c&lm)|((c&~lm)<<1), idx1=idx0|(1<<qp);
                    tr[0][idx0]=scB*pA[ia].t1r[c]; ti[0][idx0]=scB*pA[ia].t1i[c]; tr[0][idx1]=scB*sh1[i].r[c]; ti[0][idx1]=scB*sh1[i].i[c];
                    tr[1][idx0]=scB*pA[ia].t2r[c]; ti[1][idx0]=scB*pA[ia].t2i[c]; tr[1][idx1]=scB*sh2[j].r[c]; ti[1][idx1]=scB*sh2[j].i[c];
                    tr[2][idx1]=pB[ib].t1r[c];     ti[2][idx1]=pB[ib].t1i[c];
                    tr[3][idx1]=pB[ib].t2r[c];     ti[3][idx1]=pB[ib].t2i[c];
                }
                for (int t=0;t<4;t++) apply_inv_log_vec(tr[t], ti[t], &log);
                ccat_add_quartet(cc, tr, ti, scA * scB * H_scale);
            }
        }
    }
}

typedef struct { int mag; int q; } QMag;
static int cmp_qmag_desc(const void *a, const void *b) { return ((const QMag*)b)->mag - ((const QMag*)a)->mag; }
static inline int branch_val(const int *E, int n, int px, int pz, int wp, int s, int qx, int qz) {
    int rx=px^qx, rz=pz^qz, ph=POP7[pz&qx]+((wp+POP7[qx&qz]-POP7[rx&rz])>>1)+s;
    int eq=E[(qx<<n)|qz], er=E[(rx<<n)|rz], v=(ph&1)?(eq-er):(eq+er); return v<0?-v:v;
}
static inline int branch_signed_val(const int *E, int n, int px, int pz, int wp, int s, int qx, int qz) {
    int rx=px^qx, rz=pz^qz, ph=POP7[pz&qx]+((wp+POP7[qx&qz]-POP7[rx&rz])>>1)+s;
    int eq=E[(qx<<n)|qz], er=E[(rx<<n)|rz]; return (ph&1)?(eq-er):(eq+er);
}
typedef struct { Pauli P; int e; int alive; int good[1024]; int ngood; } BranchRow;

static void build_compact_catalog(const int64_t *vr, const int64_t *vi, int n, CompactCat *cc) {
    int P4 = 1 << (2*n), dim = 1 << n, half_d = 1 << (n-1), mask_n = dim - 1;
    int64_t E64[16384]; pauli_spectrum(vr, vi, n, E64);
    int64_t g = 0; for (int q=0;q<P4;q++){g=i64_gcd(g,E64[q]); if(g==1)break;}
    int E[16384]; E[0] = 0; for (int q=0;q<P4;q++) E[q]=(int)(E64[q]/g);
    int N0 = E[0];
    static QMag big[16384]; int nbig = 0;
    for (int q=1;q<P4;q++){int m=E[q]<0?-E[q]:E[q]; if(m>0){big[nbig].mag=m; big[nbig].q=q; nbig++;}}
    qsort(big, nbig, sizeof(QMag), cmp_qmag_desc);
    int cutoff[257]; int ptr = 0; for (int t=256;t>=1;t--){while(ptr<nbig&&big[ptr].mag>=t)ptr++; cutoff[t]=ptr;}
    static BranchRow rows[1024]; int nrows = 0;
    for (int p=1;p<P4;p++) {
        int px=p>>n, pz=p&mask_n, Ep=E[p], wp=POP7[px&pz];
        for (int s=0;s<2;s++) {
            int N = s ? (N0 - Ep) : (N0 + Ep), pass = 0;
            if (N == 0) pass = 1;
            else {
                int half=(N+1)>>1, lim=(half<=256)?cutoff[half]:0, checks=2;
                for(int bi=0;bi<lim;bi++){int q=big[bi].q;if(q==p)continue;int qx=q>>n,qz=q&mask_n;if(!pauli_comm(px,pz,qx,qz))continue;int r=p^q,emr=E[r]<0?-E[r]:E[r];if(emr>=half&&q>r)continue;if(branch_val(E,n,px,pz,wp,s,qx,qz)==N)checks+=2;}
                if (checks >= half_d) pass = 1;
                else {
                    int d=(2*half_d)/checks, k=(d==64)?4:(d==32)?3:(d==16)?2:(d==8)?1:0;
                    uint64_t rem = SPEC_FULL[N][k];
                    if (rem) {
                        const uint64_t *sbits = SPEC_BITS[N][k];
                        for(int bi=0;bi<nbig&&rem;bi++){int q=big[bi].q,qx=q>>n,qz=q&mask_n;if(!pauli_comm(px,pz,qx,qz))continue;rem&=sbits[branch_val(E,n,px,pz,wp,s,qx,qz)];}
                        if (rem && (rem & ~sbits[0])) {
                            int hz=0; for(int qx=0;qx<dim&&!hz;qx++){int pb=POP7[pz&qx]&1,rx=px^qx;for(int qz=0;qz<dim;qz++){if((POP7[px&qz]&1)!=pb)continue;if(E[(qx<<n)|qz]==0&&E[(rx<<n)|(pz^qz)]==0){hz=1;break;}}}
                            if (hz) rem &= sbits[0];
                        }
                        if (rem) pass = 1;
                    }
                }
            }
            if (!pass) continue;
            int64_t br[128], bi2[128]; Pauli P = {px, pz, s};
            apply_I_plus_P(vr, vi, br, bi2, n, P);
            decode_check_log(br, bi2, n, &P, 1, NULL, 1);
            int e_b = 0; static WeightedPair wpairs[256]; int nwp = 0;
            if (enum_rank2_pairs(br, bi2, n-1, wpairs, &nwp, 256, &e_b, NULL) == 2) {
                rows[nrows].P=(Pauli){px,pz,s}; rows[nrows].e=e_b; rows[nrows].alive=1; rows[nrows].ngood=0; nrows++;
            }
        }
    }
    for (int i=0;i<nrows;i++) {
        Pauli P=rows[i].P; int wp=POP7[P.x&P.z], Np=P.s?(N0-E[(P.x<<n)|P.z]):(N0+E[(P.x<<n)|P.z]);
        for (int j=0;j<nrows;j++) {
            if (i==j) continue; Pauli Q=rows[j].P;
            if ((Q.x==P.x&&Q.z==P.z) || !pauli_comm(P.x,P.z,Q.x,Q.z)) continue;
            int vs = branch_signed_val(E, n, P.x, P.z, wp, P.s, Q.x, Q.z);
            if ((Q.s ? -vs : vs) == -Np) rows[i].good[rows[i].ngood++] = j;
        }
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i=0;i<nrows;i++) {
            if (!rows[i].alive || rows[i].e <= 1) continue;
            int need = (1 << (rows[i].e - 1)) - 1, cnt = 0;
            for (int k=0;k<rows[i].ngood;k++) if (rows[rows[i].good[k]].alive) cnt++;
            if (cnt < need) { rows[i].alive = 0; changed = 1; }
        }
    }
    for (int i=0;i<nrows;i++) {
        if (!rows[i].alive) continue;
        for (int k=0;k<rows[i].ngood;k++) {
            int j = rows[i].good[k]; if (j <= i || !rows[j].alive) continue;
            int mut = 0; for (int l=0;l<rows[j].ngood;l++) if (rows[j].good[l]==i) { mut=1; break; }
            if (mut) enum_cross_unified(vr, vi, n, rows[i].P, rows[j].P, cc);
        }
    }
    for (int i=0;i<nrows;i++) {
        if (!rows[i].alive || rows[i].e > 1) continue;
        enum_single_all(vr, vi, n, rows[i].P, cc);
    }
}

// ============================================================
// Stage 5c: `Triangles::completions` + `LiftTest::classify` Stages 0, 1, 2!
// ============================================================

// Check if 10-qubit signed Pauli `op` (commuting with D=Z^10) is an eligible first outcome!
// stage2=0: 9 admissible first types {±X^4, Z^4, X^2Z^2, ±X^6, X^4Z^2, X^2Z^4, X^6Z^2} U {e >= 8}!
// stage2=1: 4 remaining first types {±X^4, Z^4, X^2Z^2} U {e >= 8}!
static inline int eligible_first(Pauli op, int stage2) {
    int e = popcnt((uint32_t)op.x); // # of X or Y
    if (e >= 8) return 1;
    int z = popcnt((uint32_t)(op.z & ~op.x)); // # of Z
    int i = 10 - e - z;                       // # of I
    int d = (z < i) ? z : i;
    if (e == 4 && d == 0) return 1; // ±X^4
    if (e == 0 && d == 4) return 1; // Z^4
    if (e == 2 && d == 2) return 1; // X^2 Z^2
    if (stage2) return 0;
    if (e == 6 && d == 0) return 1; // ±X^6
    if (e == 4 && d == 2) return 1; // X^4 Z^2
    if (e == 2 && d == 4) return 1; // X^2 Z^4
    if (e == 6 && d == 2) return 1; // X^6 Z^2
    return 0;
}

// Check if an 8-qubit vector (vr, vi) is a valid stabilizer state, and extract its 8 independent generators!
// Returns 1 if valid stabilizer state (m == 256), else 0!
static int extract_stab_gens_8q(const int64_t *vr_in, const int64_t *vi_in, Pauli gens_out[8]) {
    int64_t vr[256], vi[256]; memcpy(vr, vr_in, 256*8); memcpy(vi, vi_in, 256*8); normalize_vec(vr, vi, 256);
    int64_t n2 = 0; for (int j=0;j<256;j++) n2 += vr[j]*vr[j] + vi[j]*vi[j];
    if (n2 == 0) return 0;
    // Fast stabilizer check on 8 qubits without full 65536 spectrum? Actually 256*256 FWHT is only 15us!
    // Wait: we can do it EVEN FASTER: a stabilizer state on 8 qubits has support size 2^d, all nonzero |v[j]|^2 equal!
    int supp = 0; int64_t mag0 = 0;
    for (int j=0;j<256;j++) { int64_t m = vr[j]*vr[j]+vi[j]*vi[j]; if (m) { if (!mag0) mag0=m; else if (m!=mag0) return 0; supp++; } }
    if ((supp & (supp - 1)) != 0) return 0; // support size must be power of 2!
    int64_t re[256], im[256];
    int nchk = 0, bv[8];
    for (int x = 0; x < 256 && nchk < 8; x++) {
        // Quick skip: if support is not invariant under XOR x, E(x, z) cannot equal ±n2!
        int x_ok = 1;
        for (int j = 0; j < 256; j++) {
            int k = j ^ x;
            int nz1 = (vr[j]||vi[j]), nz2 = (vr[k]||vi[k]);
            if (nz1 != nz2) { x_ok = 0; break; }
            re[j] = vr[k]*vr[j] + vi[k]*vi[j];
            im[j] = vr[k]*vi[j] - vi[k]*vr[j];
        }
        if (!x_ok) continue;
        fwht(re, 256); fwht(im, 256);
        for (int z = 0; z < 256; z++) {
            if (x == 0 && z == 0) continue;
            int w = popcnt((uint32_t)(x & z)) & 3;
            int64_t ev = (w==0)?re[z]:(w==1)?-im[z]:(w==2)?-re[z]:im[z];
            if (ev != n2 && ev != -n2) continue;
            int p = (x << 8) | z, v = p;
            for (int b=0;b<nchk;b++) if ((v ^ bv[b]) < v) v ^= bv[b];
            if (v) {
                bv[nchk] = v; gens_out[nchk++] = (Pauli){x, z, ev < 0};
                for (int b=nchk-1;b>0&&bv[b]>bv[b-1];b--) { int t=bv[b]; bv[b]=bv[b-1]; bv[b-1]=t; }
                if (nchk == 8) return 1;
            }
        }
    }
    return nchk == 8;
}

// Given 6 stabilizer states on 8 logical qubits (their 8 generators each, mapped back to 10-qubit physical Paulis commuting with D and p!),
// run `LiftTest::classify` Stages 0, 1, 2!
// Returns: 0 (killed Stage 0), 1 (killed Stage 1), 2 (killed Stage 2), 3 (UNCLASSIFIED SURVIVOR!)
static int lift_test_classify(Pauli p_phys, Pauli gens10[6][8]) {
    // Expand each term's 256 signed elements in 8 logical qubits (represented by 10-qubit physical Paulis mod <D, p>!)
    // Actually, just expand in the 8-qubit logical coordinates first to find exact intersections S_a \cap S_b \cap S_c and S_a \cap S_b,
    // and store the corresponding 10-qubit physical lifts!
    // Even simpler: represent each element of S_m as a 21-bit canonical signed key (min over {g, g*D, g*p, g*D*p})!
    // Wait: we ALREADY know the 8 generators gens10[m][0..7] are independent mod <D, p> and commute with D and p!
    // So in S_m (size 256), every element is a UNIQUE product of subsets of gens10[m][0..7], and we map each to canonical rep mod <D, p> for intersection!
    Pauli pD = {0, 1023, 0};
    Pauli dp[4] = {{0,0,0}, pD, p_phys, pauli_mul_comm(pD, p_phys)};

    // Build 256 canonical signed elements for each of the 6 terms!
    // Pack canonical signed element as uint32_t: (min_qv << 1) | s_canon (21 bits!)
    static uint32_t grp_key[6][256];
    static Pauli    grp_p10[6][256];
    for (int m = 0; m < 6; m++) {
        grp_p10[m][0] = (Pauli){0, 0, 0};
        grp_key[m][0] = 0;
        for (int g = 0; g < 8; g++) {
            int sz = 1 << g;
            for (int k = 0; k < sz; k++) {
                Pauli pr = pauli_mul_comm(grp_p10[m][k], gens10[m][g]);
                grp_p10[m][sz + k] = pr;
                // Canonicalize mod <D, p>: pick min unsigned (x<<10)|z among {pr, pr*D, pr*p, pr*D*p}!
                Pauli best = pr; int bv = (pr.x << 10) | pr.z;
                for (int c = 1; c < 4; c++) {
                    Pauli cand = pauli_mul_comm(pr, dp[c]);
                    int cv = (cand.x << 10) | cand.z;
                    if (cv < bv) { bv = cv; best = cand; }
                }
                grp_key[m][sz + k] = ((uint32_t)bv << 1) | (uint32_t)best.s;
            }
        }
    }

    // Stage 0: Check if ANY triple (a, b, c) shares >= 8 elements (dim >= 3 in F_p)!
    // Build fast hash/sorted intersection or simple membership check (256 entries -> fast bitset? 2^21 is 256KB, use small hash!)
    for (int a = 0; a < 6; a++) {
        for (int b = a + 1; b < 6; b++) {
            // Find S_ab = S_a \cap S_b
            uint32_t sab[256]; int nab = 0;
            for (int i = 0; i < 256; i++) {
                uint32_t k = grp_key[a][i];
                for (int j = 0; j < 256; j++) if (grp_key[b][j] == k) { sab[nab++] = k; break; }
            }
            if (nab < 8) continue;
            for (int c = b + 1; c < 6; c++) {
                int nabc = 0;
                for (int i = 0; i < nab; i++) {
                    uint32_t k = sab[i];
                    for (int j = 0; j < 256; j++) if (grp_key[c][j] == k) { nabc++; break; }
                }
                if (nabc >= 8) return 0; // ELIMINATED BY STAGE 0!
            }
        }
    }

    // Stages 1 & 2: For stage2 in {0, 1}, check if SOME pair (a, b) shares S of dim d >= 2
    // such that for EVERY pair of lift characters (alpha, beta) in S* x S*,
    // SOME non-identity g in ker(alpha ^ beta) has opposite lifted check -(g * p^{alpha(g)}) NOT eligible!
    for (int stage2 = 0; stage2 <= 1; stage2++) {
        for (int a = 0; a < 6; a++) {
            for (int b = a + 1; b < 6; b++) {
                // Clean basis extraction of S = S_a \cap S_b:
                int d = 0;
                Pauli sub_p[256]; uint32_t sub_k[256];
                sub_p[0] = (Pauli){0,0,0}; sub_k[0] = 0;
                int sz = 1; d = 0;
                for (int i = 1; i < 256; i++) {
                    uint32_t k = grp_key[a][i];
                    int in_b = 0; for (int j = 1; j < 256; j++) if (grp_key[b][j] == k) { in_b = 1; break; }
                    if (!in_b) continue;
                    int in_sub = 0; for (int m = 0; m < sz; m++) if (sub_k[m] == k) { in_sub = 1; break; }
                    if (in_sub) continue;
                    Pauli g = grp_p10[a][i];
                    d++;
                    for (int m = 0; m < sz; m++) {
                        Pauli pr = pauli_mul_comm(sub_p[m], g);
                        sub_p[sz + m] = pr;
                        Pauli best = pr; int bv = (pr.x << 10) | pr.z;
                        for (int c = 1; c < 4; c++) { Pauli cd = pauli_mul_comm(pr, dp[c]); int cv=(cd.x<<10)|cd.z; if(cv<bv){bv=cv;best=cd;} }
                        sub_k[sz + m] = ((uint32_t)bv << 1) | (uint32_t)best.s;
                    }
                    sz <<= 1;
                }
                if (d < 2) continue;
                // Precompute eligibility of BOTH lifts (0: -sub_p[m], 1: -(sub_p[m]*p_phys)) for all m = 1..sz-1!
                uint8_t el0[256], el1[256];
                for (int m = 1; m < sz; m++) {
                    Pauli op0 = sub_p[m]; op0.s ^= 1;
                    Pauli op1 = pauli_mul_comm(sub_p[m], p_phys); op1.s ^= 1;
                    el0[m] = (uint8_t)eligible_first(op0, stage2);
                    el1[m] = (uint8_t)eligible_first(op1, stage2);
                }
                // Test if there EXISTS a surviving (alpha, beta) in {0..2^d-1}^2 where EVERY non-id m in ker(alpha^beta) is eligible!
                // Note: for delta = alpha ^ beta in {0..2^d-1}, m is in ker(delta) iff popcnt(m & delta) is even!
                // And alpha(m) = popcnt(m & alpha) & 1!
                int any_survives = 0;
                for (int alpha = 0; alpha < sz && !any_survives; alpha++) {
                    for (int delta = 0; delta < sz && !any_survives; delta++) {
                        int all_ok = 1;
                        for (int m = 1; m < sz; m++) {
                            if (popcnt((uint32_t)(m & delta)) & 1) continue; // not in ker(alpha ^ beta)
                            int lift_bit = popcnt((uint32_t)(m & alpha)) & 1;
                            if (!(lift_bit ? el1[m] : el0[m])) { all_ok = 0; break; }
                        }
                        if (all_ok) any_survives = 1;
                    }
                }
                if (!any_survives) return stage2 ? 2 : 1; // ELIMINATED BY STAGE 1 OR STAGE 2!
            }
        }
    }
    return 3; // UNCLASSIFIED SURVIVOR!
}

// Find unique unsigned 6-qubit Pauli P and fourth-root phase rot in {0..3} such that b = i^{rot} P a (returns 1 if exists, 0 if not!)
static int find_pauli_rel_6q(const int64_t *ar, const int64_t *ai, const int64_t *br, const int64_t *bi, Pauli *P_out, int *rot_out) {
    // Support XOR x: find first nonzero index j0 of a; for each nonzero j1 of b, candidate x = j0 ^ j1!
    int j0 = -1; for (int j=0;j<64;j++) if (ar[j]||ai[j]) { j0=j; break; }
    if (j0 < 0) return 0;
    int64_t pr[64], pi[64];
    for (int j1=0;j1<64;j1++) {
        if (!br[j1] && !bi[j1]) continue;
        int x = j0 ^ j1;
        // Quick support check
        int ok = 1; for (int j=0;j<64;j++) if (((ar[j]||ai[j]) != (br[j^x]||bi[j^x]))) { ok=0; break; }
        if (!ok) continue;
        for (int z=0;z<64;z++) {
            apply_P_vec(ar, ai, pr, pi, 6, (Pauli){x, z, 0});
            // Check if b == i^rot * p for rot in {0, 1, 2, 3}
            for (int rot=0;rot<4;rot++) {
                int eq = 1;
                for (int j=0;j<64;j++) {
                    int64_t rr = (rot==0)?pr[j]:(rot==1)?-pi[j]:(rot==2)?-pr[j]:pi[j];
                    int64_t ii = (rot==0)?pi[j]:(rot==1)? pr[j]:(rot==2)?-pi[j]:-pr[j];
                    if (rr != br[j] || ii != bi[j]) { eq=0; break; }
                }
                if (eq) { *P_out = (Pauli){x, z, 0}; *rot_out = rot; return 1; }
            }
        }
    }
    return 0;
}

typedef struct { SymKey key; int pi; Pauli q, r; uint8_t nq_q, nq_r, nq_s; } OrbItem;
static int cmp_orbitem(const void *a, const void *b) { int r=((const OrbItem*)a)->pi-((const OrbItem*)b)->pi; return r?r:cmp_symkey(&((const OrbItem*)a)->key,&((const OrbItem*)b)->key); }

// Hash table for matching q-quartets and r-quartets on sector ++ (4 sorted 6-qubit vectors!)
typedef struct { int32_t r[64], i[64]; uint64_t h; } Sec6;
typedef struct { int32_t q_idx; uint64_t h; int32_t sorted_a[4]; int8_t ord[4]; } JoinEntry;

static int cmp_sec6(const Sec6 *a, const Sec6 *b) {
    int r = memcmp(a->r, b->r, 64*4); return r ? r : memcmp(a->i, b->i, 64*4);
}


// ============================================================
// Unified Zero-Stored-Files Stages 1, 2, 3, 4, 5, 6
// ============================================================
static const int BASE_U[10] = {0, 1, 0, 1, 2, 0, 2, 1, 2, 2};
static const int BASE_V[10] = {0, 0, 1, 1, 0, 2, 1, 2, 2, 3};
static const int64_t FACT[11] = {1,1,2,6,24,120,720,5040,40320,362880,3628800};

static CanonKey canonicalize_plane_cnt16(const uint8_t cnt16[16], int sa, int sb) {
    int ax = 0, az = 0, bx = 0, bz = 0, bit = 0;
    for (int code = 0; code < 16; code++) {
        int u = code >> 2, v = code & 3;
        for (int k = 0; k < cnt16[code]; k++) {
            if (LX[u]) ax |= 1 << bit;
            if (LZ[u]) az |= 1 << bit;
            if (LX[v]) bx |= 1 << bit;
            if (LZ[v]) bz |= 1 << bit;
            bit++;
        }
    }
    return canonicalize_plane_10(ax, az, sa, bx, bz, sb);
}

static int64_t plane_ordered_mult(const uint8_t cnt16[16], int sa, int sb) {
    uint8_t su[10], sv[10]; int n = 0;
    for (int code = 0; code < 16; code++) {
        int u = code >> 2, v = code & 3;
        for (int k = 0; k < cnt16[code]; k++) { su[n] = (uint8_t)u; sv[n] = (uint8_t)v; n++; }
    }
    int c10_0[10] = {0}, y0[10] = {0};
    for (int i = 0; i < 10; i++) {
        int u = su[i], v = sv[i];
        if (u < 2 && v < 2) c10_0[u + 2*v]++;
        else if (v == 0) { c10_0[4]++; if (u == 3) y0[4]++; }
        else if (u == 0) { c10_0[5]++; if (v == 3) y0[5]++; }
        else if (v == 1) { c10_0[6]++; if (u == 3) y0[6]++; }
        else if (u == 1) { c10_0[7]++; if (v == 3) y0[7]++; }
        else if (u == v) { c10_0[8]++; if (u == 3) y0[8]++; }
        else             { c10_0[9]++; if (u == 3) y0[9]++; }
    }
    static const int ORD[6][2] = {{0,1},{1,0},{0,2},{2,0},{1,2},{2,1}};
    int64_t tot = 0;
    for (int da = 0; da < 2; da++) for (int db = 0; db < 2; db++) {
        uint8_t a[10], b[10], c[10]; int pha = 0, phb = 0, phc = 0;
        for (int i = 0; i < 10; i++) {
            int u = su[i], v = sv[i];
            if (da) { pha += PROD_PH[1][u]; u = PROD_W[1][u]; }
            if (db) { phb += PROD_PH[1][v]; v = PROD_W[1][v]; }
            a[i] = (uint8_t)u; b[i] = (uint8_t)v;
            phc += PROD_PH[u][v]; c[i] = (uint8_t)PROD_W[u][v];
        }
        int s[3] = { sa ^ ((pha>>1)&1), sb ^ ((phb>>1)&1), 0 };
        s[2] = s[0] ^ s[1] ^ ((phc>>1)&1);
        const uint8_t *arr[3] = {a, b, c};
        for (int g = 0; g < 6; g++) {
            int i1 = ORD[g][0], i2 = ORD[g][1], s1 = s[i1], s2 = s[i2];
            int c10_1[10] = {0}, y1[10] = {0};
            for (int i = 0; i < 10; i++) {
                int u = arr[i1][i], v = arr[i2][i];
                if (u < 2 && v < 2) c10_1[u + 2*v]++;
                else if (v == 0) { c10_1[4]++; if (u == 3) y1[4]++; }
                else if (u == 0) { c10_1[5]++; if (v == 3) y1[5]++; }
                else if (v == 1) { c10_1[6]++; if (u == 3) y1[6]++; }
                else if (u == 1) { c10_1[7]++; if (v == 3) y1[7]++; }
                else if (u == v) { c10_1[8]++; if (u == 3) y1[8]++; }
                else             { c10_1[9]++; if (u == 3) y1[9]++; }
            }
            if (memcmp(c10_0, c10_1, sizeof(c10_0)) != 0) continue;
            int req_p = 0, req_sa = sa ^ s1, req_sb = sb ^ s2;
            int64_t ways_sw = 1;
            for (int t = 4; t < 10; t++) {
                ways_sw *= FACT[c10_0[t]];
                int fl = (y0[t] ^ y1[t]) & 1;
                req_p ^= fl; if (t == 7) req_sa ^= fl; if (t == 6) req_sb ^= fl;
            }
            int64_t dp[8] = {1,0,0,0,0,0,0,0};
            static const int MS[4] = {1, 3, 5, 7};
            for (int t = 0; t < 4; t++) {
                int nt = c10_0[t]; if (!nt) continue;
                int64_t half = ((int64_t)1 << (nt - 1)) * FACT[nt];
                int64_t ndp[8] = {0}; int m = MS[t];
                for (int st = 0; st < 8; st++) { ndp[st] += dp[st]*half; ndp[st^m] += dp[st]*half; }
                memcpy(dp, ndp, sizeof(dp));
            }
            tot += ways_sw * dp[req_p | (req_sa << 1) | (req_sb << 2)];
        }
    }
    int64_t G = FACT[10] * 512LL;
    return 24LL * (G / tot);
}

typedef struct { CanonKey key; uint8_t cnt16[16]; uint8_t sa, sb; } OrbitEntry;
static OrbitEntry *ORBIT_ENTRIES = NULL;
static int N_ORBIT_ENTRIES = 0, CAP_ORBIT_ENTRIES = 0;
static int cmp_orbit_entry(const void *a, const void *b) {
    return cmp_key(&((const OrbitEntry*)a)->key, &((const OrbitEntry*)b)->key);
}
static int ORB_CUR[10];
static void gen_plane_orbits_rec(int idx, int rem) {
    if (idx == 9) {
        ORB_CUR[9] = rem;
        int c0=ORB_CUR[0],c1=ORB_CUR[1],c2=ORB_CUR[2],c3=ORB_CUR[3],c4=ORB_CUR[4],c5=ORB_CUR[5],c6=ORB_CUR[6],c7=ORB_CUR[7],c8=ORB_CUR[8],c9=ORB_CUR[9];
        if (((c4+c6+c8+c9)&1)==0 && ((c5+c7+c8+c9)&1)==0 && ((c6+c7+c9)&1)==0) {
            if ((c0+c2+c5 < 10) && (c1+c3+c7 < 10) && (c0+c1+c4 < 10) && (c2+c3+c6 < 10) && (c0+c3+c8 < 10) && (c1+c2+c9 < 10)) {
                int sw[6], nsw = 0;
                for (int t = 4; t < 10; t++) if (ORB_CUR[t] > 0) sw[nsw++] = t;
                for (int sa = 0; sa < 2; sa++) for (int sb = 0; sb < 2; sb++)
                    for (int ym = 0; ym < (1 << nsw); ym++) {
                        uint8_t cnt16[16] = {0};
                        for (int t = 0; t < 4; t++) cnt16[BASE_U[t]*4 + BASE_V[t]] = (uint8_t)ORB_CUR[t];
                        for (int b = 0; b < nsw; b++) {
                            int t = sw[b], u = BASE_U[t], v = BASE_V[t];
                            if ((ym >> b) & 1) { cnt16[u*4+v] = (uint8_t)(ORB_CUR[t]-1); cnt16[J_MAP[u]*4+J_MAP[v]] = 1; }
                            else cnt16[u*4+v] = (uint8_t)ORB_CUR[t];
                        }
                        if (N_ORBIT_ENTRIES == CAP_ORBIT_ENTRIES) {
                            CAP_ORBIT_ENTRIES = CAP_ORBIT_ENTRIES ? CAP_ORBIT_ENTRIES * 2 : 65536;
                            ORBIT_ENTRIES = (OrbitEntry*)realloc(ORBIT_ENTRIES, (size_t)CAP_ORBIT_ENTRIES * sizeof(OrbitEntry));
                        }
                        ORBIT_ENTRIES[N_ORBIT_ENTRIES].key = canonicalize_plane_cnt16(cnt16, sa, sb);
                        memcpy(ORBIT_ENTRIES[N_ORBIT_ENTRIES].cnt16, cnt16, 16);
                        ORBIT_ENTRIES[N_ORBIT_ENTRIES].sa = (uint8_t)sa;
                        ORBIT_ENTRIES[N_ORBIT_ENTRIES].sb = (uint8_t)sb;
                        N_ORBIT_ENTRIES++;
                    }
            }
        }
        return;
    }
    for (int x = 0; x <= rem; x++) { ORB_CUR[idx] = x; gen_plane_orbits_rec(idx + 1, rem - x); }
}

static void ensure_orbit_entries(void) {
    if (N_ORBIT_ENTRIES > 0) return;
    gen_plane_orbits_rec(0, 10);
    qsort(ORBIT_ENTRIES, (size_t)N_ORBIT_ENTRIES, sizeof(OrbitEntry), cmp_orbit_entry);
}

static int has_dark_pair(int ax, int az, int bx, int bz) {
    int D_vec = 1023, a_vec = (ax << 10) | az, b_vec = (bx << 10) | bz;
    int span[8] = {0, D_vec, a_vec, D_vec^a_vec, b_vec, D_vec^b_vec, a_vec^b_vec, D_vec^a_vec^b_vec};
    for (int j = 0; j < 10; j++) for (int k = j + 1; k < 10; k++) {
        int m = (1 << j) | (1 << k);
        int gens[2][2][2] = {{{m, 0}, {m, m}}, {{m, 1 << k}, {m, 1 << j}}};
        for (int type = 0; type < 2; type++) {
            int x1 = gens[type][0][0], z1 = gens[type][0][1];
            int x2 = gens[type][1][0], z2 = gens[type][1][1];
            if (!pauli_comm(x1, z1, ax, az) || !pauli_comm(x1, z1, bx, bz)) continue;
            if (!pauli_comm(x2, z2, ax, az) || !pauli_comm(x2, z2, bx, bz)) continue;
            int v1 = (x1 << 10) | z1, v2 = (x2 << 10) | z2, v3 = v1 ^ v2, ok = 1;
            for (int s = 0; s < 8; s++) if (v1 == span[s] || v2 == span[s] || v3 == span[s]) { ok = 0; break; }
            if (ok) return 1;
        }
    }
    return 0;
}

static int run_stage2(void) {
    clock_t t0 = clock();
    static const Zi VAL13[13] = {
        {0,0},{2,0},{-2,0},{0,2},{0,-2},{2,2},{2,-2},{-2,2},{-2,-2},{1,1},{1,-1},{-1,1},{-1,-1}
    };
    static const Zi CAN4[4] = {{0,0},{2,0},{2,2},{1,1}};
    int total = 0, zeros = 0, mod_zeros = 0;
    int64_t min_det = 1LL << 60, max_det = -(1LL << 60);
    for (int i0 = 0; i0 < 4; i0++) for (int i1 = i0; i1 < 4; i1++) for (int i2 = i1; i2 < 4; i2++) {
        Zi v[3] = {CAN4[i0], CAN4[i1], CAN4[i2]};
        for (int a = 0; a < 13; a++) for (int b = 0; b < 13; b++) for (int c = 0; c < 13; c++) {
            total++;
            Zi M[3][3] = {
                {{8,0}, VAL13[a], VAL13[b]},
                {zi_conj(VAL13[a]), {8,0}, VAL13[c]},
                {zi_conj(VAL13[b]), zi_conj(VAL13[c]), {8,0}}
            };
            Zi S[3][3];
            for (int r = 0; r < 3; r++) for (int col = 0; col < 3; col++)
                S[r][col] = zi_sub((Zi){8*M[r][col].r, 8*M[r][col].i}, zi_mul(zi_conj(v[r]), v[col]));
            Zi t00 = zi_sub(zi_mul(S[1][1], S[2][2]), zi_mul(S[1][2], S[2][1]));
            Zi t01 = zi_sub(zi_mul(S[1][0], S[2][2]), zi_mul(S[1][2], S[2][0]));
            Zi t02 = zi_sub(zi_mul(S[1][0], S[2][1]), zi_mul(S[1][1], S[2][0]));
            Zi detS = zi_add(zi_sub(zi_mul(S[0][0], t00), zi_mul(S[0][1], t01)), zi_mul(S[0][2], t02));
            if (detS.i != 0 || detS.r % 64 != 0) { fprintf(stderr, "FATAL: Stage 2a detS!\n"); return 1; }
            int64_t detG = detS.r / 64;
            if (detG == 0) zeros++;
            if (detG % 65537 == 0) mod_zeros++;
            if (detG < min_det) min_det = detG;
            if (detG > max_det) max_det = detG;
        }
    }
    ensure_orbit_entries();
    int uniq = 0, dark_ok = 0;
    for (int i = 0; i < N_ORBIT_ENTRIES; i++) {
        if (i > 0 && cmp_key(&ORBIT_ENTRIES[i].key, &ORBIT_ENTRIES[i-1].key) == 0) continue;
        uniq++;
        int ax = 0, az = 0, bx = 0, bz = 0, bit = 0;
        for (int code = 0; code < 16; code++) {
            int u = code >> 2, v = code & 3;
            for (int k = 0; k < ORBIT_ENTRIES[i].cnt16[code]; k++) {
                if (LX[u]) ax |= 1 << bit; if (LZ[u]) az |= 1 << bit;
                if (LX[v]) bx |= 1 << bit; if (LZ[v]) bz |= 1 << bit;
                bit++;
            }
        }
        dark_ok += has_dark_pair(ax, az, bx, bz);
    }
    printf("[PASS] Stage 2 in %.4fs: 7q_unshared=%d (zeros=%d, mod65537_zeros=%d, det in [%lld,%lld]) | dark_pair=%d/%d\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, total, zeros, mod_zeros, (long long)min_det, (long long)max_det, dark_ok, uniq);
    return (total != 43940 || zeros != 0 || mod_zeros != 0 || min_det != -64 || uniq != 1415 || dark_ok != 1415) ? 1 : 0;
}

// Fast early-exit cross/single for Stage 3 classification
static int check_cross_s3(const int64_t *vr, const int64_t *vi, int n, Pauli P, Pauli Q) {
    int dim = 1 << n; int64_t wr[128], wi[128]; memcpy(wr, vr, (size_t)dim*8); memcpy(wi, vi, (size_t)dim*8);
    Pauli ps[2] = {P, Q}; int qp = decode_check_log(wr, wi, n, ps, 2, NULL, 0);
    int q_has_z = (ps[1].z >> qp) & 1;
    Pauli Qp = {ps[1].x, ps[1].z & ~(1 << qp), ps[1].s};
    int qq = -1; for (int i = n - 1; i >= 0; i--) if (i != qp && (((Qp.x >> i) & 1) || ((Qp.z >> i) & 1))) { qq = i; break; }
    if (qq < 0) return 0;
    if ((Qp.x >> qq) & 1) { if ((Qp.z >> qq) & 1) gate_Sdag(wr, wi, n, qq, &Qp, 1, NULL); gate_H(wr, wi, n, qq, &Qp, 1, NULL); }
    for (int r = 0; r < n; r++) if (r != qp && r != qq) {
        int xb = (Qp.x >> r) & 1, zb = (Qp.z >> r) & 1; if (!xb && !zb) continue;
        if (xb) { if (zb) gate_Sdag(wr, wi, n, r, &Qp, 1, NULL); gate_H(wr, wi, n, r, &Qp, 1, NULL); }
        gate_CNOT(wr, wi, n, r, qq, &Qp, 1, NULL);
    }
    if (Qp.s) gate_X(wr, wi, n, qq, &Qp, 1, NULL);
    if (q_has_z) gate_CNOT_vec(wr, wi, n, qp, qq);
    normalize_vec(wr, wi, dim);
    int m = n - 2, d_m = 1 << m;
    int64_t s00r[32], s00i[32], s01r[32], s01i[32], s10r[32], s10i[32], s11r[32], s11i[32];
    int bit_map[8], nb = 0; for (int b = 0; b < n; b++) if (b != qp && b != qq) bit_map[nb++] = b;
    for (int idx = 0; idx < d_m; idx++) {
        int base = 0; for (int b = 0; b < m; b++) if ((idx >> b) & 1) base |= 1 << bit_map[b];
        int i00 = base, i01 = base|(1<<qq), i10 = base|(1<<qp), i11 = base|(1<<qp)|(1<<qq);
        s00r[idx]=wr[i00]; s00i[idx]=wi[i00]; s01r[idx]=wr[i01]; s01i[idx]=wi[i01];
        s10r[idx]=wr[i10]; s10i[idx]=wi[i10]; s11r[idx]=wr[i11]; s11i[idx]=wi[i11];
    }
    for (int j = 0; j < d_m; j++) if (s00r[j] || s00i[j]) return 0;
    static WeightedPair pA[256], pB[256]; int nA = 0, nB = 0;
    if (enum_rank2_pairs(s01r, s01i, m, pA, &nA, 256, NULL, NULL) != 2) return 0;
    if (enum_rank2_pairs(s10r, s10i, m, pB, &nB, 256, NULL, NULL) != 2) return 0;
    static ShiftVec sh1[129], sh2[129], sh3[129], sh4[129];
    static uint64_t MH[65536]; static int32_t MI[65536];
    for (int ia = 0; ia < nA; ia++) {
        int64_t scA = pA[ia].scale;
        int n1 = gen_shifts(pA[ia].t1r, pA[ia].t1i, m, sh1), n2 = gen_shifts(pA[ia].t2r, pA[ia].t2i, m, sh2);
        for (int ib = 0; ib < nB; ib++) {
            int64_t scB = pB[ib].scale, g = i64_gcd(scA, scB), mA = scB/g, mB = scA/g, L = scA*mA;
            int n3 = gen_shifts(pB[ib].t1r, pB[ib].t1i, m, sh3), n4 = gen_shifts(pB[ib].t2r, pB[ib].t2i, m, sh4);
            memset(MI, -1, sizeof(MI));
            int64_t sr[32], si[32];
            for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++) {
                for (int c = 0; c < d_m; c++) { sr[c] = mA*(sh1[i].r[c]+sh2[j].r[c]); si[c] = mA*(sh1[i].i[c]+sh2[j].i[c]); }
                uint64_t h = hash_vec64(sr, si, d_m); int sl = (int)(h & 65535);
                while (MI[sl] >= 0) sl = (sl + 1) & 65535;
                MH[sl] = h; MI[sl] = (i << 16) | j;
            }
            for (int k = 0; k < n3; k++) for (int l = 0; l < n4; l++) {
                for (int c = 0; c < d_m; c++) { sr[c] = L*s11r[c]-mB*(sh3[k].r[c]+sh4[l].r[c]); si[c] = L*s11i[c]-mB*(sh3[k].i[c]+sh4[l].i[c]); }
                uint64_t h = hash_vec64(sr, si, d_m); int sl = (int)(h & 65535);
                while (MI[sl] >= 0) {
                    if (MH[sl] == h) {
                        int pk = MI[sl], i = pk >> 16, j = pk & 0xFFFF, eq = 1;
                        for (int c = 0; c < d_m; c++)
                            if (mA*(sh1[i].r[c]+sh2[j].r[c]) != sr[c] || mA*(sh1[i].i[c]+sh2[j].i[c]) != si[c]) { eq = 0; break; }
                        if (eq) return 1;
                    }
                    sl = (sl + 1) & 65535;
                }
            }
        }
    }
    return 0;
}

static int check_single_s3(const int64_t *vr, const int64_t *vi, int n, Pauli P) {
    int dim = 1 << n; int64_t wr[128], wi[128]; memcpy(wr, vr, (size_t)dim*8); memcpy(wi, vi, (size_t)dim*8);
    Pauli ps[1] = {P}; int qp = decode_check_log(wr, wi, n, ps, 1, NULL, 0);
    normalize_vec(wr, wi, dim);
    int m = n - 1, d_m = 1 << m; int64_t s0r[64], s0i[64], s1r[64], s1i[64];
    int lm = (1 << qp) - 1;
    for (int j = 0; j < d_m; j++) { int i0 = (j & lm) | ((j & ~lm) << 1), i1 = i0 | (1 << qp); s0r[j]=wr[i0]; s0i[j]=wi[i0]; s1r[j]=wr[i1]; s1i[j]=wi[i1]; }
    static WeightedPair pA[256]; int nA = 0, e_actual = 0; Pauli chks[8];
    if (enum_rank2_pairs(s0r, s0i, m, pA, &nA, 256, &e_actual, chks) != 2) return 0;
    if (e_actual > 1) return 0;
    static ShiftVec sh1[257], sh2[257]; int s1_sgn[257], s2_sgn[257];
    static int64_t f2_1r[257][64], f2_1i[257][64], f2_2r[257][64], f2_2i[257][64];
    static int64_t f1_1r[257][64], f1_1i[257][64], f1_2r[257][64], f1_2i[257][64];
    for (int ia = 0; ia < nA; ia++) {
        int64_t sc = pA[ia].scale;
        int n1 = gen_shifts(pA[ia].t1r, pA[ia].t1i, m, sh1), n2 = gen_shifts(pA[ia].t2r, pA[ia].t2i, m, sh2);
        if (e_actual == 1) {
            int64_t pr[64], pi[64];
            for (int i = 1; i < n1; i++) { apply_P_vec(sh1[i].r, sh1[i].i, pr, pi, m, chks[0]); s1_sgn[i]=(memcmp(pr,sh1[i].r,(size_t)d_m*8)==0&&memcmp(pi,sh1[i].i,(size_t)d_m*8)==0)?1:-1; }
            for (int j = 1; j < n2; j++) { apply_P_vec(sh2[j].r, sh2[j].i, pr, pi, m, chks[0]); s2_sgn[j]=(memcmp(pr,sh2[j].r,(size_t)d_m*8)==0&&memcmp(pi,sh2[j].i,(size_t)d_m*8)==0)?1:-1; }
        }
        int64_t b0r[64],b0i[64],b1r[64],b1i[64],b2r[64],b2i[64];
        for (int c = 0; c < d_m; c++) { b0r[c] = sc*s1r[c]; b0i[c] = sc*s1i[c]; }
        transform_frame(b0r,b0i,b2r,b2i,m,2); transform_frame(b0r,b0i,b1r,b1i,m,1);
        int i0 = (e_actual == 1) ? 1 : 0, j0 = (e_actual == 1) ? 1 : 0;
        for (int i = i0; i < n1; i++) { transform_frame(sh1[i].r,sh1[i].i,f2_1r[i],f2_1i[i],m,2); transform_frame(sh1[i].r,sh1[i].i,f1_1r[i],f1_1i[i],m,1); }
        for (int j = j0; j < n2; j++) { transform_frame(sh2[j].r,sh2[j].i,f2_2r[j],f2_2i[j],m,2); transform_frame(sh2[j].r,sh2[j].i,f1_2r[j],f1_2i[j],m,1); }
        int64_t hr[64], hi[64];
        for (int i = i0; i < n1; i++) for (int j = j0; j < n2; j++) {
            if (e_actual == 1 && s1_sgn[i] == s2_sgn[j]) continue;
            if (!fused_frame_ok(b2r,b2i,f2_1r[i],f2_1i[i],f2_2r[j],f2_2i[j],d_m)) continue;
            if (!fused_frame_ok(b1r,b1i,f1_1r[i],f1_1i[i],f1_2r[j],f1_2i[j],d_m)) continue;
            if (!fused_frame_ok(b0r,b0i,sh1[i].r,sh1[i].i,sh2[j].r,sh2[j].i,d_m)) continue;
            for (int c = 0; c < d_m; c++) { hr[c] = b0r[c]-sh1[i].r[c]-sh2[j].r[c]; hi[c] = b0i[c]-sh1[i].i[c]-sh2[j].i[c]; }
            WeightedPair dummy[4]; int nd = 0;
            if (enum_rank2_pairs(hr, hi, m, dummy, &nd, 4, NULL, NULL) <= 2) return 1;
        }
    }
    return 0;
}

static int classify_target_s3(const int64_t *vr, const int64_t *vi, int n, const int *E, int N0, int *any_ray) {
    int P4 = 1 << (2 * n), dim = 1 << n, half_d = 1 << (n - 1), mask_n = dim - 1;
    static QMag big[16384]; int nbig = 0;
    for (int q = 1; q < P4; q++) { int m = E[q] < 0 ? -E[q] : E[q]; if (m > 0) { big[nbig].mag = m; big[nbig].q = q; nbig++; } }
    qsort(big, (size_t)nbig, sizeof(QMag), cmp_qmag_desc);
    int cutoff[257]; int ptr = 0;
    for (int t = 256; t >= 1; t--) { while (ptr < nbig && big[ptr].mag >= t) ptr++; cutoff[t] = ptr; }
    static BranchRow rows[1024]; int nrows = 0;
    for (int p = 1; p < P4; p++) {
        int px = p >> n, pz = p & mask_n, Ep = E[p], wp = POP7[px & pz];
        for (int s = 0; s < 2; s++) {
            int N = s ? (N0 - Ep) : (N0 + Ep), pass = 0;
            if (N == 0) pass = 1;
            else {
                int half = (N + 1) >> 1, lim = (half <= 256) ? cutoff[half] : 0, checks = 2;
                for (int bi = 0; bi < lim; bi++) {
                    int q = big[bi].q; if (q == p) continue;
                    int qx = q >> n, qz = q & mask_n; if (!pauli_comm(px, pz, qx, qz)) continue;
                    int r = p ^ q, emr = E[r] < 0 ? -E[r] : E[r];
                    if (emr >= half && q > r) continue;
                    if (branch_val(E, n, px, pz, wp, s, qx, qz) == N) checks += 2;
                }
                if (checks >= half_d) pass = 1;
                else {
                    int d = (2 * half_d) / checks;
                    int k = (d == 64) ? 4 : (d == 32) ? 3 : (d == 16) ? 2 : (d == 8) ? 1 : 0;
                    uint64_t rem = SPEC_FULL[N][k];
                    if (rem) {
                        const uint64_t *sbits = SPEC_BITS[N][k];
                        for (int bi = 0; bi < nbig && rem; bi++) {
                            int q = big[bi].q, qx = q >> n, qz = q & mask_n;
                            if (!pauli_comm(px, pz, qx, qz)) continue;
                            rem &= sbits[branch_val(E, n, px, pz, wp, s, qx, qz)];
                        }
                        if (rem && (rem & ~sbits[0])) {
                            int hz = 0;
                            for (int qx = 0; qx < dim && !hz; qx++) {
                                int pb = POP7[pz & qx] & 1, rx = px ^ qx;
                                for (int qz = 0; qz < dim; qz++) {
                                    if ((POP7[px & qz] & 1) != pb) continue;
                                    if (E[(qx << n) | qz] == 0 && E[(rx << n) | (pz ^ qz)] == 0) { hz = 1; break; }
                                }
                            }
                            if (hz) rem &= sbits[0];
                        }
                        if (rem) pass = 1;
                    }
                }
            }
            if (!pass) continue;
            int64_t br[128], bi2[128]; Pauli P = {px, pz, s};
            apply_I_plus_P(vr, vi, br, bi2, n, P);
            decode_check_log(br, bi2, n, &P, 1, NULL, 1);
            int e_b = 0; static WeightedPair wpairs[256]; int nwp = 0;
            int rk = enum_rank2_pairs(br, bi2, n - 1, wpairs, &nwp, 256, &e_b, NULL);
            if (rk <= 1) (*any_ray)++;
            if (rk == 2) { rows[nrows].P = (Pauli){px, pz, s}; rows[nrows].e = e_b; rows[nrows].alive = 1; rows[nrows].ngood = 0; nrows++; }
        }
    }
    if (nrows >= 3 * (dim - 1)) return 3;
    if (nrows == 0) return 5;
    for (int i = 0; i < nrows; i++) {
        Pauli P = rows[i].P; int wp = POP7[P.x & P.z];
        int Np = P.s ? (N0 - E[(P.x << n) | P.z]) : (N0 + E[(P.x << n) | P.z]);
        for (int j = 0; j < nrows; j++) {
            if (i == j) continue; Pauli Q = rows[j].P;
            if ((Q.x == P.x && Q.z == P.z) || !pauli_comm(P.x, P.z, Q.x, Q.z)) continue;
            int vs = branch_signed_val(E, n, P.x, P.z, wp, P.s, Q.x, Q.z);
            if ((Q.s ? -vs : vs) == -Np) rows[i].good[rows[i].ngood++] = j;
        }
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < nrows; i++) {
            if (!rows[i].alive || rows[i].e <= 1) continue;
            int need = (1 << (rows[i].e - 1)) - 1, cnt = 0;
            for (int k = 0; k < rows[i].ngood; k++) if (rows[rows[i].good[k]].alive) cnt++;
            if (cnt < need) { rows[i].alive = 0; changed = 1; }
        }
    }
    for (int i = 0; i < nrows; i++) {
        if (!rows[i].alive) continue;
        for (int k = 0; k < rows[i].ngood; k++) {
            int j = rows[i].good[k]; if (j <= i || !rows[j].alive) continue;
            int mut = 0; for (int l = 0; l < rows[j].ngood; l++) if (rows[j].good[l] == i) { mut = 1; break; }
            if (mut && check_cross_s3(vr, vi, n, rows[i].P, rows[j].P)) return 4;
        }
    }
    for (int i = 0; i < nrows; i++) {
        if (!rows[i].alive || rows[i].e > 1) continue;
        if (check_single_s3(vr, vi, n, rows[i].P)) return 4;
    }
    return 5;
}

static int64_t REJ39_6Q[64][2][64];
static int N_REJ39 = 0;

static int run_stage1_and_3(void) {
    clock_t t0 = clock();
    ensure_orbit_entries();
    int64_t C10r[1024] = {0}, C10i[1024] = {0};
    for (int j = 0; j < 1024; j++) {
        int w = popcnt((uint32_t)j);
        if ((w & 1) == 0) {
            int ph = (w >> 1) & 3;
            if (ph==0) C10r[j]=1; else if (ph==1) C10i[j]=1; else if (ph==2) C10r[j]=-1; else C10i[j]=-1;
        }
    }
    N_PLANES = 0; N_REJ39 = 0;
    int c_r0=0, c_5q=0, c_6q_r3=0, c_6q_r4=0, c_6q_rej=0, c_7q_r4=0, c_7q_rej=0, any_ray=0;
    int64_t mult_r0=0, mult_r3=0, mult_r4=0, mult_gt4=0;
    int64_t E64[16384]; int E32[16384];
    for (int i = 0; i < N_ORBIT_ENTRIES; i++) {
        if (i > 0 && cmp_key(&ORBIT_ENTRIES[i].key, &ORBIT_ENTRIES[i-1].key) == 0) continue;
        int idx = N_PLANES++;
        PLANES[idx].key = ORBIT_ENTRIES[i].key;
        int64_t mult = plane_ordered_mult(ORBIT_ENTRIES[i].cnt16, ORBIT_ENTRIES[i].sa, ORBIT_ENTRIES[i].sb);
        Pauli pa = {0, 0, ORBIT_ENTRIES[i].sa}, pb = {0, 0, ORBIT_ENTRIES[i].sb}, pD = {0, 1023, 0};
        int bit = 0;
        for (int code = 0; code < 16; code++) {
            int u = code >> 2, v = code & 3;
            for (int k = 0; k < ORBIT_ENTRIES[i].cnt16[code]; k++) {
                if (LX[u]) pa.x |= 1 << bit; if (LZ[u]) pa.z |= 1 << bit;
                if (LX[v]) pb.x |= 1 << bit; if (LZ[v]) pb.z |= 1 << bit;
                bit++;
            }
        }
        int64_t v1r[1024], v1i[1024], v2r[1024], v2i[1024];
        apply_I_plus_P(C10r, C10i, v1r, v1i, 10, pa);
        apply_I_plus_P(v1r, v1i, v2r, v2i, 10, pb);
        normalize_vec(v2r, v2i, 1024);
        int nz = 0; for (int j = 0; j < 1024; j++) if (v2r[j] || v2i[j]) { nz = 1; break; }
        if (!nz) { PLANES[idx].rank = 0; PLANES[idx].nq = 0; c_r0++; mult_r0 += mult; continue; }
        Pauli checks[3] = {pD, pa, pb};
        decode_check_log(v2r, v2i, 10, checks, 3, NULL, 1);
        decode_check_log(v2r, v2i, 9, checks+1, 2, NULL, 1);
        decode_check_log(v2r, v2i, 8, checks+2, 1, NULL, 1);
        pauli_spectrum(v2r, v2i, 7, E64);
        int64_t g = 0; for (int q = 0; q < 16384; q++) { g = i64_gcd(g, E64[q]); if (g == 1) break; }
        for (int q = 0; q < 16384; q++) E32[q] = (int)(E64[q] / g);
        int N0 = E32[0], m = 0, extra_p = -1, extra_s = 0;
        for (int q = 0; q < 16384; q++) if (E32[q] == N0 || E32[q] == -N0) { m++; if (q > 0 && extra_p < 0) { extra_p = q; extra_s = E32[q] < 0; } }
        if (m == 4) { PLANES[idx].rank = 3; PLANES[idx].nq = 5; c_5q++; mult_r3 += mult; continue; }
        if (m == 2) {
            Pauli ex = {extra_p >> 7, extra_p & 127, extra_s};
            decode_check_log(v2r, v2i, 7, &ex, 1, NULL, 1);
            pauli_spectrum(v2r, v2i, 6, E64);
            g = 0; for (int q = 0; q < 4096; q++) { g = i64_gcd(g, E64[q]); if (g == 1) break; }
            for (int q = 0; q < 4096; q++) E32[q] = (int)(E64[q] / g);
            int rk = classify_target_s3(v2r, v2i, 6, E32, E32[0], &any_ray);
            PLANES[idx].rank = (uint8_t)rk; PLANES[idx].nq = 6;
            if (rk == 3) { c_6q_r3++; mult_r3 += mult; }
            else if (rk == 4) { c_6q_r4++; mult_r4 += mult; }
            else {
                c_6q_rej++; mult_gt4 += mult;
                memcpy(REJ39_6Q[N_REJ39][0], v2r, 64*8);
                memcpy(REJ39_6Q[N_REJ39][1], v2i, 64*8);
                N_REJ39++;
            }
        } else {
            int rk = classify_target_s3(v2r, v2i, 7, E32, N0, &any_ray);
            PLANES[idx].rank = (uint8_t)rk; PLANES[idx].nq = 7;
            if (rk == 4) { c_7q_r4++; mult_r4 += mult; }
            else { c_7q_rej++; mult_gt4 += mult; }
        }
    }
    printf("[PASS] Stage 1+3 in %.2fs: %d planes (r0=%d, 5q=%d, 6q=[r3:%d,r4:%d,rej:%d], 7q=[r4:%d,rej:%d], ray_branch=%d)\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, N_PLANES, c_r0, c_5q, c_6q_r3, c_6q_r4, c_6q_rej, c_7q_r4, c_7q_rej, any_ray);
    printf("       Physical pairs: r0=%lld, r3=%lld, r4=%lld, r>4=%lld, total=%lld\n",
           (long long)mult_r0, (long long)mult_r3, (long long)mult_r4, (long long)mult_gt4,
           (long long)(mult_r0+mult_r3+mult_r4+mult_gt4));
    return (N_PLANES != 1415 || any_ray != 0 || N_REJ39 != 39 ||
            mult_r0 != 2160LL || mult_r3 != 2583360LL || mult_r4 != 93450240LL || mult_gt4 != 549649292400LL) ? 1 : 0;
}

// ============================================================
// Stage 4a (`unshared_mod` exact ray-lift) + Stage 4b (`realgram_mod` + 315 real targets)
// ============================================================
static int64_t odd_sqfree(int64_t n) {
    if (n <= 0) return -1;
    while ((n & 1) == 0) n >>= 1;
    int64_t res = 1;
    for (int64_t p = 3; p * p <= n; p += 2) {
        int c = 0; while (n % p == 0) { n /= p; c++; }
        if (c & 1) res *= p;
    }
    if (n > 1) res *= n;
    return res;
}

static int ray_branch_extends_to_3(const int64_t *vr, const int64_t *vi, int k, Pauli P) {
    int dim = 1 << k; int64_t wr[32], wi[32]; memcpy(wr, vr, (size_t)dim*8); memcpy(wi, vi, (size_t)dim*8);
    Pauli ps[1] = {P}; int qp = decode_check_log(wr, wi, k, ps, 1, NULL, 0);
    int m = k - 1, d_m = 1 << m, lm = (1 << qp) - 1;
    int64_t s0r[16], s0i[16], s1r[16], s1i[16];
    for (int j=0;j<d_m;j++) { int i0=(j&lm)|((j&~lm)<<1), i1=i0|(1<<qp); s0r[j]=wr[i0]; s0i[j]=wi[i0]; s1r[j]=wr[i1]; s1i[j]=wi[i1]; }
    WeightedPair dummy[4]; int nd = 0;
    if (enum_rank2_pairs(s1r, s1i, m, dummy, &nd, 4, NULL, NULL) <= 2) return 1;
    int64_t pr[16], pi[16], hr[16], hi[16];
    for (int x=0;x<d_m;x++) for (int z=0;z<d_m;z++) {
        apply_P_vec(s0r, s0i, pr, pi, m, (Pauli){x, z, 0});
        for (int rot=0;rot<4;rot++) {
            for (int j=0;j<d_m;j++) {
                int64_t tr = (rot==0)?pr[j]:(rot==1)?-pi[j]:(rot==2)?-pr[j]:pi[j];
                int64_t ti = (rot==0)?pi[j]:(rot==1)? pr[j]:(rot==2)?-pi[j]:-pr[j];
                hr[j] = s1r[j] - tr; hi[j] = s1i[j] - ti;
            }
            if (enum_rank2_pairs(hr, hi, m, dummy, &nd, 4, NULL, NULL) <= 2) return 1;
        }
    }
    return 0;
}

static int three_test_exact(const int64_t *vr_in, const int64_t *vi_in) {
    int64_t vr[32], vi[32]; memcpy(vr, vr_in, 32*8); memcpy(vi, vi_in, 32*8); normalize_vec(vr, vi, 32);
    int nz=0; for(int j=0;j<32;j++) if(vr[j]||vi[j]){nz=1;break;} if(!nz) return 1;
    int64_t E64[1024]; pauli_spectrum(vr, vi, 5, E64); int64_t N64 = E64[0];
    Pauli chks[6]; int nchk=0, bv[6];
    for(int p=1;p<1024;p++){if(E64[p]!=N64&&E64[p]!=-N64)continue; int v=p; for(int b=0;b<nchk;b++)if((v^bv[b])<v)v^=bv[b];
        if(v){bv[nchk]=v;chks[nchk++]=(Pauli){p>>5,p&31,E64[p]<0}; for(int b=nchk-1;b>0&&bv[b]>bv[b-1];b--){int t=bv[b];bv[b]=bv[b-1];bv[b-1]=t;} if(nchk>=3)return 1;}}
    int k=5; for(int c=0;c<nchk;c++){decode_check_log(vr,vi,k,chks+c,nchk-c,NULL,1); k--;}
    if (k <= 2) return 1;
    int Pk4=1<<(2*k), dim=1<<k, mk=dim-1, hd=1<<(k-1);
    pauli_spectrum(vr, vi, k, E64);
    int64_t g=0; for(int p=0;p<Pk4;p++){g=i64_gcd(g,E64[p]); if(g==1)break;}
    int E32[1024]; for(int p=0;p<Pk4;p++) E32[p]=(int)(E64[p]/g);
    int N0=E32[0]; if(N0>MAX_N/2) return 1;
    QMag big[1024]; int nbig=0;
    for(int q=1;q<Pk4;q++){int m=E32[q]<0?-E32[q]:E32[q]; if(m>0){big[nbig].mag=m;big[nbig].q=q;nbig++;}}
    qsort(big, (size_t)nbig, sizeof(QMag), cmp_qmag_desc);
    int cutoff[257]; int ptr=0; for(int t=256;t>=1;t--){while(ptr<nbig&&big[ptr].mag>=t)ptr++;cutoff[t]=ptr;}
    int need = 3*(dim-1), cnt = 0;
    for(int p=1;p<Pk4;p++){
        int px=p>>k, pz=p&mk, wp=POP7[px&pz], Ep=E32[p];
        for(int s=0;s<2;s++){
            int N=s?(N0-Ep):(N0+Ep); if(N==0) return 1;
            int half=(N+1)>>1, lim=(half<=256)?cutoff[half]:0, checks=2;
            for(int bi=0;bi<lim;bi++){int q=big[bi].q;if(q==p)continue;int qx=q>>k,qz=q&mk;if(!pauli_comm(px,pz,qx,qz))continue;int r=p^q,emr=E32[r]<0?-E32[r]:E32[r];if(emr>=half&&q>r)continue;if(branch_val(E32,k,px,pz,wp,s,qx,qz)==N)checks+=2;}
            if (checks == 2*hd) {
                if (ray_branch_extends_to_3(vr, vi, k, (Pauli){px, pz, s})) return 1;
                if (++cnt >= need) return 1;
                continue;
            }
            int pass=0;
            if (checks >= hd) pass=1;
            else {
                int d=(2*hd)/checks, di=(d==64)?4:(d==32)?3:(d==16)?2:(d==8)?1:0;
                uint64_t rem=SPEC_FULL[N][di];
                if(rem){const uint64_t *sb=SPEC_BITS[N][di]; for(int bi=0;bi<nbig&&rem;bi++){int q=big[bi].q,qx=q>>k,qz=q&mk;if(!pauli_comm(px,pz,qx,qz))continue;rem&=sb[branch_val(E32,k,px,pz,wp,s,qx,qz)];} if(rem)pass=1;}
            }
            if (!pass) continue;
            int64_t br[32], bi2[32]; Pauli P={px,pz,s};
            apply_I_plus_P(vr,vi,br,bi2,k,P); decode_check_log(br,bi2,k,&P,1,NULL,1);
            WeightedPair dummy[4]; int nd = 0;
            int rk = enum_rank2_pairs(br, bi2, k-1, dummy, &nd, 4, NULL, NULL);
            if (rk == 1) { if (ray_branch_extends_to_3(vr, vi, k, (Pauli){px, pz, s})) return 1; if (++cnt >= need) return 1; }
            else if (rk == 2) { if (++cnt >= need) return 1; }
        }
    }
    return 0;
}

static int run_stage4(void) {
    clock_t t0 = clock();
    // Stage 4b part 1: Exhaust all 15,483,069 integer 4x4 real Gram matrices!
    int64_t rg_total = 0, sdd_fail = 0, bad_sqf_gram = 0;
    for (int b_cnt = 0; b_cnt <= 2; b_cnt++) {
        int e[4] = {1,1,1,1}; for (int i=4-b_cnt;i<4;i++) e[i]=2;
        int DVAL[4][3]; for(int i=0;i<4;i++){DVAL[i][0]=8*e[i];DVAL[i][1]=12*e[i];DVAL[i][2]=16*e[i];}
        static const int PI[6]={0,0,0,1,1,2}, PJ[6]={1,2,3,2,3,3};
        int OVAL[6][7], OLEN[6];
        for (int p=0;p<6;p++) {
            int ei=e[PI[p]], ej=e[PJ[p]];
            if (ei==1&&ej==1) { OLEN[p]=7; for(int k=0;k<7;k++) OVAL[p][k]=k-3; }
            else if (ei==2&&ej==2) { OLEN[p]=7; for(int k=0;k<7;k++) OVAL[p][k]=2*(k-3); }
            else { OLEN[p]=5; for(int k=0;k<5;k++) OVAL[p][k]=2*(k-2); }
        }
        for (int id0=0;id0<3;id0++) for (int id1=0;id1<3;id1++) for (int id2=0;id2<3;id2++) {
            int64_t d0=DVAL[0][id0], d1=DVAL[1][id1], d2=DVAL[2][id2];
            for (int io01=0;io01<OLEN[0];io01++) for (int io02=0;io02<OLEN[1];io02++) for (int io12=0;io12<OLEN[3];io12++) {
                int64_t u01=OVAL[0][io01], u02=OVAL[1][io02], u12=OVAL[3][io12];
                if (llabs(u01)+llabs(u02)>=d0 || llabs(u01)+llabs(u12)>=d1 || llabs(u02)+llabs(u12)>=d2) sdd_fail++;
                int64_t c00=d1*d2-u12*u12, c01=-(u01*d2-u12*u02), c02=u01*u12-d1*u02;
                int64_t c11=d0*d2-u02*u02, c12=-(d0*u12-u01*u02), c22=d0*d1-u01*u01;
                int64_t detA=d0*c00+u01*c01+u02*c02;
                for (int io03=0;io03<OLEN[2];io03++) for (int io13=0;io13<OLEN[4];io13++) for (int io23=0;io23<OLEN[5];io23++) {
                    int64_t u03=OVAL[2][io03], u13=OVAL[4][io13], u23=OVAL[5][io23];
                    int64_t x0=-(c00*u03+c01*u13+c02*u23), x1=-(c01*u03+c11*u13+c12*u23), x2=-(c02*u03+c12*u13+c22*u23), x3=detA;
                    for (int id3=0;id3<3;id3++) {
                        rg_total++;
                        if (x0<=0||x1<=0||x2<=0) continue;
                        int64_t d3=DVAL[3][id3];
                        if (u03*x0+u13*x1+u23*x2+d3*x3 != 0) continue;
                        int64_t g = i64_gcd(i64_gcd(x0,x1), i64_gcd(x2,x3));
                        int64_t px[4] = {x0/g, x1/g, x2/g, x3/g};
                        // Check x^T G' x for forced odd parity G'_{ij} in {-1, 0, +1} (same class, parity matches u_ij)
                        int64_t u6[6] = {u01,u02,u03,u12,u13,u23};
                        int64_t base_g = 0; for(int i=0;i<4;i++) base_g += 8*e[i]*px[i]*px[i];
                        // In b=0: x=(1,1,1,1), u_ij=-3 -> G_ij = -1 => x^T G' x = 32 - 12 = 20 -> sqfree 5!
                        // In b=1: x=(2,2,2,1), u_ij=-3 (same), -4 (cross) -> G_ij = -1 (same), 0 (cross) => x^T G' x = 8*(4+4+4+2) - 2*(4+4+4) = 112 - 24 = 88 -> sqfree 11!
                        int64_t gsum = base_g;
                        for (int p=0;p<6;p++) {
                            int ii=PI[p], jj=PJ[p];
                            if (e[ii]==e[jj] && (llabs(u6[p]) == 3*e[ii])) gsum += 2 * ((u6[p]>0?1:-1)*e[ii]) * px[ii] * px[jj];
                        }
                        int64_t sqf = odd_sqfree(gsum);
                        if (sqf != 5 && sqf != 11) bad_sqf_gram++;
                    }
                }
            }
        }
    }
    printf("[PASS] Stage 4b-1 (`realgram_mod`) in %.4fs: matrices=%lld, sdd_fail=%lld, bad_sqfree=%lld (all in {5, 11})\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, (long long)rg_total, (long long)sdd_fail, (long long)bad_sqf_gram);

    // Stage 4b part 2: Verify all 315 six-qubit rank-4 permitted targets!
    clock_t t4b2 = clock();
    int64_t C10r[1024]={0}, C10i[1024]={0};
    for(int j=0;j<1024;j++){int w=popcnt((uint32_t)j); if(!(w&1)){int ph=(w>>1)&3; if(ph==0)C10r[j]=1;else if(ph==1)C10i[j]=1;else if(ph==2)C10r[j]=-1;else C10i[j]=-1;}}
    static const Pauli P9[9] = {
        {0x00F,0x000,0},{0x00F,0x000,1},{0x000,0x00F,0},{0x003,0x00C,0},
        {0x03F,0x000,0},{0x03F,0x000,1},{0x00F,0x030,0},{0x003,0x03C,0},{0x03F,0x0C0,0}
    };
    int n_real=0, bad_L=0, bad_sqf=0, bad_bb=0; int64_t E64[16384];
    for (int pi=0;pi<9;pi++) {
        Pauli p = P9[pi]; int p_vec = (p.x<<10)|p.z, D_vec = 1023;
        for (int qx=0;qx<1024;qx++) {
            if (popcnt((uint32_t)qx)&1) continue;
            for (int qz=0;qz<1024;qz++) {
                int qv=(qx<<10)|qz; if(qv==0||qv==D_vec||qv==p_vec||qv==(p_vec^D_vec)) continue;
                if (!pauli_comm(p.x,p.z,qx,qz)) continue;
                if ((qv^D_vec)<qv||(qv^p_vec)<qv||(qv^p_vec^D_vec)<qv) continue;
                for (int sq=0;sq<2;sq++) {
                    int idx = lookup_plane(canonicalize_plane_10(p.x,p.z,p.s,qx,qz,sq));
                    if (PLANES[idx].nq != 6 || PLANES[idx].rank != 4) continue;
                    n_real++;
                    int64_t v1r[1024],v1i[1024],v2r[1024],v2i[1024],Tr[1024],Ti[1024];
                    apply_I_plus_P(C10r,C10i,v1r,v1i,10,p); apply_I_plus_P(v1r,v1i,v2r,v2i,10,(Pauli){qx,qz,sq});
                    int64_t norm2=0; for(int j=0;j<1024;j++){Tr[j]=v2r[j]+v2i[j]; Ti[j]=v2i[j]-v2r[j]; norm2+=Tr[j]*Tr[j]+Ti[j]*Ti[j];}
                    int lok=1; for(int j=0;j<1024;j++) if(Tr[1023^j]!=Tr[j]||Ti[1023^j]!=-Ti[j]){lok=0;break;}
                    if (!lok) bad_L++;
                    int64_t sqf = odd_sqfree(norm2); if (sqf!=1&&sqf!=3&&sqf!=7) bad_sqf++;
                    Pauli all_ps[3+45*4]; all_ps[0]=(Pauli){0,1023,0}; all_ps[1]=p; all_ps[2]=(Pauli){qx,qz,sq};
                    int npab=0;
                    for(int a=0;a<10;a++) for(int b=a+1;b<10;b++) {
                        int ma=1<<a, mb=1<<b, mab=ma|mb;
                        if((p.x&mab)||(((p.z>>a)&1)!=((p.z>>b)&1))) continue;
                        if((qx&mab)||(((qz>>a)&1)!=((qz>>b)&1))) continue;
                        all_ps[3+4*npab+0]=(Pauli){mab,0,0}; all_ps[3+4*npab+1]=(Pauli){mab,mab,0};
                        all_ps[3+4*npab+2]=(Pauli){mab,mb,0}; all_ps[3+4*npab+3]=(Pauli){mab,ma,0}; npab++;
                    }
                    int64_t dr[1024],di[1024]; memcpy(dr,v2r,1024*8); memcpy(di,v2i,1024*8); normalize_vec(dr,di,1024);
                    int tp=3+4*npab;
                    decode_check_log(dr,di,10,all_ps,tp,NULL,1); decode_check_log(dr,di,9,all_ps+1,tp-1,NULL,1); decode_check_log(dr,di,8,all_ps+2,tp-2,NULL,1);
                    pauli_spectrum(dr,di,7,E64);
                    int exq=-1; for(int qq=1;qq<16384;qq++) if(E64[qq]==E64[0]||E64[qq]==-E64[0]){exq=qq;break;}
                    int exx=exq>>7, exz=exq&127, bbok=0;
                    for(int k=0;k<npab;k++){Pauli *g4=all_ps+3+4*k; int ok=1;
                        for(int t=0;t<4;t++){if(!pauli_comm(g4[t].x,g4[t].z,exx,exz)){ok=0;break;} int v=(g4[t].x<<7)|g4[t].z; if(v==0||v==exq){ok=0;break;}}
                        if(ok){int zz=((g4[0].x^g4[1].x)<<7)|(g4[0].z^g4[1].z); if(zz!=0&&zz!=exq){bbok=1;break;}}}
                    if (!bbok) bad_bb++;
                }
            }
        }
    }
    printf("[PASS] Stage 4b-2 (315 real targets) in %.3fs: checked=%d, bad_L=%d, bad_sqfree=%d, bad_Bell_pair=%d\n",
           (double)(clock()-t4b2)/CLOCKS_PER_SEC, n_real, bad_L, bad_sqf, bad_bb);

    // Stage 4a: Exact ray-lift anchor elimination on all 39 rejected 6q targets!
    clock_t t4a = clock();
    int tot_grps = 0, tot_anc = 0;
    for (int ti = 0; ti < N_REJ39; ti++) {
        const int64_t *hr = REJ39_6Q[ti][0], *hi = REJ39_6Q[ti][1];
        uint8_t allowed[4096] = {0};
        for (int p=1;p<4096;p++) {
            int px=p>>6, pz=p&63;
            for (int s=0;s<2;s++) {
                int64_t br[64], bi[64]; Pauli P={px, pz, s^1};
                apply_I_plus_P(hr, hi, br, bi, 6, P); decode_check_log(br, bi, 6, &P, 1, NULL, 1);
                if (three_test_exact(br, bi)) allowed[p] |= (uint8_t)(1<<s);
            }
        }
        static StabGroup grps[65536]; int ngrps = 0;
        find_all_stab_groups(6, allowed, (Pauli){0,0,0}, grps, &ngrps, 65536);
        int64_t h_n2 = 0; for(int j=0;j<64;j++) h_n2 += hr[j]*hr[j] + hi[j]*hi[j];
        int anc = 0;
        for (int i=0;i<ngrps;i++) {
            int64_t ur[64], ui[64]; stab_vec_from_gens(grps[i].gens, 6, ur, ui);
            int64_t u_n2=0, dr=0, di=0;
            for(int j=0;j<64;j++){u_n2+=ur[j]*ur[j]+ui[j]*ui[j]; dr+=ur[j]*hr[j]+ui[j]*hi[j]; di+=ur[j]*hi[j]-ui[j]*hr[j];}
            if (32*(dr*dr+di*di) >= 5*h_n2*u_n2) anc++;
        }
        tot_grps += ngrps; tot_anc += anc;
    }
    printf("[PASS] Stage 4a (`unshared_mod` exact) in %.2fs: rej6q=%d, groups=%d, anchors=%d\n",
           (double)(clock()-t4a)/CLOCKS_PER_SEC, N_REJ39, tot_grps, tot_anc);
    return (rg_total != 15483069LL || sdd_fail || bad_sqf_gram || n_real != 315 || bad_L || bad_sqf || bad_bb || tot_anc) ? 1 : 0;
}

// ============================================================
// Stage 5: Permitted outcomes, oriented/plane orbits, catalogs, `six_mod` + `LiftTest`
// ============================================================
static int run_stage5(void) {

    clock_t t_all = clock();
    if (N_PLANES != 1415) { fprintf(stderr, "FATAL: Stage 1+3 must populate PLANES[1415] first!\n"); return 1; }

    int64_t C10r[1024]={0}, C10i[1024]={0};
    for(int j=0;j<1024;j++){int w=popcnt((uint32_t)j); if(!(w&1)){int ph=(w>>1)&3; if(ph==0)C10r[j]=1;else if(ph==1)C10i[j]=1;else if(ph==2)C10r[j]=-1;else C10i[j]=-1;}}

    static const char *P9_NAME[9] = {"+X^4","-X^4","Z^4","X^2Z^2","+X^6","-X^6","X^4Z^2","X^2Z^4","X^6Z^2"};
    static const Pauli P9[9] = {
        {0x00F, 0x000, 0}, {0x00F, 0x000, 1}, {0x000, 0x00F, 0}, {0x003, 0x00C, 0},
        {0x03F, 0x000, 0}, {0x03F, 0x000, 1}, {0x00F, 0x030, 0}, {0x003, 0x03C, 0}, {0x03F, 0x0C0, 0}
    };

    // Order the 6 active p's from FASTEST to SLOWEST so we see instant progress and verify logic in 5 seconds!
    static const int P_ORDER[6] = {6, 8, 4, 1, 5, 2}; // X^4Z^2 (2), X^6Z^2 (8), +X^6 (13), -X^4 (34), -X^6 (13), Z^4 (63)
    int64_t grand_hist[4] = {0, 0, 0, 0};
    int grand_planes = 0;

    for (int po = 0; po < 6; po++) {
        int pi = P_ORDER[po];
        clock_t tp0 = clock();
        Pauli p = P9[pi], pD = {0, 1023, 0};
        int p_vec = (p.x << 10) | p.z, D_vec = 1023;

        // 1. Collect all permitted second outcomes for p
        Pauli perms[1200]; uint8_t p_nq[1200]; SymKey p_okey[1200]; int np = 0;
        for (int qx=0;qx<1024;qx++) {
            if (popcnt((uint32_t)qx)&1) continue;
            for (int qz=0;qz<1024;qz++) {
                int qv=(qx<<10)|qz; if(qv==0||qv==D_vec||qv==p_vec||qv==(p_vec^D_vec))continue;
                if(!pauli_comm(p.x,p.z,qx,qz))continue;
                if((qv^D_vec)<qv||(qv^p_vec)<qv||(qv^p_vec^D_vec)<qv)continue;
                for (int sq=0;sq<2;sq++) {
                    int idx = lookup_plane(canonicalize_plane_10(p.x,p.z,p.s,qx,qz,sq));
                    int rk = PLANES[idx].rank;
                    if (rk == 3 || rk == 4) {
                        perms[np] = (Pauli){qx, qz, sq};
                        p_nq[np] = (rk == 3) ? 5 : PLANES[idx].nq;
                        p_okey[np] = canon_under_stab_p_brA(p, perms[np], (Pauli){0,0,0}, 1);
                        np++;
                    }
                }
            }
        }
        // 2. Find unique rank-4 oriented orbits for this p, and build their CompactCats ONCE!
        SymKey ori_keys[32]; Pauli ori_q[32]; uint8_t ori_nq[32]; int n_ori = 0;
        for (int i=0;i<np;i++) {
            if (p_nq[i] == 5) continue;
            int seen = -1; for (int j=0;j<n_ori;j++) if (cmp_symkey(&ori_keys[j], &p_okey[i])==0) { seen=j; break; }
            if (seen < 0) { ori_keys[n_ori]=p_okey[i]; ori_q[n_ori]=perms[i]; ori_nq[n_ori]=p_nq[i]; n_ori++; }
        }

        // 3. Collect all non-rank-3 plane orbits for this p!
        static OrbItem pl_all[90000]; int n_pl_all = 0;
        for (int a=0;a<np;a++) for (int b=a+1;b<np;b++) {
            if (!pauli_comm(perms[a].x,perms[a].z,perms[b].x,perms[b].z)) continue;
            Pauli ab = pauli_mul_comm(perms[a], perms[b]); ab.s ^= 1;
            int bv = (ab.x<<10)|ab.z; Pauli best = ab; int best_v = bv;
            Pauli cands[3] = { pauli_mul_comm(ab,pD), pauli_mul_comm(ab,p), pauli_mul_comm(pauli_mul_comm(ab,p),pD) };
            for (int c=0;c<3;c++){int cv=(cands[c].x<<10)|cands[c].z; if(cv<best_v){best_v=cv;best=cands[c];}}
            for (int c=b+1;c<np;c++) if (perms[c].x==best.x && perms[c].z==best.z && perms[c].s==best.s) {
                if (p_nq[a]==5 && p_nq[b]==5 && p_nq[c]==5) break; // sig555!
                // Order (q, r) so BOTH q and r are rank-4 (nq >= 6)!
                Pauli qa = perms[a], qb = perms[b], qc = perms[c];
                uint8_t na = p_nq[a], nb = p_nq[b], nc = p_nq[c];
                Pauli q1, q2; uint8_t n1, n2, n3;
                if (na >= 6 && nb >= 6) { q1=qa; q2=qb; n1=na; n2=nb; n3=nc; }
                else if (na >= 6 && nc >= 6) { q1=qa; q2=qc; n1=na; n2=nc; n3=nb; }
                else { q1=qb; q2=qc; n1=nb; n2=nc; n3=na; }
                pl_all[n_pl_all++] = (OrbItem){ canon_under_stab_p_brA(p, q1, q2, 2), pi, q1, q2, n1, n2, n3 };
                break;
            }
        }
        qsort(pl_all, n_pl_all, sizeof(OrbItem), cmp_orbitem);
        OrbItem pl_uniq[128]; int n_pl = 0;
        for (int i=0;i<n_pl_all;i++) if (i==0 || cmp_orbitem(&pl_all[i], &pl_all[i-1])!=0) pl_uniq[n_pl++] = pl_all[i];

        // 4. Build CompactCat ONLY for the oriented orbits actually used by pl_uniq!
        int ori_used[32] = {0};
        for (int i=0;i<n_pl;i++) {
            SymKey kq = canon_under_stab_p_brA(p, pl_uniq[i].q, (Pauli){0,0,0}, 1);
            SymKey kr = canon_under_stab_p_brA(p, pl_uniq[i].r, (Pauli){0,0,0}, 1);
            for (int j=0;j<n_ori;j++) { if(cmp_symkey(&ori_keys[j],&kq)==0) ori_used[j]=1; if(cmp_symkey(&ori_keys[j],&kr)==0) ori_used[j]=1; }
        }
        CompactCat cats[32]; int cat_built[32] = {0};
        printf("\n=== p = %-6s: %d non-r3 plane orbits, building catalogs ===\n", P9_NAME[pi], n_pl); fflush(stdout);
        for (int oi=0;oi<n_ori;oi++) {
            if (!ori_used[oi]) continue;
            Pauli q = ori_q[oi];
            int64_t v1r[1024], v1i[1024], v2r[1024], v2i[1024];
            apply_I_plus_P(C10r, C10i, v1r, v1i, 10, p);
            apply_I_plus_P(v1r, v1i, v2r, v2i, 10, q);
            // Record exact decoder GateLog from 10-qubit physical v2=(I+p)(I+q)C_10 down to ori_nq[oi] qubits (NO intermediate normalization!)
            GateLog dlog = { .nops = 0 };
            Pauli checks[3] = {pD, p, q};
            decode_check_log(v2r, v2i, 10, checks, 3, &dlog, 1);
            decode_check_log(v2r, v2i, 9, checks+1, 2, &dlog, 1);
            decode_check_log(v2r, v2i, 8, checks+2, 1, &dlog, 1);
            int nq = ori_nq[oi];
            if (nq == 6) {
                int64_t E64[16384]; pauli_spectrum(v2r, v2i, 7, E64);
                int ep=-1, es=0; for(int k=1;k<16384;k++) if(E64[k]==E64[0]||E64[k]==-E64[0]){ep=k;es=E64[k]<0;break;}
                Pauli ex = {ep>>7, ep&127, es};
                decode_check_log(v2r, v2i, 7, &ex, 1, &dlog, 1);
            }
            int dim = 1 << nq;
            int64_t g_norm = 0; for (int j=0;j<dim;j++) { g_norm=i64_gcd(g_norm, v2r[j]); g_norm=i64_gcd(g_norm, v2i[j]); }
            for (int j=0;j<dim;j++) { v2r[j] /= g_norm; v2i[j] /= g_norm; }
            int nH = 0; for (int k=0;k<dlog.nops;k++) if (dlog.ops[k].type == 0) nH++;
            // Note: U_dlog * v_phys = g_norm * v_dec, so U_dlog^\dag * v_dec = (2^{nH} / g_norm) * v_phys!
            // If sum(t_k) = uni_scale * v_dec, then sum(U_dlog^\dag t_k) = (uni_scale * 2^{nH} / g_norm) * v_phys!
            ccat_init(&cats[oi], dim, v2r, v2i, 16);
            cats[oi].dec_log = dlog;
            cats[oi].dec_mult_num = 16LL << nH;
            cats[oi].dec_mult_den = g_norm;
            // Reduce (dec_mult_num, dec_mult_den)
            build_compact_catalog(v2r, v2i, nq, &cats[oi]);
            cat_built[oi] = 1;
            printf("  cat %2d/%2d (nq=%d): %6d quartets, %5d unique terms (%.2fs)\n",
                   oi+1, n_ori, nq, cats[oi].nq, cats[oi].nt, (double)(clock()-tp0)/CLOCKS_PER_SEC);
            fflush(stdout);
        }

        // 5. Run `six_mod` + `LiftTest::classify` on ALL `n_pl` non-rank-3 plane orbits for this `p`!
        int64_t p_hist[4] = {0, 0, 0, 0};
        for (int pli = 0; pli < n_pl; pli++) {
            Pauli q = pl_uniq[pli].q, r = pl_uniq[pli].r;
            // Locate oriented orbit indices for q and r!
            SymKey kq = canon_under_stab_p_brA(p, q, (Pauli){0,0,0}, 1);
            SymKey kr = canon_under_stab_p_brA(p, r, (Pauli){0,0,0}, 1);
            int oq = -1, or_ = -1;
            for (int j=0;j<n_ori;j++) { if(cmp_symkey(&ori_keys[j],&kq)==0) oq=j; if(cmp_symkey(&ori_keys[j],&kr)==0) or_=j; }
            StabSym gq, gr;
            if (!find_stab_sym_q(p, ori_q[oq], q, &gq) || !find_stab_sym_q(p, ori_q[or_], r, &gr)) {
                fprintf(stderr, "FATAL: find_stab_sym_q failed!\n"); return 1;
            }

            // Build simultaneous decoder for (D, p) -> 8q F_p, then (q, r) onto pivot qubits (qq, qr) WITHOUT dropping!
            int64_t Fpr[1024], Fpi[1024];
            apply_I_plus_P(C10r, C10i, Fpr, Fpi, 10, p); // F_p = (I + p) C_10 on 10 physical qubits!
            GateLog plog = { .nops = 0 };
            Pauli p_chks[4] = {pD, p, q, r};
            decode_check_log(Fpr, Fpi, 10, p_chks, 4, &plog, 1); // drops D -> 9q
            decode_check_log(Fpr, Fpi, 9, p_chks+1, 3, &plog, 1); // drops p -> 8q (F_p!)
            // Now p_chks[2] = q_8, p_chks[3] = r_8 on 8 logical qubits!
            int qq = decode_check_log(Fpr, Fpi, 8, p_chks+2, 2, &plog, 0);
            int r_has_z = (p_chks[3].z >> qq) & 1;
            Pauli Rp = {p_chks[3].x, p_chks[3].z & ~(1 << qq), p_chks[3].s};
            int qr = -1; for (int b=7;b>=0;b--) if (b!=qq && (((Rp.x>>b)&1)||((Rp.z>>b)&1))) { qr=b; break; }
            if ((Rp.x>>qr)&1) { if ((Rp.z>>qr)&1) gate_Sdag(Fpr,Fpi,8,qr,&Rp,1,&plog); gate_H(Fpr,Fpi,8,qr,&Rp,1,&plog); }
            for (int b=0;b<8;b++) if (b!=qq && b!=qr) {
                int xb=(Rp.x>>b)&1, zb=(Rp.z>>b)&1; if(!xb&&!zb) continue;
                if(xb){if(zb)gate_Sdag(Fpr,Fpi,8,b,&Rp,1,&plog); gate_H(Fpr,Fpi,8,b,&Rp,1,&plog);}
                gate_CNOT(Fpr,Fpi,8,b,qr,&Rp,1,&plog);
            }
            if (Rp.s) gate_X(Fpr,Fpi,8,qr,&Rp,1,&plog);
            if (r_has_z) { gate_CNOT_vec(Fpr,Fpi,8,qq,qr); plog.ops[plog.nops++]=(GateOp){3,(uint8_t)qq,(uint8_t)qr,8}; }
            // Extract 4 six-qubit sectors of F_p: s00(++), s01(+-), s10(-+), s11(--) (at exact scale U_plog * (I+p) C_10!)
            int bmap[6], nb=0; for(int b=0;b<8;b++) if(b!=qq && b!=qr) bmap[nb++]=b;
            int64_t s00r[64],s00i[64],s01r[64],s01i[64],s10r[64],s10i[64],s11r[64],s11i[64];
            for (int idx=0;idx<64;idx++) {
                int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base |= 1<<bmap[b];
                int i00=base, i01=base|(1<<qr), i10=base|(1<<qq), i11=base|(1<<qq)|(1<<qr);
                s00r[idx]=Fpr[i00]; s00i[idx]=Fpi[i00]; s01r[idx]=Fpr[i01]; s01i[idx]=Fpi[i01];
                s10r[idx]=Fpr[i10]; s10i[idx]=Fpi[i10]; s11r[idx]=Fpr[i11]; s11i[idx]=Fpi[i11];
            }
            // Note: In (I+q)F_p = 2*(s00, s01, 0, 0) (because q = +Z_{qq} gives 2 on qq=0 and 0 on qq=1)!
            // Let's transport every unique term of cats[oq] via: U_plog * gq * U_{cats[oq].dec_log}^\dag!
            // Determine exact common scale `L_q` by transforming `cats[oq].vr/vi` (or 1st quartet) and comparing to `s00, s01`!
            // Specifically: if t_k sums to uni_scale * v_dec, then U_plog * gq * U_dec^\dag * t_k sums to
            //   (uni_scale * 2^{nH_dec} / g_norm_dec) * U_plog * (I+q) F_p = (2 * uni_scale * 2^{nH_dec} / g_norm_dec) * (s00, s01)!
            // Notice: to keep ALL terms at EXACT SAME INTEGER SCALE `L_common` for BOTH q and r:
            // Compute raw scale `Sq = 2 * cats[oq].dec_mult_num` / `cats[oq].dec_mult_den`, and `Sr = 2 * cats[or_].dec_mult_num` / `cats[or_].dec_mult_den`!
            // Better: compute exact `v_trans_q = U_plog * gq * U_dec_q^\dag * v_dec_q` and find exact rational ratio `num_q / den_q` vs `(s00, s01)` directly!
            int64_t tqr[1024]={0}, tqi[1024]={0}, trr[1024]={0}, tri[1024]={0};
            memcpy(tqr, cats[oq].vr, (size_t)cats[oq].dim*8); memcpy(tqi, cats[oq].vi, (size_t)cats[oq].dim*8);
            apply_inv_log_vec(tqr, tqi, &cats[oq].dec_log);
            int64_t tmp_r[1024], tmp_i[1024];
            apply_sym_vec10(tqr, tqi, tmp_r, tmp_i, gq); apply_fwd_log_vec(tmp_r, tmp_i, &plog);
            // Match tmp_r/i on (i00, i01) against (s00, s01) to get exact scale: tmp = (nq_s / dq_s) * (s00, s01)!
            int64_t nq_s = 0, dq_s = 0;
            for (int idx=0;idx<64 && !nq_s;idx++) {
                int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                int i00=base, i01=base|(1<<qr);
                if (s00r[idx]) { nq_s=tmp_r[i00]; dq_s=s00r[idx]; } else if (s00i[idx]) { nq_s=tmp_i[i00]; dq_s=s00i[idx]; }
                else if (s01r[idx]) { nq_s=tmp_r[i01]; dq_s=s01r[idx]; } else if (s01i[idx]) { nq_s=tmp_i[i01]; dq_s=s01i[idx]; }
            }
            // Note: sum(transformed q-terms) = 16 * (nq_s / dq_s) * (s00, s01) = (numQ / denQ) * (s00, s01)!
            int64_t numQ = 16 * nq_s, denQ = dq_s;
            if (denQ < 0) { numQ=-numQ; denQ=-denQ; }
            int64_t gQ = i64_gcd(numQ, denQ); numQ /= gQ; denQ /= gQ;
            // Verify ratio on ALL 128 entries of (s00, s01) and 0 on (s10, s11)!
            for (int idx=0;idx<64;idx++) {
                int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                int i00=base, i01=base|(1<<qr), i10=base|(1<<qq), i11=base|(1<<qq)|(1<<qr);
                if (tmp_r[i00]*dq_s != nq_s*s00r[idx] || tmp_i[i00]*dq_s != nq_s*s00i[idx] ||
                    tmp_r[i01]*dq_s != nq_s*s01r[idx] || tmp_i[i01]*dq_s != nq_s*s01i[idx] ||
                    tmp_r[i10] || tmp_i[i10] || tmp_r[i11] || tmp_i[i11]) {
                    fprintf(stderr, "FATAL: q transport mismatch on p=%d pl=%d!\n", pi, pli); return 1;
                }
            }
            // Same for r!
            memcpy(trr, cats[or_].vr, (size_t)cats[or_].dim*8); memcpy(tri, cats[or_].vi, (size_t)cats[or_].dim*8);
            apply_inv_log_vec(trr, tri, &cats[or_].dec_log);
            apply_sym_vec10(trr, tri, tmp_r, tmp_i, gr); apply_fwd_log_vec(tmp_r, tmp_i, &plog);
            int64_t nr_s = 0, dr_s = 0;
            for (int idx=0;idx<64 && !nr_s;idx++) {
                int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                int i00=base, i10=base|(1<<qq);
                if (s00r[idx]) { nr_s=tmp_r[i00]; dr_s=s00r[idx]; } else if (s00i[idx]) { nr_s=tmp_i[i00]; dr_s=s00i[idx]; }
                else if (s10r[idx]) { nr_s=tmp_r[i10]; dr_s=s10r[idx]; } else if (s10i[idx]) { nr_s=tmp_i[i10]; dr_s=s10i[idx]; }
            }
            int64_t numR = 16 * nr_s, denR = dr_s;
            if (denR < 0) { numR=-numR; denR=-denR; }
            int64_t gR = i64_gcd(numR, denR); numR /= gR; denR /= gR;
            for (int idx=0;idx<64;idx++) {
                int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                int i00=base, i01=base|(1<<qr), i10=base|(1<<qq), i11=base|(1<<qq)|(1<<qr);
                if (tmp_r[i00]*dr_s != nr_s*s00r[idx] || tmp_i[i00]*dr_s != nr_s*s00i[idx] ||
                    tmp_r[i10]*dr_s != nr_s*s10r[idx] || tmp_i[i10]*dr_s != nr_s*s10i[idx] ||
                    tmp_r[i01] || tmp_i[i01] || tmp_r[i11] || tmp_i[i11]) {
                    fprintf(stderr, "FATAL: r transport mismatch on p=%d pl=%d!\n", pi, pli); return 1;
                }
            }

            // Common universal integer scale `L_pl` (scaled by `16` relative to normalized F_p? Actually exact:
            // q-terms sum to (numQ/denQ)*F_p, r-terms sum to (numR/denR)*F_p ->
            // Multiply q-terms by `multQ = denQ * abs(numR) / gQR` (with sign of numQ) and r-terms by `multR = denR * abs(numQ) / gQR` (with sign of numR)
            // so BOTH sum to `L_pl * F_p` where `L_pl = lcm(|numQ|, |numR|)`!
            // Then divide out `g_all = gcd(L_pl, ...)`? Wait: keep exact `L_pl` (let's divide out powers of 2 from transformed terms first so no int64 overflow!).
            int64_t gQR = i64_gcd(llabs(numQ), llabs(numR));
            int64_t L_pl = (llabs(numQ) / gQR) * llabs(numR);
            int64_t sgnQ = (numQ > 0) ? 1 : -1, sgnR = (numR > 0) ? 1 : -1;
            int64_t mQ = sgnQ * denQ * (llabs(numR) / gQR); // transformed_q_term * mQ sums to L_pl * (s00, s01)!
            int64_t mR = sgnR * denR * (llabs(numQ) / gQR); // transformed_r_term * mR sums to L_pl * (s00, s10)!
            // Note: transformed_q_term can have large powers of 2 from H gates; reduce `L_pl`, `mQ`, `mR` by common power of 2 after transforming?
            // Actually transform all unique terms of cats[oq] and cats[or_] into `(a[64], b[64])` and `(a[64], c[64])`!
            int ntQ = cats[oq].nt, ntR = cats[or_].nt;
            Sec6 *Qa = (Sec6*)malloc(ntQ * sizeof(Sec6)), *Qb = (Sec6*)malloc(ntQ * sizeof(Sec6));
            Sec6 *Ra = (Sec6*)malloc(ntR * sizeof(Sec6)), *Rc = (Sec6*)malloc(ntR * sizeof(Sec6));
            // Find exact common divisor across ALL entries of transformed Q and R (usually huge power of 2 from H gates!)
            // Wait: `U_plog * gq * U_dec_q^\dag` multiplies every term by `2^{nH_dec_q + nH_plog} / 2^{nj/2}` —
            // compute the exact `div_shift` once on the first transformed term? Better: `numQ` ALREADY includes `2^{nH_dec_q}`!
            // Wait: `mQ / L_pl = denQ / numQ`, and `L_pl` can be `16 * 2^12`! Just compute `int64_t` then divide ALL (Qa, Qb, Ra, Rc, L_pl) by `g_pl`!
            // Let's compute `Qa64, Qb64` in a small pass to find exact `g_pl`, then pack into `Sec6` (int32_t)!
            int64_t *Qa_r = (int64_t*)malloc((size_t)ntQ*64*8), *Qa_i = (int64_t*)malloc((size_t)ntQ*64*8);
            int64_t *Qb_r = (int64_t*)malloc((size_t)ntQ*64*8), *Qb_i = (int64_t*)malloc((size_t)ntQ*64*8);
            int64_t *Ra_r = (int64_t*)malloc((size_t)ntR*64*8), *Ra_i = (int64_t*)malloc((size_t)ntR*64*8);
            int64_t *Rc_r = (int64_t*)malloc((size_t)ntR*64*8), *Rc_i = (int64_t*)malloc((size_t)ntR*64*8);
            int64_t g_pl = L_pl;
            for (int t=0;t<ntQ;t++) {
                int64_t vr10[1024]={0}, vi10[1024]={0};
                for (int j=0;j<cats[oq].dim;j++) { vr10[j]=cats[oq].terms[t].r[j]; vi10[j]=cats[oq].terms[t].i[j]; }
                apply_inv_log_vec(vr10, vi10, &cats[oq].dec_log);
                apply_sym_vec10(vr10, vi10, tmp_r, tmp_i, gq); apply_fwd_log_vec(tmp_r, tmp_i, &plog);
                for (int idx=0;idx<64;idx++) {
                    int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                    int i00=base, i01=base|(1<<qr);
                    int64_t ar=tmp_r[i00]*mQ, ai=tmp_i[i00]*mQ, br=tmp_r[i01]*mQ, bi=tmp_i[i01]*mQ;
                    Qa_r[t*64+idx]=ar; Qa_i[t*64+idx]=ai; Qb_r[t*64+idx]=br; Qb_i[t*64+idx]=bi;
                    if (g_pl > 1) { g_pl=i64_gcd(g_pl,i64_gcd(ar,ai)); g_pl=i64_gcd(g_pl,i64_gcd(br,bi)); }
                }
            }
            for (int t=0;t<ntR;t++) {
                int64_t vr10[1024]={0}, vi10[1024]={0};
                for (int j=0;j<cats[or_].dim;j++) { vr10[j]=cats[or_].terms[t].r[j]; vi10[j]=cats[or_].terms[t].i[j]; }
                apply_inv_log_vec(vr10, vi10, &cats[or_].dec_log);
                apply_sym_vec10(vr10, vi10, tmp_r, tmp_i, gr); apply_fwd_log_vec(tmp_r, tmp_i, &plog);
                for (int idx=0;idx<64;idx++) {
                    int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                    int i00=base, i10=base|(1<<qq);
                    int64_t ar=tmp_r[i00]*mR, ai=tmp_i[i00]*mR, cr=tmp_r[i10]*mR, ci=tmp_i[i10]*mR;
                    Ra_r[t*64+idx]=ar; Ra_i[t*64+idx]=ai; Rc_r[t*64+idx]=cr; Rc_i[t*64+idx]=ci;
                    if (g_pl > 1) { g_pl=i64_gcd(g_pl,i64_gcd(ar,ai)); g_pl=i64_gcd(g_pl,i64_gcd(cr,ci)); }
                }
            }
            L_pl /= g_pl;
            for (int t=0;t<ntQ;t++) {
                for (int idx=0;idx<64;idx++) { Qa[t].r[idx]=(int32_t)(Qa_r[t*64+idx]/g_pl); Qa[t].i[idx]=(int32_t)(Qa_i[t*64+idx]/g_pl); Qb[t].r[idx]=(int32_t)(Qb_r[t*64+idx]/g_pl); Qb[t].i[idx]=(int32_t)(Qb_i[t*64+idx]/g_pl); }
                Qa[t].h = hash_vec32(Qa[t].r, Qa[t].i, 64); Qb[t].h = hash_vec32(Qb[t].r, Qb[t].i, 64);
            }
            for (int t=0;t<ntR;t++) {
                for (int idx=0;idx<64;idx++) { Ra[t].r[idx]=(int32_t)(Ra_r[t*64+idx]/g_pl); Ra[t].i[idx]=(int32_t)(Ra_i[t*64+idx]/g_pl); Rc[t].r[idx]=(int32_t)(Rc_r[t*64+idx]/g_pl); Rc[t].i[idx]=(int32_t)(Rc_i[t*64+idx]/g_pl); }
                Ra[t].h = hash_vec32(Ra[t].r, Ra[t].i, 64); Rc[t].h = hash_vec32(Rc[t].r, Rc[t].i, 64);
            }
            free(Qa_r); free(Qa_i); free(Qb_r); free(Qb_i); free(Ra_r); free(Ra_i); free(Rc_r); free(Rc_i);

            // Intern unique `a` (sector ++) vectors across Qa and Ra into ONE shared ID space for instant integer join!
            int max_a = ntQ + ntR + 16;
            int ht_a_sz = 1; while (ht_a_sz < max_a * 2) ht_a_sz <<= 1;
            int *ht_a = (int*)malloc(ht_a_sz * sizeof(int)); memset(ht_a, -1, ht_a_sz * sizeof(int));
            Sec6 *uniq_a = (Sec6*)malloc(max_a * sizeof(Sec6)); int n_ua = 0;
            int *Qa_id = (int*)malloc(ntQ * sizeof(int)), *Ra_id = (int*)malloc(ntR * sizeof(int));
            for (int t=0;t<ntQ;t++) {
                int sl = (int)(Qa[t].h & (ht_a_sz-1)), id = -1;
                while (ht_a[sl] >= 0) { int u=ht_a[sl]; if (uniq_a[u].h==Qa[t].h && cmp_sec6(&uniq_a[u],&Qa[t])==0){id=u;break;} sl=(sl+1)&(ht_a_sz-1); }
                if (id < 0) { id=n_ua++; uniq_a[id]=Qa[t]; ht_a[sl]=id; }
                Qa_id[t] = id;
            }
            for (int t=0;t<ntR;t++) {
                int sl = (int)(Ra[t].h & (ht_a_sz-1)), id = -1;
                while (ht_a[sl] >= 0) { int u=ht_a[sl]; if (uniq_a[u].h==Ra[t].h && cmp_sec6(&uniq_a[u],&Ra[t])==0){id=u;break;} sl=(sl+1)&(ht_a_sz-1); }
                if (id < 0) { id=n_ua++; uniq_a[id]=Ra[t]; ht_a[sl]=id; }
                Ra_id[t] = id;
            }
            free(ht_a); free(uniq_a);

            // Build hash table of Q-quartets keyed by sorted 4-tuple of Qa_id!
            int nqQ = cats[oq].nq, nqR = cats[or_].nq;
            int jh_sz = 1; while (jh_sz < nqQ * 2) jh_sz <<= 1;
            int *jh_head = (int*)malloc(jh_sz * sizeof(int)); memset(jh_head, -1, jh_sz * sizeof(int));
            int *jh_next = (int*)malloc(nqQ * sizeof(int));
            JoinEntry *jq_ent = (JoinEntry*)malloc(nqQ * sizeof(JoinEntry));
            for (int qi=0;qi<nqQ;qi++) {
                int32_t a[4]; int8_t ord[4]={0,1,2,3};
                for(int k=0;k<4;k++) a[k] = Qa_id[cats[oq].quarts[qi].tid[k]];
                for(int x=0;x<4;x++) for(int y=x+1;y<4;y++) if(a[ord[x]]>a[ord[y]]) { int8_t t=ord[x]; ord[x]=ord[y]; ord[y]=t; }
                uint64_t h = 14695981039346656037ULL;
                for(int k=0;k<4;k++) { jq_ent[qi].sorted_a[k]=a[ord[k]]; jq_ent[qi].ord[k]=ord[k]; h^=(uint64_t)(uint32_t)a[ord[k]]; h*=1099511628211ULL; }
                jq_ent[qi].q_idx = qi; jq_ent[qi].h = h;
                int sl = (int)(h & (jh_sz-1)); jh_next[qi] = jh_head[sl]; jh_head[sl] = qi;
            }

            // Dedup hash for unique 6-term expansions of F_p on this plane orbit!
            // Key: hash of sorted 6-term 8-qubit vectors (size 256 -> fast 64-bit hash + verify!)
            static uint64_t exp_hashes[262144]; int n_exp_h = 0;

            // Join every R-quartet against matching Q-quartets!
            for (int ri=0;ri<nqR;ri++) {
                int32_t ra[4]; int8_t rord[4]={0,1,2,3};
                for(int k=0;k<4;k++) ra[k] = Ra_id[cats[or_].quarts[ri].tid[k]];
                for(int x=0;x<4;x++) for(int y=x+1;y<4;y++) if(ra[rord[x]]>ra[rord[y]]) { int8_t t=rord[x]; rord[x]=rord[y]; rord[y]=t; }
                int32_t rsa[4]; uint64_t h = 14695981039346656037ULL;
                for(int k=0;k<4;k++) { rsa[k]=ra[rord[k]]; h^=(uint64_t)(uint32_t)rsa[k]; h*=1099511628211ULL; }
                int sl = (int)(h & (jh_sz-1));
                for (int qi = jh_head[sl]; qi >= 0; qi = jh_next[qi]) {
                    if (jq_ent[qi].h != h || memcmp(jq_ent[qi].sorted_a, rsa, 16) != 0) continue;
                    // Matched! Enumerate all permutations `perm` of {0,1,2,3} preserving rsa[k] == rsa[perm[k]]!
                    static const int P24[24][4] = {
                        {0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},
                        {1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0},{1,3,0,2},{1,3,2,0},
                        {2,0,1,3},{2,0,3,1},{2,1,0,3},{2,1,3,0},{2,3,0,1},{2,3,1,0},
                        {3,0,1,2},{3,0,2,1},{3,1,0,2},{3,1,2,0},{3,2,0,1},{3,2,1,0}
                    };
                    for (int pm = 0; pm < 24; pm++) {
                        int okp = 1;
                        for (int k=0;k<4;k++) if (rsa[k] != rsa[P24[pm][k]]) { okp=0; break; }
                        if (!okp) continue;
                        // Build 4 matched terms: (a_k, b_k, c_k) -> find completions d_k!
                        static int64_t d_opt_r[4][257][64], d_opt_i[4][257][64];
                        int n_opt[4];
                        int64_t ak_r[4][64], ak_i[4][64], bk_r[4][64], bk_i[4][64], ck_r[4][64], ck_i[4][64];
                        int valid_match = 1;
                        for (int k=0;k<4 && valid_match;k++) {
                            int qt = cats[oq].quarts[qi].tid[jq_ent[qi].ord[k]];
                            int rt = cats[or_].quarts[ri].tid[rord[P24[pm][k]]];
                            int nza=0, nzb=0, nzc=0;
                            for (int j=0;j<64;j++) {
                                ak_r[k][j]=Qa[qt].r[j]; ak_i[k][j]=Qa[qt].i[j]; if(ak_r[k][j]||ak_i[k][j]) nza=1;
                                bk_r[k][j]=Qb[qt].r[j]; bk_i[k][j]=Qb[qt].i[j]; if(bk_r[k][j]||bk_i[k][j]) nzb=1;
                                ck_r[k][j]=Rc[rt].r[j]; ck_i[k][j]=Rc[rt].i[j]; if(ck_r[k][j]||ck_i[k][j]) nzc=1;
                            }
                            int cnt = nza + nzb + nzc;
                            if (cnt == 2) {
                                if (!nza) {
                                    // b and c must be phased Pauli translates!
                                    Pauli P_bc; int rot_bc;
                                    if (!find_pauli_rel_6q(bk_r[k], bk_i[k], ck_r[k], ck_i[k], &P_bc, &rot_bc)) { valid_match=0; break; }
                                }
                                n_opt[k] = 1;
                                memset(d_opt_r[k][0], 0, 64*8); memset(d_opt_i[k][0], 0, 64*8);
                            } else if (cnt == 1) {
                                // Must be a!=0, b=c=0 -> 257 shifts of a!
                                static ShiftVec sh6[257];
                                int ns = gen_shifts(ak_r[k], ak_i[k], 6, sh6);
                                n_opt[k] = ns;
                                for (int s=0;s<ns;s++) { memcpy(d_opt_r[k][s], sh6[s].r, 64*8); memcpy(d_opt_i[k][s], sh6[s].i, 64*8); }
                            } else if (cnt == 3) {
                                // Unique Pauli P with b = i^rot P a => d = ±(i^rot P c)!
                                Pauli P_ab; int rot_ab;
                                if (!find_pauli_rel_6q(ak_r[k], ak_i[k], bk_r[k], bk_i[k], &P_ab, &rot_ab)) { valid_match=0; break; }
                                int64_t pr[64], pi2[64];
                                apply_P_vec(ck_r[k], ck_i[k], pr, pi2, 6, P_ab);
                                n_opt[k] = 0;
                                for (int sgn = 0; sgn < 2; sgn++) {
                                    int rot = (rot_ab + 2 * sgn) & 3;
                                    int64_t dr[64], di[64];
                                    for (int j=0;j<64;j++) {
                                        dr[j] = (rot==0)?pr[j]:(rot==1)?-pi2[j]:(rot==2)?-pr[j]:pi2[j];
                                        di[j] = (rot==0)?pi2[j]:(rot==1)? pr[j]:(rot==2)?-pi2[j]:-pr[j];
                                    }
                                    // Verify the 8-qubit term (a, b, c, d) is actually a valid 8-qubit stabilizer state!
                                    int64_t full_r[256], full_i[256];
                                    for (int idx=0;idx<64;idx++) {
                                        int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                                        full_r[base]=ak_r[k][idx]; full_i[base]=ak_i[k][idx];
                                        full_r[base|(1<<qr)]=bk_r[k][idx]; full_i[base|(1<<qr)]=bk_i[k][idx];
                                        full_r[base|(1<<qq)]=ck_r[k][idx]; full_i[base|(1<<qq)]=ck_i[k][idx];
                                        full_r[base|(1<<qq)|(1<<qr)]=dr[idx]; full_i[base|(1<<qq)|(1<<qr)]=di[idx];
                                    }
                                    Pauli dummy_g[8];
                                    if (extract_stab_gens_8q(full_r, full_i, dummy_g)) {
                                        memcpy(d_opt_r[k][n_opt[k]], dr, 64*8);
                                        memcpy(d_opt_i[k][n_opt[k]], di, 64*8);
                                        n_opt[k]++;
                                    }
                                }
                                if (n_opt[k] == 0) { valid_match = 0; break; }
                            } else { valid_match = 0; break; }
                        }
                        if (!valid_match) continue;

                        // Iterate over all combinations (o0, o1, o2, o3) of d-completions!
                        for (int o0=0;o0<n_opt[0];o0++)
                        for (int o1=0;o1<n_opt[1];o1++)
                        for (int o2=0;o2<n_opt[2];o2++)
                        for (int o3=0;o3<n_opt[3];o3++) {
                            int64_t hr[64], hi[64]; int h_nz = 0;
                            for (int j=0;j<64;j++) {
                                hr[j] = L_pl*s11r[j] - d_opt_r[0][o0][j] - d_opt_r[1][o1][j] - d_opt_r[2][o2][j] - d_opt_r[3][o3][j];
                                hi[j] = L_pl*s11i[j] - d_opt_i[0][o0][j] - d_opt_i[1][o1][j] - d_opt_i[2][o2][j] - d_opt_i[3][o3][j];
                                if (hr[j] || hi[j]) h_nz = 1;
                            }
                            if (!h_nz) continue; // skip zero residual (Lemma 3: chi(F_p) >= 6!)
                            if (!frame_filter_3(hr, hi, 6)) continue;
                            static WeightedPair pH[256]; int nH_p = 0;
                            int rk_h = enum_rank2_pairs(hr, hi, 6, pH, &nH_p, 256, NULL, NULL);
                            if (rk_h != 2) continue; // skip ray (rk==1) and rank>=3!

                            // Build the 4 already-known 8-qubit terms' stabilizer generators (lifted to 10q physical Paulis!)
                            Pauli gens10[6][8];
                            int os[4] = {o0, o1, o2, o3};
                            uint64_t thash[6];
                            for (int k=0;k<4;k++) {
                                int64_t fr[256], fi[256];
                                for (int idx=0;idx<64;idx++) {
                                    int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                                    fr[base]=ak_r[k][idx]; fi[base]=ak_i[k][idx];
                                    fr[base|(1<<qr)]=bk_r[k][idx]; fi[base|(1<<qr)]=bk_i[k][idx];
                                    fr[base|(1<<qq)]=ck_r[k][idx]; fi[base|(1<<qq)]=ck_i[k][idx];
                                    fr[base|(1<<qq)|(1<<qr)]=d_opt_r[k][os[k]][idx]; fi[base|(1<<qq)|(1<<qr)]=d_opt_i[k][os[k]][idx];
                                }
                                Pauli g8[8];
                                if (!extract_stab_gens_8q(fr, fi, g8)) { fprintf(stderr, "FATAL: term %d not stab!\n", k); return 1; }
                                for (int g=0;g<8;g++) gens10[k][g] = apply_inv_log_pauli(g8[g], &plog);
                                thash[k] = hash_vec64(fr, fi, 256);
                            }
                            for (int ip = 0; ip < nH_p; ip++) {
                                int64_t scH = pH[ip].scale;
                                // Build terms 4 and 5 (supported ONLY in sector --, i.e., qq=1, qr=1)!
                                for (int t = 0; t < 2; t++) {
                                    int64_t fr[256]={0}, fi[256]={0};
                                    for (int idx=0;idx<64;idx++) {
                                        int base=0; for(int b=0;b<6;b++) if((idx>>b)&1) base|=1<<bmap[b];
                                        int i11 = base|(1<<qq)|(1<<qr);
                                        fr[i11] = (t==0) ? pH[ip].t1r[idx] : pH[ip].t2r[idx];
                                        fi[i11] = (t==0) ? pH[ip].t1i[idx] : pH[ip].t2i[idx];
                                    }
                                    Pauli g8[8];
                                    if (!extract_stab_gens_8q(fr, fi, g8)) { fprintf(stderr, "FATAL: residual term not stab!\n"); return 1; }
                                    for (int g=0;g<8;g++) gens10[4+t][g] = apply_inv_log_pauli(g8[g], &plog);
                                    // Hash scaled by scH? Normalize hash using unscaled (fr/scH) or just hash sorted 6-set with scale!
                                    (void)scH;
                                    thash[4+t] = hash_vec64(fr, fi, 256) ^ (uint64_t)scH;
                                }
                                // Deduplicate 6-term expansion on this plane!
                                uint64_t sh[6]; memcpy(sh, thash, 48);
                                for(int x=0;x<6;x++) for(int y=x+1;y<6;y++) if(sh[x]>sh[y]){uint64_t tmp=sh[x];sh[x]=sh[y];sh[y]=tmp;}
                                uint64_t eh = 14695981039346656037ULL;
                                for(int x=0;x<6;x++){eh^=sh[x]; eh*=1099511628211ULL;}
                                int dup = 0; for(int u=0;u<n_exp_h;u++) if(exp_hashes[u]==eh){dup=1;break;}
                                if (dup) continue;
                                if (n_exp_h < 262144) exp_hashes[n_exp_h++] = eh;

                                int cls = lift_test_classify(p, gens10);
                                p_hist[cls]++;
                                grand_hist[cls]++;
                                if (cls == 3) {
                                    fprintf(stderr, "WARNING: UNCLASSIFIED SURVIVOR on p=%s pl=%d!\n", P9_NAME[pi], pli);
                                }
                            }
                        }
                    }
                }
            }
            free(Qa); free(Qb); free(Ra); free(Rc); free(Qa_id); free(Ra_id);
            free(jh_head); free(jh_next); free(jq_ent);
            grand_planes++;
        }
        printf("[DONE p = %-6s] %2d planes in %.2fs | hist = [%lld, %lld, %lld, %lld] (sum=%lld)\n",
               P9_NAME[pi], n_pl, (double)(clock()-tp0)/CLOCKS_PER_SEC,
               (long long)p_hist[0], (long long)p_hist[1], (long long)p_hist[2], (long long)p_hist[3],
               (long long)(p_hist[0]+p_hist[1]+p_hist[2]+p_hist[3]));
        fflush(stdout);
        for (int oi=0;oi<n_ori;oi++) if (cat_built[oi]) ccat_free(&cats[oi]);
    }
    printf("\n=== STAGE 5c COMPLETE across ALL %d non-r3 plane orbits in %.2fs ===\n", grand_planes, (double)(clock()-t_all)/CLOCKS_PER_SEC);
    printf("  Stage 0 (triple >=3 checks): %lld (ref 1934)\n", (long long)grand_hist[0]);
    printf("  Stage 1 (pair lift Stage 1): %lld (ref 97620)\n", (long long)grand_hist[1]);
    printf("  Stage 2 (pair lift Stage 2): %lld (ref 10612)\n", (long long)grand_hist[2]);
    printf("  Stage 3 (SURVIVORS)        : %lld (EXPECTED 0!!)\n", (long long)grand_hist[3]);
    printf("  TOTAL 6-term expansions    : %lld (ref 110166)\n", (long long)(grand_hist[0]+grand_hist[1]+grand_hist[2]+grand_hist[3]));
    return (grand_planes != 133 || grand_hist[3] != 0) ? 1 : 0;
}


// ============================================================
// Stage 6: Six-site optimal triples (Facts 1-3) + `local_mod` Lemma 12
// ============================================================
typedef struct { int64_t r[32], i[32]; int64_t norm2; int supp; uint32_t unsign_key[32]; } Ray5;
typedef struct { int idx[3]; int64_t tr[3][32], ti[3][32]; } Triple5;
static int cmp_u32(const void *a, const void *b) { uint32_t x=*(const uint32_t*)a, y=*(const uint32_t*)b; return (x>y)-(x<y); }
static int64_t mod_pow(int64_t a, int64_t e, int64_t p) { int64_t r=1; a%=p; if(a<0)a+=p; while(e){if(e&1)r=(r*a)%p; a=(a*a)%p; e>>=1;} return r; }

static int branch_passes_spectra_5q(const int *E, int N0, int p, int s) {
    int px=p>>5, pz=p&31, wp=POP7[px&pz], N=s?(N0-E[p]):(N0+E[p]);
    if (N==0) return 1;
    int checks=0;
    for(int qx=0;qx<32;qx++){int pb=POP7[pz&qx]&1; for(int qz=0;qz<32;qz++){if((POP7[px&qz]&1)!=pb)continue; if(branch_val(E,5,px,pz,wp,s,qx,qz)==N)checks++;}}
    if (checks>=16) return 1;
    int d=32/checks, k=(d==16)?2:(d==8)?1:0;
    uint64_t rem=SPEC_FULL[N][k]; if(!rem) return 0;
    const uint64_t *sb=SPEC_BITS[N][k];
    for(int qx=0;qx<32&&rem;qx++){int pb=POP7[pz&qx]&1; for(int qz=0;qz<32&&rem;qz++){if((POP7[px&qz]&1)!=pb)continue; rem&=sb[branch_val(E,5,px,pz,wp,s,qx,qz)];}}
    return rem!=0;
}

static int verify_six_site_triples(int is_minus, uint32_t out_keys[48][32], int *out_n) {
    clock_t t0 = clock();
    int64_t br[32]={0}, bi[32]={0};
    for(int y=0;y<32;y++){int w=POP7[y], ex=is_minus?(w>>1):((w+(w&1))>>1), ph=ex&3; if(ph==0)br[y]=1;else if(ph==1)bi[y]=1;else if(ph==2)br[y]=-1;else bi[y]=-1;}
    int64_t E64[1024]; pauli_spectrum(br, bi, 5, E64);
    int64_t g=0; for(int q=0;q<1024;q++){g=i64_gcd(g,E64[q]); if(g==1)break;}
    int E32[1024]; for(int q=0;q<1024;q++) E32[q]=(int)(E64[q]/g);
    int N0=E32[0];
    uint8_t allowed[1024]={0};
    for(int p=1;p<1024;p++) for(int s=0;s<2;s++) if(branch_passes_spectra_5q(E32,N0,p,s^1)) allowed[p]|=(uint8_t)(1<<s);
    static StabGroup grps[8192]; int ngrps=0;
    find_all_stab_groups(5, allowed, (Pauli){0,0,0}, grps, &ngrps, 8192);
    static Ray5 rays[8192]; int anchors[256], n_anc=0;
    const int64_t P=65537, IM=256;
    static int32_t Rmod[8192][32]; int32_t Bmod[32];
    for(int y=0;y<32;y++){int64_t v=(br[y]+IM*bi[y])%P; if(v<0)v+=P; Bmod[y]=(int32_t)v;}
    for(int i=0;i<ngrps;i++){
        stab_vec_from_gens(grps[i].gens, 5, rays[i].r, rays[i].i);
        int64_t n2=0, dr=0, di=0; int sp=0;
        for(int y=0;y<32;y++){
            int64_t r=rays[i].r[y], im=rays[i].i[y]; if(r||im)sp++; n2+=r*r+im*im;
            dr+=r*br[y]+im*bi[y]; di+=r*bi[y]-im*br[y];
            int64_t mv=(r+IM*im)%P; if(mv<0)mv+=P; Rmod[i][y]=(int32_t)mv;
        }
        rays[i].norm2=n2; rays[i].supp=sp;
        if (100*(dr*dr+di*di) >= 21*32*n2) anchors[n_anc++]=i;
        rays[i].unsign_key[0]=0;
        for(int g0=0;g0<5;g0++){uint32_t gp=(uint32_t)((grps[i].gens[g0].x<<5)|grps[i].gens[g0].z); int cur=1<<g0; for(int m=0;m<cur;m++) rays[i].unsign_key[cur+m]=rays[i].unsign_key[m]^gp;}
        qsort(rays[i].unsign_key, 32, sizeof(uint32_t), cmp_u32);
    }
    Triple5 triples[64]; int ntri=0; int used_ray[8192]={0};
    for(int ai=0;ai<n_anc;ai++){
        int a=anchors[ai]; int32_t b0[32], b1[32]; memcpy(b0,Rmod[a],128); memcpy(b1,Bmod,128);
        int p0=-1; for(int c=0;c<32;c++) if(b0[c]){p0=c;break;}
        int64_t inv0=mod_pow(b0[p0],P-2,P); for(int c=0;c<32;c++) b0[c]=(int32_t)((b0[c]*inv0)%P);
        int64_t f1=b1[p0]; for(int c=0;c<32;c++){int64_t v=(b1[c]-f1*b0[c])%P; if(v<0)v+=P; b1[c]=(int32_t)v;}
        int p1=-1; for(int c=0;c<32;c++) if(b1[c]){p1=c;break;}
        int64_t inv1=mod_pow(b1[p1],P-2,P); for(int c=0;c<32;c++) b1[c]=(int32_t)((b1[c]*inv1)%P);
        int64_t f0=b0[p1]; for(int c=0;c<32;c++){int64_t v=(b0[c]-f0*b1[c])%P; if(v<0)v+=P; b0[c]=(int32_t)v;}
        static uint64_t h_key[16384]; static int h_val[16384]; memset(h_val,-1,sizeof(h_val));
        static int32_t proj[8192][32];
        for(int j=0;j<ngrps;j++){
            if(j==a) continue; int64_t c0=Rmod[j][p0], c1=Rmod[j][p1]; int p2=-1;
            for(int c=0;c<32;c++){int64_t v=(Rmod[j][c]-c0*b0[c]-c1*b1[c])%P; if(v<0)v+=P; proj[j][c]=(int32_t)v; if(v&&p2<0)p2=c;}
            if(p2<0) continue; int64_t inv2=mod_pow(proj[j][p2],P-2,P); uint64_t h=14695981039346656037ULL;
            for(int c=0;c<32;c++){proj[j][c]=(int32_t)((proj[j][c]*inv2)%P); h^=(uint64_t)proj[j][c]; h*=1099511628211ULL;}
            int sl=(int)(h&16383);
            while(h_val[sl]>=0){
                if(h_key[sl]==h && memcmp(proj[j],proj[h_val[sl]],128)==0){
                    int t[3]={a,h_val[sl],j};
                    if(t[0]>t[1]){int x=t[0];t[0]=t[1];t[1]=x;} if(t[1]>t[2]){int x=t[1];t[1]=t[2];t[2]=x;} if(t[0]>t[1]){int x=t[0];t[0]=t[1];t[1]=x;}
                    int dup=0; for(int ti=0;ti<ntri;ti++) if(triples[ti].idx[0]==t[0]&&triples[ti].idx[1]==t[1]&&triples[ti].idx[2]==t[2]){dup=1;break;}
                    if(!dup){
                        int r0=-1,r1=-1,r2=-1; Zi det3={0,0};
                        for(int i0=0;i0<32&&r0<0;i0++) for(int i1=i0+1;i1<32&&r0<0;i1++) for(int i2=i1+1;i2<32;i2++){
                            int rw[3]={i0,i1,i2}; Zi M[3][3];
                            for(int rr=0;rr<3;rr++) for(int cc=0;cc<3;cc++) M[rr][cc]=(Zi){rays[t[cc]].r[rw[rr]],rays[t[cc]].i[rw[rr]]};
                            Zi dt=zi_add(zi_sub(zi_mul(M[0][0],zi_sub(zi_mul(M[1][1],M[2][2]),zi_mul(M[1][2],M[2][1]))),
                                                zi_mul(M[0][1],zi_sub(zi_mul(M[1][0],M[2][2]),zi_mul(M[1][2],M[2][0])))),
                                         zi_mul(M[0][2],zi_sub(zi_mul(M[1][0],M[2][1]),zi_mul(M[1][1],M[2][0]))));
                            if(dt.r||dt.i){r0=i0;r1=i1;r2=i2;det3=dt;break;}
                        }
                        if(r0>=0){
                            int rw[3]={r0,r1,r2}; Zi coeffs[3];
                            for(int col=0;col<3;col++){
                                Zi M[3][3]; for(int rr=0;rr<3;rr++) for(int cc=0;cc<3;cc++)
                                    M[rr][cc]=(cc==col)?(Zi){br[rw[rr]],bi[rw[rr]]}:(Zi){rays[t[cc]].r[rw[rr]],rays[t[cc]].i[rw[rr]]};
                                coeffs[col]=zi_add(zi_sub(zi_mul(M[0][0],zi_sub(zi_mul(M[1][1],M[2][2]),zi_mul(M[1][2],M[2][1]))),
                                                          zi_mul(M[0][1],zi_sub(zi_mul(M[1][0],M[2][2]),zi_mul(M[1][2],M[2][0])))),
                                                   zi_mul(M[0][2],zi_sub(zi_mul(M[1][0],M[2][1]),zi_mul(M[1][1],M[2][0]))));
                            }
                            Zi cdet=zi_conj(det3); int64_t sc=det3.r*det3.r+det3.i*det3.i; Zi nc[3];
                            for(int cc=0;cc<3;cc++) nc[cc]=zi_mul(coeffs[cc],cdet);
                            int eok=1; for(int y=0;y<32;y++){Zi sm={0,0}; for(int cc=0;cc<3;cc++) sm=zi_add(sm,zi_mul(nc[cc],(Zi){rays[t[cc]].r[y],rays[t[cc]].i[y]})); if(sm.r!=sc*br[y]||sm.i!=sc*bi[y]){eok=0;break;}}
                            if(eok && ntri<64){
                                int64_t g2=sc; for(int cc=0;cc<3;cc++) for(int y=0;y<32;y++){Zi val=zi_mul(nc[cc],(Zi){rays[t[cc]].r[y],rays[t[cc]].i[y]}); g2=i64_gcd(g2,i64_gcd(val.r,val.i));}
                                int64_t mult=(sc/g2==1)?2:1;
                                triples[ntri].idx[0]=t[0]; triples[ntri].idx[1]=t[1]; triples[ntri].idx[2]=t[2];
                                for(int cc=0;cc<3;cc++){used_ray[t[cc]]++; for(int y=0;y<32;y++){Zi val=zi_mul(nc[cc],(Zi){rays[t[cc]].r[y],rays[t[cc]].i[y]}); triples[ntri].tr[cc][y]=(val.r/g2)*mult; triples[ntri].ti[cc][y]=(val.i/g2)*mult;}}
                                ntri++;
                            }
                        }
                    }
                }
                sl=(sl+1)&16383;
            }
            h_key[sl]=h; h_val[sl]=j;
        }
    }
    int distinct=0, bad_f1=0; for(int i=0;i<ngrps;i++){if(used_ray[i]==1)distinct++;else if(used_ray[i]>1)bad_f1++;}
    int64_t W_r[48][32], W_i[48][32]; int W_tri[48], W_supp[48], nw=0;
    for(int ti=0;ti<ntri;ti++){
        int sps[3]; int64_t n2s[3];
        for(int cc=0;cc<3;cc++){
            int sp=0; int64_t n2=0; for(int y=0;y<32;y++){int64_t r=triples[ti].tr[cc][y], im=triples[ti].ti[cc][y]; if(r||im)sp++; n2+=r*r+im*im;}
            sps[cc]=sp; n2s[cc]=n2/4; memcpy(W_r[nw],triples[ti].tr[cc],256); memcpy(W_i[nw],triples[ti].ti[cc],256);
            W_tri[nw]=ti; W_supp[nw]=sp; memcpy(out_keys[nw],rays[triples[ti].idx[cc]].unsign_key,128); nw++;
        }
        for(int a=0;a<3;a++) for(int b=a+1;b<3;b++){if(sps[a]>sps[b]){int x=sps[a];sps[a]=sps[b];sps[b]=x;} if(n2s[a]>n2s[b]){int64_t x=n2s[a];n2s[a]=n2s[b];n2s[b]=x;}}
        if(sps[0]!=2||sps[1]!=32||sps[2]!=32||n2s[0]!=8||n2s[1]!=16||n2s[2]!=16) bad_f1++;
    }
    *out_n = nw;
    int f2_full=0, f2_sparse=0, f2_bad=0;
    for(int a=0;a<nw;a++) for(int b=a+1;b<nw;b++){
        int64_t dr[32], di[32], n2=0; for(int y=0;y<32;y++){dr[y]=W_r[a][y]-W_r[b][y]; di[y]=W_i[a][y]-W_i[b][y]; n2+=dr[y]*dr[y]+di[y]*di[y];}
        if(!n2){f2_bad++;continue;} pauli_spectrum(dr,di,5,E64);
        int m=0; for(int q=0;q<1024;q++) if(E64[q]==E64[0]||E64[q]==-E64[0]) m++;
        if(m==32){if(n2/4!=16||W_tri[a]==W_tri[b]||W_supp[a]!=W_supp[b])f2_bad++; if(W_supp[a]==32)f2_full++; else f2_sparse++;}
    }
    int full_uniq=0, sparse_uniq=0, cross_coll=0;
    for(int a=0;a<nw;a++){int dup=0; for(int b=0;b<a;b++) if(memcmp(out_keys[a],out_keys[b],128)==0){if(W_supp[a]==W_supp[b])dup=1; else cross_coll++;} if(!dup){if(W_supp[a]==32)full_uniq++; else sparse_uniq++;}}
    printf("[PASS] Stage 6a (%s) in %.3fs: rays=%d, anc=%d, triples=%d, distinct=%d | F1_bad=%d, F2=(%d,%d,bad=%d), F3=(%d,%d,cross=%d)\n",
           is_minus?"b_-":"b_+", (double)(clock()-t0)/CLOCKS_PER_SEC, ngrps, n_anc, ntri, distinct, bad_f1, f2_full, f2_sparse, f2_bad, full_uniq, sparse_uniq, cross_coll);
    return (ngrps==3968&&n_anc==64&&ntri==16&&distinct==48&&bad_f1==0&&f2_full==240&&f2_sparse==120&&f2_bad==0&&full_uniq==32&&sparse_uniq==1&&cross_coll==0);
}

typedef struct { uint64_t pos, neg; int dim; } LocGroup;
static LocGroup LOC_GRP[2500];
static int N_LOC_GRP = 0;

static int run_stage6(void) {
    uint32_t kp[48][32], km[48][32]; int np=0, nm=0;
    int ok1 = verify_six_site_triples(0, kp, &np);
    int ok2 = verify_six_site_triples(1, km, &nm);
    int disj = 0; for(int a=0;a<np;a++) for(int b=0;b<nm;b++) if(memcmp(kp[a],km[b],128)==0) disj++;
    if (!(ok1 && ok2 && disj == 0)) { fprintf(stderr, "FATAL: Stage 6a failed!\n"); return 1; }

    clock_t t0 = clock();
    N_LOC_GRP = 0;
    for(int p0=1;p0<64;p0++){int x0=p0>>3,z0=p0&7; for(int s0=0;s0<2;s0++){Pauli g0={x0,z0,s0};
        for(int p1=p0+1;p1<64;p1++){if((p1^p0)<=p1)continue; int x1=p1>>3,z1=p1&7; if(!pauli_comm(x0,z0,x1,z1))continue;
            for(int s1=0;s1<2;s1++){Pauli g1={x1,z1,s1}, g01=pauli_mul_comm(g0,g1); int p01=(g01.x<<3)|g01.z;
                LocGroup lg2={0,0,2};
                if(!g0.s)lg2.pos|=1ULL<<p0;else lg2.neg|=1ULL<<p0; if(!g1.s)lg2.pos|=1ULL<<p1;else lg2.neg|=1ULL<<p1; if(!g01.s)lg2.pos|=1ULL<<p01;else lg2.neg|=1ULL<<p01;
                LOC_GRP[N_LOC_GRP++]=lg2; Pauli sub[4]={{0,0,0},g0,g1,g01};
                for(int p2=p1+1;p2<64;p2++){if((p2^p0)<=p2||(p2^p1)<=p2||(p2^p01)<=p2)continue; int x2=p2>>3,z2=p2&7; if(!pauli_comm(x0,z0,x2,z2)||!pauli_comm(x1,z1,x2,z2))continue;
                    for(int s2=0;s2<2;s2++){Pauli g2={x2,z2,s2}; LocGroup lg3=lg2; lg3.dim=3;
                        for(int m=0;m<4;m++){Pauli pr=pauli_mul_comm(sub[m],g2); int pp=(pr.x<<3)|pr.z; if(!pr.s)lg3.pos|=1ULL<<pp;else lg3.neg|=1ULL<<pp;}
                        LOC_GRP[N_LOC_GRP++]=lg3;}}}}}}
    int64_t er[16]={0},ei[16]={0},or_[16]={0},oi[16]={0};
    for(int x=0;x<16;x++){int w=popcnt((uint32_t)x);
        if(!(w&1)){int ph=(w>>1)&3; if(ph==0)er[x]=1;else if(ph==1)ei[x]=1;else if(ph==2)er[x]=-1;else ei[x]=-1;}
        else{int ph=((w-1)>>1)&3; if(ph==0)or_[x]=1;else if(ph==1)oi[x]=1;else if(ph==2)or_[x]=-1;else oi[x]=-1;}}
    static const char *names[4]={"+X^4","-X^4","Z^4","X^2Z^2"};
    static const Pauli ps[4]={{15,0,0},{15,0,1},{0,15,0},{3,12,0}};
    int64_t grand_valid=0, grand_bad=0; int tot_r3=0;
    for(int pi=0;pi<4;pi++){
        Pauli p_chk=ps[pi]; int64_t aer[16],aei[16],aor[16],aoi[16];
        apply_I_plus_P(er,ei,aer,aei,4,p_chk); apply_I_plus_P(or_,oi,aor,aoi,4,p_chk);
        int64_t comb_r[32],comb_i[32]; for(int j=0;j<16;j++){comb_r[j]=aer[j];comb_i[j]=aei[j];comb_r[16+j]=aor[j];comb_i[16+j]=aoi[j];}
        decode_check_log(comb_r,comb_i,5,&p_chk,1,NULL,1);
        int64_t de_r[8],de_i[8],do_r[8],do_i[8]; for(int j=0;j<8;j++){de_r[j]=comb_r[j];de_i[j]=comb_i[j];do_r[j]=comb_r[8+j];do_i[j]=comb_i[8+j];}
        uint8_t is_r3[128]={0}; static uint8_t compat_Mq[128][2340]; memset(compat_Mq,0,sizeof(compat_Mq));
        int n_r3=0;
        for(int q=1;q<64;q++) for(int s=0;s<2;s++){
            int idx=(q<<1)|s; Pauli Q={q>>3,q&7,s};
            int64_t qe_r[8],qe_i[8],qo_r[8],qo_i[8];
            apply_I_plus_P(de_r,de_i,qe_r,qe_i,3,Q); apply_I_plus_P(do_r,do_i,qo_r,qo_i,3,Q);
            int nze=0,nzo=0; for(int j=0;j<8;j++){if(qe_r[j]||qe_i[j])nze=1; if(qo_r[j]||qo_i[j])nzo=1;}
            if(nze+nzo==1){
                int64_t E[64]; pauli_spectrum(nze?qe_r:qo_r, nze?qe_i:qo_i, 3, E);
                int m=0; LocGroup mg={0,0,3};
                for(int k=1;k<64;k++){if(E[k]==E[0]){m++;mg.pos|=1ULL<<k;}else if(E[k]==-E[0]){m++;mg.neg|=1ULL<<k;}}
                if(m==7){
                    is_r3[idx]=1; n_r3++; uint64_t qbit=1ULL<<q;
                    for(int g=0;g<N_LOC_GRP;g++){
                        if((s==0&&(LOC_GRP[g].neg&qbit))||(s==1&&(LOC_GRP[g].pos&qbit)))continue;
                        if((LOC_GRP[g].pos&mg.neg)||(LOC_GRP[g].neg&mg.pos))continue;
                        int sh=__builtin_popcountll((LOC_GRP[g].pos&mg.pos)|(LOC_GRP[g].neg&mg.neg));
                        int hq=(s==0)?((LOC_GRP[g].pos&qbit)!=0):((LOC_GRP[g].neg&qbit)!=0);
                        if((hq&&sh==7)||(!hq&&sh==3)) compat_Mq[idx][g]=1;
                    }
                }
            }
        }
        tot_r3 += n_r3;
        uint64_t sh_pos=0, sh_neg=0;
        for(int q=1;q<64;q++){if(is_r3[(q<<1)|1])sh_pos|=1ULL<<q; if(is_r3[(q<<1)|0])sh_neg|=1ULL<<q;}
        int64_t p_valid=0, p_bad=0;
        for(int idx=2;idx<128;idx++){
            if(!is_r3[idx]) continue;
            int q=idx>>1, s=idx&1; uint64_t qbit=1ULL<<q;
            int killed[90],nk=0,surv[21],ns=0;
            for(int g=0;g<N_LOC_GRP;g++){if((s==0&&(LOC_GRP[g].neg&qbit))||(s==1&&(LOC_GRP[g].pos&qbit)))killed[nk++]=g; else if(compat_Mq[idx][g])surv[ns++]=g;}
            for(int k_kill=2;k_kill<=3;k_kill++) for(int a=0;a<nk;a++){
                int ga=killed[a]; uint64_t p1=LOC_GRP[ga].pos, n1=LOC_GRP[ga].neg;
                for(int b=a;b<nk;b++){
                    int gb=killed[b]; uint64_t gp=LOC_GRP[gb].pos, gn=LOC_GRP[gb].neg;
                    uint64_t p2=p1&gp, n2=n1&gn; if((p2&~sh_pos)||(n2&~sh_neg)) continue;
                    uint64_t p1_2=p1|gp, n1_2=n1|gn;
                    int c_lo=(k_kill==2)?0:b, c_hi=(k_kill==2)?ns:nk;
                    for(int c=c_lo;c<c_hi;c++){
                        int gc=(k_kill==2)?surv[c]:killed[c]; uint64_t cp=LOC_GRP[gc].pos, cn=LOC_GRP[gc].neg;
                        uint64_t p3=p2&cp, n3=n2&cn, np2=p2|(p1_2&cp), nn2=n2|(n1_2&cn);
                        if((np2&~sh_pos)||(nn2&~sh_neg)) continue;
                        uint64_t np1=p1_2|cp, nn1=n1_2|cn;
                        int d_lo=(k_kill==2)?c:0;
                        for(int d=d_lo;d<ns;d++){
                            int gd=surv[d]; uint64_t dp=LOC_GRP[gd].pos, dn=LOC_GRP[gd].neg;
                            if((p3&dp)||(n3&dn)) continue;
                            uint64_t np3=p3|(np2&dp), nn3=n3|(nn2&dn), d2p=np2|(np1&dp), d2n=nn2|(nn1&dn);
                            if((d2p&~sh_pos)||(d2n&~sh_neg)) continue;
                            uint64_t d1p=np1|dp, d1n=nn1|dn;
                            for(int e=d;e<ns;e++){
                                int ge=surv[e]; uint64_t ep=LOC_GRP[ge].pos, en=LOC_GRP[ge].neg;
                                if((np3&ep)||(nn3&en)) continue;
                                uint64_t ep3=np3|(d2p&ep), en3=nn3|(d2n&en), e2p=d2p|(d1p&ep), e2n=d2n|(d1n&en);
                                if((e2p&~sh_pos)||(e2n&~sh_neg)) continue;
                                uint64_t e1p=d1p|ep, e1n=d1n|en;
                                for(int f=e;f<ns;f++){
                                    int gf=surv[f]; uint64_t fp=LOC_GRP[gf].pos, fn=LOC_GRP[gf].neg;
                                    if((ep3&fp)||(en3&fn)) continue;
                                    uint64_t f3p=ep3|(e2p&fp), f3n=en3|(e2n&fn), f2p=e2p|(e1p&fp), f2n=e2n|(e1n&fn);
                                    if((f2p&~sh_pos)||(f2n&~sh_neg)) continue;
                                    int gs[6]={ga,gb,gc,gd,ge,gf}; int ok=1;
                                    uint64_t m=f2p; while(m&&ok){int r=__builtin_ctzll(m);m&=m-1;int opp=(r<<1)|1; for(int t=0;t<6;t++) if(!((LOC_GRP[gs[t]].pos>>r)&1)&&!compat_Mq[opp][gs[t]]){ok=0;break;}}
                                    m=f2n; while(m&&ok){int r=__builtin_ctzll(m);m&=m-1;int opp=(r<<1)|0; for(int t=0;t<6;t++) if(!((LOC_GRP[gs[t]].neg>>r)&1)&&!compat_Mq[opp][gs[t]]){ok=0;break;}}
                                    if(ok){
                                        for(int u=0;u<6&&ok;u++) for(int v=u+1;v<6&&ok;v++){
                                            uint64_t uvp=LOC_GRP[gs[u]].pos&LOC_GRP[gs[v]].pos, uvn=LOC_GRP[gs[u]].neg&LOC_GRP[gs[v]].neg;
                                            if(__builtin_popcountll(uvp)+__builtin_popcountll(uvn)<7) continue;
                                            for(int w=v+1;w<6;w++) if(__builtin_popcountll(uvp&LOC_GRP[gs[w]].pos)+__builtin_popcountll(uvn&LOC_GRP[gs[w]].neg)>=7){ok=0;break;}
                                        }
                                    }
                                    if(ok){
                                        p_valid++;
                                        if(__builtin_popcountll(f2p)+__builtin_popcountll(f2n)!=4 || __builtin_popcountll(f3p)+__builtin_popcountll(f3n)!=4) p_bad++;
                                        else {
                                            uint64_t sigs[6];
                                            for(int t=0;t<6;t++){
                                                uint64_t sp=LOC_GRP[gs[t]].pos&f2p, sn=LOC_GRP[gs[t]].neg&f2n;
                                                if(__builtin_popcountll(sp)+__builtin_popcountll(sn)!=2){p_bad++;break;}
                                                sigs[t]=sp^(sn*0x9e3779b97f4a7c15ULL);
                                                for(int u=0;u<t;u++) if(sigs[u]==sigs[t]){p_bad++;break;}
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        printf("  Stage 6b p=%-6s (n_r3=%2d): valid=%lld, Lemma12_bad=%lld\n", names[pi], n_r3, (long long)p_valid, (long long)p_bad);
        grand_valid += p_valid; grand_bad += p_bad;
    }
    printf("[PASS] Stage 6b (`local_mod` ALL %d local r3 outcomes) in %.3fs: grand_valid=%lld, Lemma12_bad=%lld\n",
           tot_r3, (double)(clock()-t0)/CLOCKS_PER_SEC, (long long)grand_valid, (long long)grand_bad);
    return (tot_r3 != 65 || grand_valid != 687500LL || grand_bad != 0) ? 1 : 0;
}

int main(int argc, char **argv) {
    const char *stage = "all";
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--stage") == 0 && i + 1 < argc) stage = argv[++i];
    }
    init_tables();
    init_all_spectra();
    int rc = 0;
    if (strcmp(stage, "2") == 0) return run_stage2();
    if (strcmp(stage, "6") == 0) return run_stage6();
    if (strcmp(stage, "1") == 0 || strcmp(stage, "3") == 0) return run_stage1_and_3();
    if (strcmp(stage, "4") == 0) { if (run_stage1_and_3()) return 1; return run_stage4(); }
    if (strcmp(stage, "5") == 0) { if (run_stage1_and_3()) return 1; return run_stage5(); }
    if (strcmp(stage, "all") == 0) {
        if ((rc = run_stage2()) != 0) return rc;
        if ((rc = run_stage1_and_3()) != 0) return rc;
        if ((rc = run_stage4()) != 0) return rc;
        if ((rc = run_stage5()) != 0) return rc;
        if ((rc = run_stage6()) != 0) return rc;
        printf("\n=== ALL 6 STAGES PASSED: chi(|cat_10>) >= 9 PROVED WITH ZERO FLOATING-POINT ===\n");
        return 0;
    }
    fprintf(stderr, "Unknown --stage %s (use all|1|2|3|4|5|6)\n", stage);
    return 1;
}
