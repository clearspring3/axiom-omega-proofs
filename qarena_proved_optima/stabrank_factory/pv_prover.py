"""AXIOM-OMEGA Reusable Exact Pauli-Vocabulary Stabilizer-Rank Prover (pv_prover.py).

Single-threaded, zero-floating-point, exact split-prime (p = 1 mod 8) + Z[i] engine for
proving exact complex stabilizer-rank lower bounds on QArena `stabrank` instances.

Supports arbitrary multi-component Q(i) target subspaces T = span_{Q(i)}{t_1, ..., t_d}
(d = 1 for cat/CS/CCZ/C3Z, d = 2 for T/face, d = 4 for sqrtT).
"""
from __future__ import annotations

import ctypes
import itertools
import os
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from pv_engine import (
    I1, I2, P1, P2, PAR, POP,
    apply_pauli_to_vec,
    enumerate_stabilizer_states_fp,
    fp_rank_mod,
    pauli_project_down,
    target_cat,
    target_sqrtT,
    zi_to_fp,
)

# Optional fast exact C99 kernel (identical math, ~500x faster on n=3/n=4 and quotient hashing)
_HERE_DIR = os.path.dirname(os.path.abspath(__file__))
_DLL_PATH = next(
    (os.path.join(_HERE_DIR, fn) for fn in ("pv_kernel.dll", "pv_kernel.so", "pv_kernel.dylib")
     if os.path.exists(os.path.join(_HERE_DIR, fn))),
    "",
)
_CKERN = None
if _DLL_PATH:
    _CKERN = ctypes.CDLL(_DLL_PATH)
    _u32p = ctypes.POINTER(ctypes.c_uint32)
    _u64p = ctypes.POINTER(ctypes.c_uint64)
    _i32p = ctypes.POINTER(ctypes.c_int32)
    _CKERN.can_span_within_2_c.argtypes = [
        _u32p, ctypes.c_int, _u32p, ctypes.c_int, _u32p, _i32p, ctypes.c_int,
        ctypes.c_int, ctypes.c_uint32, _i32p,
    ]
    _CKERN.can_span_within_2_c.restype = ctypes.c_int
    _CKERN.exact_rank_le_3_c.argtypes = [
        _u32p, ctypes.c_int, _u32p, ctypes.c_int, ctypes.c_int, ctypes.c_uint32, _i32p,
    ]
    _CKERN.exact_rank_le_3_c.restype = ctypes.c_int
    if hasattr(_CKERN, "enumerate_vocab_c"):
        _CKERN.enumerate_vocab_c.argtypes = [
            ctypes.c_int, _i32p, ctypes.c_int, _i32p, ctypes.c_int,
        ]
        _CKERN.enumerate_vocab_c.restype = ctypes.c_int
    if hasattr(_CKERN, "search_k_c"):
        _CKERN.search_k_c.argtypes = [
            _u32p, ctypes.c_int,
            _u32p, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint32, ctypes.c_int,
            _u64p, ctypes.c_int,
            _i32p, ctypes.c_int, ctypes.c_int,
            _u64p, ctypes.c_int,
            _i32p, _i32p,
            _i32p, _u64p,
        ]
        _CKERN.search_k_c.restype = ctypes.c_int
    if hasattr(_CKERN, "batch_proj_exact_n4_c"):
        _CKERN.batch_proj_exact_n4_c.argtypes = [
            _u32p, ctypes.c_int, ctypes.c_int,
            _i32p, _i32p, ctypes.c_int,
            _u32p, ctypes.c_int,
            ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int,
            _i32p,
        ]
        _CKERN.batch_proj_exact_n4_c.restype = ctypes.c_int
    if hasattr(_CKERN, "exact_codim0_or_1_c"):
        _CKERN.exact_codim0_or_1_c.argtypes = [
            _u32p, ctypes.c_int, ctypes.c_int,
            _u32p, ctypes.c_int, ctypes.c_int,
            ctypes.c_uint32,
        ]
        _CKERN.exact_codim0_or_1_c.restype = ctypes.c_int
    if hasattr(_CKERN, "batch_proj_n5_c"):
        _CKERN.batch_proj_n5_c.argtypes = [
            _u32p, ctypes.c_int, ctypes.c_int,
            _i32p, _i32p, ctypes.c_int,
            _u32p, ctypes.c_int,
            _u32p, ctypes.c_int,
            ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int, ctypes.c_int,
            _i32p,
        ]
        _CKERN.batch_proj_n5_c.restype = ctypes.c_int
    if hasattr(_CKERN, "enumerate_stab_states_c"):
        _CKERN.enumerate_stab_states_c.argtypes = [
            ctypes.c_int, ctypes.c_uint32, ctypes.c_uint32, _u32p,
        ]
        _CKERN.enumerate_stab_states_c.restype = ctypes.c_int

# ---------------------------------------------------------------------------
# Signed Pauli representation on n qubits:
#   code = ((xmask << n) | zmask) << 1 | sign_bit   for (xmask, zmask) != (0, 0)
#   where g = (-1)^sign_bit * i^{pop(xmask & zmask)} * X^xmask Z^zmask (Hermitian!)
# ---------------------------------------------------------------------------

def pauli_code(x: int, z: int, s: int, n: int) -> int:
    return (((x << n) | z) << 1) | (s & 1)


def pauli_decode(code: int, n: int) -> Tuple[int, int, int]:
    s = code & 1
    xz = code >> 1
    mask = (1 << n) - 1
    return (xz >> n) & mask, xz & mask, s


def pauli_commute(x1: int, z1: int, x2: int, z2: int) -> bool:
    """True iff Hermitian Paulis P(x1,z1) and P(x2,z2) commute."""
    return ((bin(x1 & z2).count("1") ^ bin(z1 & x2).count("1")) & 1) == 0


def pauli_mul_commuting(x1: int, z1: int, s1: int, x2: int, z2: int, s2: int) -> Tuple[int, int, int]:
    """Product of two COMMUTING Hermitian signed Paulis g1 * g2 -> (x3, z3, s3).

    Exact phase formula:
      g_k = (-1)^{s_k} * i^{y_k} * X^{x_k} Z^{z_k}   where y_k = pop(x_k & z_k).
      g1 * g2 = (-1)^{s1 + s2} * i^{y1 + y2} * (-1)^{pop(z1 & x2)} * X^{x1^x2} Z^{z1^z2}
              = (-1)^{s1 + s2 + pop(z1 & x2) + (y1 + y2 - y3)/2} * i^{y3} * X^{x3} Z^{z3}.
    Since g1, g2 commute, y1 + y2 - y3 is guaranteed even!
    """
    x3 = x1 ^ x2
    z3 = z1 ^ z2
    y1 = bin(x1 & z1).count("1")
    y2 = bin(x2 & z2).count("1")
    y3 = bin(x3 & z3).count("1")
    cross = bin(z1 & x2).count("1")
    s3 = (s1 ^ s2 ^ cross ^ ((y1 + y2 - y3) >> 1)) & 1
    return x3, z3, s3


def stab_group_to_state_fp(gens: List[Tuple[int, int, int]], n: int, p: int = P1, im_u: int = I1) -> np.ndarray:
    """Compute the unique (up to nonzero scalar) n-qubit stabilizer state stabilized by n commuting
    independent signed Pauli generators gens = [(x, z, s), ...], as an F_p vector of length 2^n.

    Exact projection: start from any computational basis state |x0> not orthogonal to the state,
    and apply prod_k (I + g_k). Since |<x0|psi>|^2 = 0 iff some pure-Z stabilizer -Z^z kills |x0>,
    first find a basis vector |x0> satisfying all pure-Z elements in <gens>, then apply prod (I + g_k).
    """
    dim = 1 << n
    # Find valid x0 by applying (I + g_k) starting from a single basis vector; if zero, try basis vectors?
    # Even cleaner & O(n * 2^n) exact: find the subgroup of pure-Z stabilizers in <gens> via GF(2) RREF on x-parts!
    # Put gens in RREF on their x-parts:
    g_list = list(gens)
    # Track pivot rows (those with nonzero x-part) and pure-Z rows (x == 0)
    piv_rows = []
    z_rows = []
    for g in g_list:
        x, z, s = g
        for px, pz, ps, pbit in piv_rows:
            if (x >> pbit) & 1:
                x, z, s = pauli_mul_commuting(x, z, s, px, pz, ps)
        if x != 0:
            pbit = x.bit_length() - 1
            # Reduce existing piv_rows? Not needed for finding x0!
            piv_rows.append((x, z, s, pbit))
        else:
            z_rows.append((z, s))
    # Solve z . x0 = s (mod 2) for all (z, s) in z_rows via GF(2) elimination on z_rows!
    z_pivs = []
    for z, s in z_rows:
        for pz, ps, pbit in z_pivs:
            if (z >> pbit) & 1:
                z ^= pz
                s ^= ps
        if z == 0:
            if s != 0:
                raise RuntimeError("Inconsistent stabilizer group (-I in group)")
            continue
        pbit = z.bit_length() - 1
        z_pivs.append((z, s, pbit))
    # Back-substitute for x0
    z_pivs.sort(key=lambda t: t[2])  # ascending pivot bit
    x0 = 0
    for z, s, pbit in z_pivs:
        cur = bin(z & x0).count("1") & 1
        if cur != s:
            x0 |= (1 << pbit)
    # Now |x0> is guaranteed to have nonzero overlap with the stabilizer state!
    # Apply (I + g) for each generator with x != 0 (pure-Z generators already fix |x0>!)
    re = np.zeros(dim, dtype=np.int64)
    im = np.zeros(dim, dtype=np.int64)
    re[x0] = 1
    for x, z, s, _ in piv_rows:
        gre, gim = apply_pauli_to_vec(re, im, n, x, z, s)
        re = re + gre
        im = im + gim
    # Normalize first nonzero entry to 1 mod p
    v = zi_to_fp(re, im, p, im_u)
    nz = np.flatnonzero(v)
    if len(nz) == 0:
        raise RuntimeError("Unexpected zero stabilizer projection")
    inv = pow(int(v[nz[0]]), p - 2, p)
    return (v * inv) % p


# ---------------------------------------------------------------------------
# Fast exact F_p linear algebra: basis projection & quotient-pair hashing
# ---------------------------------------------------------------------------

def rref_basis_mod(vecs: Sequence[np.ndarray], p: int = P1) -> Tuple[List[int], np.ndarray]:
    """Compute RREF basis of a list of 1D F_p vectors. Returns (piv_cols, basis_rows)."""
    if not vecs:
        return [], np.zeros((0, 0), dtype=np.int64)
    piv_cols: List[int] = []
    rows: List[np.ndarray] = []
    for v in vecs:
        w = (v % p).copy()
        for pc, br in zip(piv_cols, rows):
            c = int(w[pc])
            if c:
                w = (w - c * br) % p
        nz = np.flatnonzero(w)
        if len(nz) == 0:
            continue
        pc = int(nz[0])
        inv = pow(int(w[pc]), p - 2, p)
        w = (w * inv) % p
        # Reduce existing rows at pc so basis is full RREF (makes quotient reduction 1-pass!)
        for idx in range(len(rows)):
            c = int(rows[idx][pc])
            if c:
                rows[idx] = (rows[idx] - c * w) % p
        piv_cols.append(pc)
        rows.append(w)
    if not rows:
        return [], np.zeros((0, len(vecs[0])), dtype=np.int64)
    return piv_cols, np.stack(rows, axis=0)


def reduce_matrix_mod(M: np.ndarray, piv_cols: List[int], basis: np.ndarray, p: int = P1) -> np.ndarray:
    """Reduce every row of M (k x dim) modulo RREF basis (b x dim) in vectorized int64 arithmetic."""
    if len(piv_cols) == 0:
        return M % p
    R = (M % p).copy()
    # Since basis is full RREF: R -= (R[:, piv_cols] @ basis) % p
    # Use uint64/object-free exact modular matmul loop (small b <= 12 -> fast & zero overflow!)
    for idx, pc in enumerate(piv_cols):
        coeffs = R[:, pc]
        if coeffs.any():
            # coeffs < 2^31, basis < 2^31 -> product < 2^62 < 2^63-1 (exact int64, ZERO overflow!)
            R = (R - coeffs[:, None] * basis[idx][None, :]) % p
    return R


def canonical_row_keys(M: np.ndarray, p: int = P1) -> Tuple[np.ndarray, List[Optional[bytes]]]:
    """Normalize each nonzero row of M mod p (first nonzero entry = 1) and return (is_zero_mask, keys)."""
    k, dim = M.shape
    is_zero = np.zeros(k, dtype=bool)
    keys: List[Optional[bytes]] = [None] * k
    # Vectorized first nonzero search
    nz_any = M != 0
    has_nz = nz_any.any(axis=1)
    first_idx = np.argmax(nz_any, axis=1)
    for i in range(k):
        if not has_nz[i]:
            is_zero[i] = True
            continue
        fi = int(first_idx[i])
        val = int(M[i, fi])
        if val != 1:
            inv = pow(val, p - 2, p)
            row = (M[i] * inv) % p
        else:
            row = M[i]
        keys[i] = row.astype(np.uint32).tobytes()
    return is_zero, keys


def can_span_within_2_mod(
    T_fp: np.ndarray,      # (d, dim) target basis mod p
    cand_fp: np.ndarray,   # (N, dim) candidate stabilizer rays mod p
    fixed_vecs: List[np.ndarray],
    p: int = P1,
) -> Optional[Tuple[int, ...]]:
    """Check if T_fp is contained in span(fixed_vecs + up to 2 rows of cand_fp) mod p.
    Runs in O(N * dim) using exact quotient-pair hashing!
    Returns tuple of 0, 1, or 2 indices into cand_fp if solvable, else None.
    """
    if _CKERN is not None and T_fp.shape[1] <= 256:
        d, dim = T_fp.shape
        T_u = np.ascontiguousarray(T_fp % p, dtype=np.uint32)
        C_u = np.ascontiguousarray(cand_fp % p, dtype=np.uint32)
        nf = len(fixed_vecs)
        if nf > 0:
            F_u = np.ascontiguousarray(np.stack(fixed_vecs, axis=0) % p, dtype=np.uint32)
            f_ptr = F_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32))
        else:
            f_ptr = ctypes.POINTER(ctypes.c_uint32)()
        out = (ctypes.c_int32 * 2)(-1, -1)
        rc = _CKERN.can_span_within_2_c(
            T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), d,
            f_ptr, nf,
            C_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            ctypes.POINTER(ctypes.c_int32)(), C_u.shape[0],
            dim, ctypes.c_uint32(p), out,
        )
        if rc == 0:
            return None
        if rc == 1:
            return ()
        if rc == 2:
            return (int(out[0]),)
        return (int(out[0]), int(out[1]))
    piv_u, bas_u = rref_basis_mod(fixed_vecs, p)
    T_red = reduce_matrix_mod(T_fp, piv_u, bas_u, p)
    piv_t, bas_t = rref_basis_mod([T_red[i] for i in range(T_red.shape[0])], p)
    d_rem = len(piv_t)
    if d_rem == 0:
        return ()
    if d_rem > 2:
        return None
    # Reduce all candidates modulo U + T_rem
    piv_ut, bas_ut = rref_basis_mod(list(fixed_vecs) + [T_fp[i] for i in range(T_fp.shape[0])], p)
    C_mod_ut = reduce_matrix_mod(cand_fp, piv_ut, bas_ut, p)
    is_z, keys = canonical_row_keys(C_mod_ut, p)
    if d_rem == 1:
        # Either one candidate lies in U + T (not in U) -> 1 term!
        # Or two candidates have the SAME nonzero key mod (U + T) -> check if their span hits T!
        zero_idx = np.flatnonzero(is_z)
        if len(zero_idx):
            # Check if any zero_idx candidate is nonzero mod U
            C_mod_u = reduce_matrix_mod(cand_fp[zero_idx], piv_u, bas_u, p)
            for pos, ci in enumerate(zero_idx):
                if C_mod_u[pos].any():
                    return (int(ci),)
        # Group nonzero keys
        buckets: Dict[bytes, List[int]] = {}
        for i in range(len(keys)):
            k = keys[i]
            if k is not None:
                buckets.setdefault(k, []).append(i)
        for idxs in buckets.values():
            if len(idxs) < 2:
                continue
            # All candidates in this bucket lie in U + T + span(v) for one v not in U+T.
            # Two candidates i, j span T mod U iff they are linearly independent mod U!
            # Check rank of cand_fp[idxs] mod U: if >= 2, pick two independent ones!
            sub_u = reduce_matrix_mod(cand_fp[idxs], piv_u, bas_u, p)
            _, sub_keys = canonical_row_keys(sub_u, p)
            first_key = None
            first_i = None
            for loc, ci in enumerate(idxs):
                sk = sub_keys[loc]
                if sk is None:
                    continue
                if first_key is None:
                    first_key = sk
                    first_i = ci
                elif sk != first_key:
                    return (int(first_i), int(ci))
        return None
    else:
        # d_rem == 2: BOTH s_{r-1} and s_r must lie in U + T (i.e. is_z == True) and be independent mod U!
        zero_idx = np.flatnonzero(is_z)
        if len(zero_idx) < 2:
            return None
        sub_u = reduce_matrix_mod(cand_fp[zero_idx], piv_u, bas_u, p)
        _, sub_keys = canonical_row_keys(sub_u, p)
        first_key = None
        first_i = None
        for loc, ci in enumerate(zero_idx):
            sk = sub_keys[loc]
            if sk is None:
                continue
            if first_key is None:
                first_key = sk
                first_i = ci
            elif sk != first_key:
                return (int(first_i), int(ci))
        return None


def search_k_fast(
    T_fp: np.ndarray,
    V: np.ndarray,
    compat: List[int],
    r: int,
    p: int = P1,
    seed_tuples: Optional[List[Tuple[int, ...]]] = None,
    c2_pauli_holders: Optional[List[List[int]]] = None,
) -> Tuple[Optional[Tuple[int, ...]], int]:
    """Exact recursive clique + incremental-RREF + quotient-pair search for an r-term span of T_fp in V.

    Uses C99 `search_k_c` (Barrett modular arithmetic + O(1) epoch-stamped hash table + bitset pruning)
    when `pv_kernel.dll` is loaded; falls back to identical pure Python otherwise.
    Returns `(solution_tuple_or_None, leaves_checked)`.
    """
    nv, dim = V.shape
    if nv == 0 or r < 2:
        return None, 0
    if r == 2:
        w = can_span_within_2_mod(T_fp, V, [], p)
        return w, 1

    if _CKERN is not None and hasattr(_CKERN, "search_k_c") and dim <= 512 and r <= 16:
        words = (nv + 63) // 64
        compat_arr = np.zeros((nv, words), dtype=np.uint64)
        for i, m in enumerate(compat):
            w = 0
            mm = m
            while mm:
                compat_arr[i, w] = mm & 0xFFFFFFFFFFFFFFFF
                mm >>= 64
                w += 1
        compat_arr = np.ascontiguousarray(compat_arr, dtype=np.uint64)
        T_u = np.ascontiguousarray(T_fp % p, dtype=np.uint32)
        V_u = np.ascontiguousarray(V % p, dtype=np.uint32)

        if seed_tuples:
            seed_len = len(seed_tuples[0])
            seeds_arr = np.ascontiguousarray(np.array(seed_tuples, dtype=np.int32))
            seed_ptr = seeds_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
            n_seeds = len(seed_tuples)
        else:
            seed_len = 0
            n_seeds = 0
            seed_ptr = ctypes.POINTER(ctypes.c_int32)()

        if c2_pauli_holders:
            n_c2 = len(c2_pauli_holders)
            c2_masks = np.zeros((n_c2, words), dtype=np.uint64)
            per_state: List[List[int]] = [[] for _ in range(nv)]
            for ci, holders in enumerate(c2_pauli_holders):
                for v in holders:
                    c2_masks[ci, v >> 6] |= np.uint64(1 << (v & 63))
                    per_state[v].append(ci)
            offs = [0]
            flat = []
            for v in range(nv):
                flat.extend(per_state[v])
                offs.append(len(flat))
            c2_masks_c = np.ascontiguousarray(c2_masks, dtype=np.uint64)
            offs_c = np.ascontiguousarray(np.array(offs, dtype=np.int32))
            flat_c = np.ascontiguousarray(np.array(flat if flat else [0], dtype=np.int32))
            c2_ptr = c2_masks_c.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
            off_ptr = offs_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
            flt_ptr = flat_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
        else:
            n_c2 = 0
            c2_ptr = ctypes.POINTER(ctypes.c_uint64)()
            off_ptr = ctypes.POINTER(ctypes.c_int32)()
            flt_ptr = ctypes.POINTER(ctypes.c_int32)()

        out_sol = (ctypes.c_int32 * r)(*([-1] * r))
        out_leaves = ctypes.c_uint64(0)
        found = _CKERN.search_k_c(
            T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), T_u.shape[0],
            V_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), nv, dim,
            ctypes.c_uint32(p), r,
            compat_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)), words,
            seed_ptr, n_seeds, seed_len,
            c2_ptr, n_c2, off_ptr, flt_ptr,
            out_sol, ctypes.byref(out_leaves),
        )
        if found:
            return tuple(int(out_sol[k]) for k in range(r) if out_sol[k] >= 0), int(out_leaves.value)
        return None, int(out_leaves.value)

    # Pure-Python fallback
    leaves = [0]
    c2_masks_py = []
    per_state_py: List[List[int]] = [[] for _ in range(nv)]
    if c2_pauli_holders:
        for ci, holders in enumerate(c2_pauli_holders):
            m = 0
            for v in holders:
                m |= 1 << v
                per_state_py[v].append(ci)
            c2_masks_py.append(m)
    c2_cnt = [0] * len(c2_masks_py)

    def rec(chosen: List[int], avail: int) -> Optional[Tuple[int, ...]]:
        need = r - len(chosen)
        if need == 2:
            if avail == 0:
                return None
            idxs = []
            m = avail
            while m:
                lb = m & -m
                idxs.append(lb.bit_length() - 1)
                m ^= lb
            leaves[0] += 1
            res = can_span_within_2_mod(T_fp, V[idxs], [V[i] for i in chosen], p)
            if res is not None:
                return tuple(chosen) + tuple(idxs[j] for j in res)
            return None
        m = avail
        while m:
            lb = m & -m
            i = lb.bit_length() - 1
            m ^= lb
            nxt = m & compat[i]
            for ci in per_state_py[i]:
                c2_cnt[ci] += 1
                if c2_cnt[ci] == 2:
                    nxt &= ~c2_masks_py[ci]
            res = rec(chosen + [i], nxt)
            for ci in per_state_py[i]:
                c2_cnt[ci] -= 1
            if res is not None:
                return res
        return None

    full_mask = (1 << nv) - 1
    if not seed_tuples:
        return rec([], full_mask), leaves[0]
    for st in seed_tuples:
        avail = full_mask
        for v in st:
            avail &= compat[v]
            for ci in per_state_py[v]:
                c2_cnt[ci] += 1
                if c2_cnt[ci] == 2:
                    avail &= ~c2_masks_py[ci]
        res = rec(list(st), avail)
        for v in st:
            for ci in per_state_py[v]:
                c2_cnt[ci] -= 1
        if res is not None:
            return res, leaves[0]
    return None, leaves[0]


# ---------------------------------------------------------------------------
# Enumerate all n-qubit stabilizer groups whose 2^n - 1 non-identity elements
# all belong to a given cheap signed-Pauli set C.
# ---------------------------------------------------------------------------

def enumerate_vocabulary_groups(n: int, cheap_codes: Set[int]) -> List[List[Tuple[int, int, int]]]:
    """Find every maximal abelian subgroup G of size 2^n (not containing -I) such that
    all 2^n - 1 non-identity elements of G lie in cheap_codes.

    Uses canonical unsigned-RREF ordering on (x << n | z) to enumerate every stabilizer
    group EXACTLY ONCE with zero duplicates and minimal branching!
    Accelerated ~200x by C99 L1-cache bitset kernel `enumerate_vocab_c` when available.
    """
    if _CKERN is not None and hasattr(_CKERN, "enumerate_vocab_c") and 1 <= n <= 8:
        codes_arr = np.array(sorted(cheap_codes), dtype=np.int32)
        cap = 65536
        while True:
            out_buf = np.empty(cap * 3 * n, dtype=np.int32)
            cnt = _CKERN.enumerate_vocab_c(
                n,
                codes_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                len(codes_arr),
                out_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                cap,
            )
            if cnt == -1:
                cap *= 2
                continue
            if cnt >= 0:
                arr = out_buf[: cnt * 3 * n].reshape(cnt, n, 3)
                return [[(int(arr[i, j, 0]), int(arr[i, j, 1]), int(arr[i, j, 2])) for j in range(n)] for i in range(cnt)]
            break
    # Map unsigned Pauli u = (x << n) | z -> available sign bits in cheap_codes
    # Wait: an abelian group cannot contain both +P and -P!
    # Put all cheap elements into a sorted list of (u, s) with u = (x << n) | z.
    # For canonical RREF of a binary subspace of F_2^{2n}:
    # Pick generators g_0, g_1, ..., g_{n-1} with strictly INCREASING pivot bit
    # (highest set bit of u_k strictly increasing, AND bit piv(u_j) == 0 in u_k for j < k,
    # Wait: simpler canonical order — strictly DECREASING highest-bit of u_k, or just
    # standard canonical coset-free order: let u_k have the SMALLEST (or LARGEST) pivot bit
    # among its coset, i.e. require that for every earlier generator j < k,
    # u_k has bit piv(u_j) == 0 AND piv(u_k) > piv(u_{k-1})!
    # Wait: EVERY n-dim subspace of F_2^{2n} has a UNIQUE RREF basis with pivots
    # p_0 < p_1 < ... < p_{n-1} such that generator k has bit p_k = 1, bit p_j = 0 for all j != k,
    # and ALL bits > p_k are 0? NO! In RREF with pivots p_0 < p_1 < ... < p_{n-1},
    # generator k can have 1s in non-pivot positions BELOW p_k (if p_k is highest bit, i.e. leading-1
    # from MSB!). Wait: if p_0 < p_1 < ... < p_{n-1} and p_k = MSB(u_k), then:
    #   - Every bit > p_k in u_k is 0 (by definition of MSB!)
    #   - Every bit p_j (j < k) in u_k is 0 (RREF reduced against earlier rows!)
    #   - For j > k, p_j > p_k so bit p_j in u_k is ALREADY 0!
    # YES!! THAT'S 100% CANONICAL AND EVERY SUBSPACE HAS A UNIQUE SUCH BASIS!!

    cheap_set = set(cheap_codes)
    # Group cheap elements by their MSB pivot bit p in 0..2n-1
    by_piv: List[List[Tuple[int, int, int, int]]] = [[] for _ in range(2 * n)]
    mask_n = (1 << n) - 1
    for code in cheap_codes:
        x, z, s = pauli_decode(code, n)
        u = (x << n) | z
        pbit = u.bit_length() - 1
        by_piv[pbit].append((u, x, z, s))

    found: List[List[Tuple[int, int, int]]] = []

    def rec(
        depth: int,
        min_piv: int,
        piv_mask: int,
        gens: List[Tuple[int, int, int]],
        group_elems: List[Tuple[int, int, int]],  # current 2^depth elements (including I)
    ):
        rem = n - depth
        if rem == 0:
            found.append(list(gens))
            return
        max_piv = 2 * n - rem
        for pbit in range(min_piv, max_piv + 1):
            cands = by_piv[pbit]
            if not cands:
                continue
            for u, x, z, s in cands:
                # Canonical RREF check: no bits at earlier pivots!
                if u & piv_mask:
                    continue
                # Must commute with all current generators
                ok = True
                for gx, gz, _ in gens:
                    if not pauli_commute(x, z, gx, gz):
                        ok = False
                        break
                if not ok:
                    continue
                # All new coset elements g * h (for h in group_elems) must be in cheap_set!
                new_elems = []
                for hx, hz, hs in group_elems:
                    nx, nz, ns = pauli_mul_commuting(x, z, s, hx, hz, hs)
                    if pauli_code(nx, nz, ns, n) not in cheap_set:
                        ok = False
                        break
                    new_elems.append((nx, nz, ns))
                if not ok:
                    continue
                gens.append((x, z, s))
                rec(depth + 1, pbit + 1, piv_mask | (1 << pbit), gens, group_elems + new_elems)
                gens.pop()

    rec(0, 0, 0, [], [(0, 0, 0)])
    return found


# ---------------------------------------------------------------------------
# Fast exact rank check for small n <= 3 (all 6, 60, 1080 stabilizer states)
# ---------------------------------------------------------------------------

_STAB_CACHE: Dict[int, np.ndarray] = {}
_STAB_U32_CACHE: Dict[int, np.ndarray] = {}
_STAB_KEY_CACHE: Dict[int, Dict[bytes, int]] = {}


_STAB_COUNTS = {1: 6, 2: 60, 3: 1080, 4: 36720}


def get_all_stabs_fp(n: int) -> np.ndarray:
    if n not in _STAB_CACHE:
        if _CKERN is not None and hasattr(_CKERN, "enumerate_stab_states_c") and n in _STAB_COUNTS:
            cnt_exp = _STAB_COUNTS[n]
            buf = np.empty((cnt_exp, 1 << n), dtype=np.uint32)
            cnt = _CKERN.enumerate_stab_states_c(
                n, ctypes.c_uint32(P1), ctypes.c_uint32(I1),
                buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            )
            assert cnt == cnt_exp, f"enumerate_stab_states_c({n}) returned {cnt} != {cnt_exp}"
            _STAB_U32_CACHE[n] = buf
            _STAB_CACHE[n] = buf.astype(np.int64)
        else:
            V, _ = enumerate_stabilizer_states_fp(n, P1, I1)
            _STAB_CACHE[n] = V
            _STAB_U32_CACHE[n] = np.ascontiguousarray(V % P1, dtype=np.uint32)
        if n <= 3:
            _, keys = canonical_row_keys(_STAB_CACHE[n], P1)
            _STAB_KEY_CACHE[n] = {k: i for i, k in enumerate(keys) if k is not None}
    return _STAB_CACHE[n]


def exact_rank_le_small(T_fp: np.ndarray, n: int, r: int, p: int = P1) -> Optional[Tuple[int, ...]]:
    """Exact decision for n <= 3 (and small r <= 3): does T_fp lie in span of <= r stabilizer states?"""
    V = get_all_stabs_fp(n)
    piv_t, bas_t = rref_basis_mod([T_fp[i] for i in range(T_fp.shape[0])], p)
    d = len(piv_t)
    if d == 0:
        return ()
    if d > r:
        return None
    if r == 1:
        _, ks = canonical_row_keys(bas_t, p)
        idx = _STAB_KEY_CACHE[n].get(ks[0])
        return (idx,) if idx is not None else None
    if r == 2:
        return can_span_within_2_mod(bas_t, V, [], p)
    if r == 3:
        if _CKERN is not None and p == P1:
            T_u = np.ascontiguousarray(bas_t % p, dtype=np.uint32)
            V_u = _STAB_U32_CACHE[n]
            out = (ctypes.c_int32 * 3)(-1, -1, -1)
            rc = _CKERN.exact_rank_le_3_c(
                T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), d,
                V_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), V_u.shape[0],
                V_u.shape[1], ctypes.c_uint32(p), out,
            )
            if rc == 0:
                return None
            return tuple(int(out[k]) for k in range(3) if out[k] >= 0)
        for i in range(len(V)):
            res = can_span_within_2_mod(bas_t, V[i + 1:], [V[i]], p)
            if res is not None:
                return (i,) + tuple(i + 1 + j for j in res)
        return None
    if r == 4:
        # For n=3 (1080 states), first check if any 3 suffice, else iterate pairs?
        # Wait: 1080*1079/2 = 582k pairs — better to use Pauli vocabulary even for n=3, r=4!
        raise NotImplementedError("Use Pauli-vocabulary recursion for r >= 4")
    return None


# ---------------------------------------------------------------------------
# General exact recursive Pauli-vocabulary prover (with symmetry orbits!)
# ---------------------------------------------------------------------------

def lift_pauli_from_proj(x_sub: int, z_sub: int, s_sub: int, n: int, xg: int, zg: int, sg: int) -> Tuple[int, int, int]:
    """Lift an (n-1)-qubit signed Pauli to the canonical n-qubit Pauli commuting with g = (xg, zg, sg)
    matching `pauli_project_down(comps, n, xg, zg, sg)`.
    """
    if xg == 0:
        q = (zg & -zg).bit_length() - 1
        low = (1 << q) - 1
        x0 = (x_sub & low) | ((x_sub & ~low) << 1)
        z0 = (z_sub & low) | ((z_sub & ~low) << 1)  # bit q of z is 0
        xq = bin(x0 & zg).count("1") & 1
        return x0 | (xq << q), z0, s_sub
    else:
        q = (xg & -xg).bit_length() - 1
        low = (1 << q) - 1
        x0 = (x_sub & low) | ((x_sub & ~low) << 1)  # bit q of x is 0
        z0 = (z_sub & low) | ((z_sub & ~low) << 1)
        zq = (bin(x0 & zg).count("1") ^ bin(z0 & xg).count("1")) & 1
        return x0, z0 | (zq << q), s_sub


def project_pauli_to_proj(x: int, z: int, s: int, n: int, xg: int, zg: int, sg: int) -> Tuple[int, int, int]:
    """Project an n-qubit signed Pauli commuting with g = (xg, zg, sg) down to the (n-1)-qubit
    -1 eigenspace of g (where -g acts as +I).
    """
    if xg == 0:
        q = (zg & -zg).bit_length() - 1
        if (z >> q) & 1:
            x, z, s = pauli_mul_commuting(x, z, s, xg, zg, sg ^ 1)
    else:
        q = (xg & -xg).bit_length() - 1
        if (x >> q) & 1:
            x, z, s = pauli_mul_commuting(x, z, s, xg, zg, sg ^ 1)
    low = (1 << q) - 1
    x_sub = (x & low) | ((x >> 1) & ~low)
    z_sub = (z & low) | ((z >> 1) & ~low)
    return x_sub, z_sub, s


def build_projected_group(n: int, g_rep: Tuple[int, int, int], gens_with_inv: List[Tuple], max_stab_gens: int = 24):
    """Compute Schreier generators of Stab_G(g_rep), transport them to (n-1)-qubit Paulis via
    lift/project, and return `(orbit_fn, sub_gens_with_inv)` with O(1) table-backed generators
    so multi-level recursion (n=7 -> n=6 -> n=5) preserves full exact symmetry at every depth!
    """
    xg, zg, sg = g_rep
    g_code = pauli_code(xg, zg, sg, n)
    word: Dict[int, List[int]] = {g_code: []}
    queue = [g_code]
    stab_words: List[List[Tuple[int, bool]]] = []

    def apply_step(code: int, gi: int, is_inv: bool) -> int:
        x, z, s = pauli_decode(code, n)
        fn = gens_with_inv[gi][1] if is_inv else gens_with_inv[gi][0]
        nx, nz, ns = fn(x, z, s)
        return pauli_code(nx, nz, ns, n)

    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        wu = word[u]
        for gi in range(len(gens_with_inv)):
            v = apply_step(u, gi, False)
            if v not in word:
                word[v] = wu + [gi]
                queue.append(v)
            elif len(stab_words) < max_stab_gens * 4:
                sw = [(idx, False) for idx in wu] + [(gi, False)] + [(idx, True) for idx in reversed(word[v])]
                if sw:
                    stab_words.append(sw)

    nm1 = n - 1
    total_sub = 2 * (1 << (2 * nm1))
    sub_codes = [pauli_code(x, z, s, nm1) for x in range(1 << nm1) for z in range(1 << nm1) if (x or z) for s in (0, 1)]
    sub_idx = {c: i for i, c in enumerate(sub_codes)}
    parent = list(range(len(sub_codes)))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    probes = [sub_codes[i] for i in range(0, min(len(sub_codes), 16), 3)]
    seen_sigs = set()
    sub_gens_with_inv = []
    for sw in stab_words:
        if len(sub_gens_with_inv) >= max_stab_gens:
            break

        def eval_sub(c_sub: int) -> int:
            xs, zs, ss = pauli_decode(c_sub, nm1)
            xl, zl, sl = lift_pauli_from_proj(xs, zs, ss, n, xg, zg, sg)
            cur = pauli_code(xl, zl, sl, n)
            for gi, is_inv in sw:
                cur = apply_step(cur, gi, is_inv)
            xr, zr, sr = pauli_decode(cur, n)
            xp, zp, sp = project_pauli_to_proj(xr, zr, sr, n, xg, zg, sg)
            return pauli_code(xp, zp, sp, nm1)

        sig = tuple(eval_sub(pc) for pc in probes)
        if sig in seen_sigs or sig == tuple(probes):
            continue
        seen_sigs.add(sig)
        fwd_tbl = [0] * total_sub
        inv_tbl = [0] * total_sub
        for i, c_sub in enumerate(sub_codes):
            img_c = eval_sub(c_sub)
            fwd_tbl[c_sub] = img_c
            inv_tbl[img_c] = c_sub
            if img_c in sub_idx:
                union(i, sub_idx[img_c])

        def _make_fn(tbl, bits):
            mask = (1 << bits) - 1
            def _f(x: int, z: int, s: int) -> Tuple[int, int, int]:
                c = tbl[(((x << bits) | z) << 1) | (s & 1)]
                return ((c >> (bits + 1)) & mask, (c >> 1) & mask, c & 1)
            return _f

        sub_gens_with_inv.append((_make_fn(fwd_tbl, nm1), _make_fn(inv_tbl, nm1)))

    orb_map = {c: find(i) for i, c in enumerate(sub_codes)}
    return (lambda x, z, s, _n: (orb_map[pauli_code(x, z, s, nm1)],)), sub_gens_with_inv


def build_projected_orbit_fn(n: int, g_rep: Tuple[int, int, int], gens_with_inv: List[Tuple], max_stab_gens: int = 24):
    orb_fn, _ = build_projected_group(n, g_rep, gens_with_inv, max_stab_gens=max_stab_gens)
    return orb_fn


def detect_qubit_swap_symmetries(T_fp: np.ndarray, n: int, p: int = P1) -> List[List[int]]:
    """Find partition of qubits {0..n-1} into equivalence classes where swapping any two qubits
    in the same class preserves the Q(i)-span of T_fp identically (verified exactly mod p).
    This gives a 100% sound S_{c1} x S_{c2} x ... symmetry subgroup at EVERY recursion depth!
    """
    piv_t, bas_t = rref_basis_mod([T_fp[i] for i in range(T_fp.shape[0])], p)
    dim = 1 << n
    idx = np.arange(dim, dtype=np.int64)
    parent = list(range(n))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(n):
        for j in range(i + 1, n):
            if find(i) == find(j):
                continue
            # Swap bit i and bit j in index
            bi = (idx >> i) & 1
            bj = (idx >> j) & 1
            swapped = idx ^ ((bi ^ bj) * ((1 << i) | (1 << j)))
            T_sw = T_fp[:, swapped]
            # Check if T_sw lies inside span(T_fp) (same dim => equal span!)
            R = reduce_matrix_mod(T_sw, piv_t, bas_t, p)
            if not R.any():
                parent[find(j)] = find(i)

    groups: Dict[int, List[int]] = {}
    for q in range(n):
        groups.setdefault(find(q), []).append(q)
    return list(groups.values())


def make_perm_orbit_fn(classes: List[List[int]]):
    """Build exact canonical orbit key for (x, z, s) under the product of symmetric groups on `classes`."""
    if all(len(c) == 1 for c in classes):
        return None
    # For each class, only the multiset of Pauli letters (nx, ny, nz) on that class matters (sign is unchanged by qubit swaps!)
    class_masks = [sum(1 << q for q in c) for c in classes]

    def key_fn(x: int, z: int, s: int, n: int) -> Tuple:
        out = []
        for cm in class_masks:
            xm = x & cm
            zm = z & cm
            out.append((bin(xm & ~zm).count("1"), bin(xm & zm).count("1"), bin(zm & ~xm).count("1")))
        out.append(s)
        return tuple(out)

    return key_fn


def prove_rank_ge(
    comps: List[Tuple[np.ndarray, np.ndarray]],
    n: int,
    target_lb: int,
    orbit_fn=None,
    verbose: bool = False,
    depth_indent: str = "",
    max_cheap_frac: float = 0.45,
    gens_with_inv: Optional[List[Tuple]] = None,
    max_vocab: int = 0,
) -> Tuple[bool, Optional[Tuple], Dict]:
    """Attempt to certify chi(comps) >= target_lb (i.e. exclude rank r = target_lb - 1).

    Soundness invariant: returns `certified_ge = True` ONLY when an exact proof of chi >= target_lb
    succeeded. Returning `False` early (e.g. if the cheap Pauli set exceeds `max_cheap_frac` of all
    signed Paulis, indicating chi <= r) is always sound — in parent calls it conservatively keeps
    the Pauli in the cheap set C.
    """
    r = target_lb - 1
    T_fp_raw = np.stack([zi_to_fp(re, im, P1, I1) for re, im in comps], axis=0)
    piv_t, T_fp = rref_basis_mod([T_fp_raw[i] for i in range(T_fp_raw.shape[0])], P1)
    d = len(piv_t)
    if d == 0:
        return (target_lb <= 0), (), {"dim": 0}
    if r < d:
        return True, None, {"dim": d, "reason": "dim_bound"}
    # Also handle r == 1 directly at any n via exact stabilizer-group test (is_stabilizer)!
    if r == 1:
        # d == 1 here: a 1D vector is a stabilizer state iff it has 2^n - 1 signed Pauli stabilizers
        # Wait: for n <= 3 handled above; for n >= 4, check quickly if support is an affine subspace of size 2^k with Z_4 quadratic phase!
        v = T_fp[0]
        nz = np.flatnonzero(v)
        sz = len(nz)
        if sz == 0 or (sz & (sz - 1)) != 0:
            return True, None, {"n": n, "r": 1, "reason": "support_not_pow2"}
        # Check if nz ^ nz[0] is closed under XOR (an affine subspace!)
        h = int(nz[0])
        shifted = set(int(x ^ h) for x in nz)
        # Extract GF(2) basis of shifted
        pivs = {}
        basis = []
        for x in sorted(shifted):
            if x == 0:
                continue
            y = x
            for pb, bv in sorted(pivs.items(), reverse=True):
                if (y >> pb) & 1:
                    y ^= bv
            if y:
                pivs[y.bit_length() - 1] = y
                basis.append(x)
        if len(shifted) != (1 << len(basis)):
            return True, None, {"n": n, "r": 1, "reason": "support_not_affine"}
        # Normalize ratios v[x] / v[h] mod P1 — must all lie in {1, I1, -1, -I1} and satisfy quadratic identity!
        inv0 = pow(int(v[h]), P1 - 2, P1)
        lut = {1: 0, I1: 1, P1 - 1: 2, P1 - I1: 3}
        exps = {}
        for x in shifted:
            val = (int(v[x ^ h]) * inv0) % P1
            if val not in lut:
                return True, None, {"n": n, "r": 1, "reason": "ratio_not_i_pow"}
            exps[x] = lut[val]
        # Quadratic test over F_2^k: e(a ^ b) - e(a) - e(b) mod 4 must be in {0, 2} and bilinear!
        k = len(basis)
        L = [exps[basis[i]] for i in range(k)]
        Q = [[0] * k for _ in range(k)]
        for i in range(k):
            for j in range(i + 1, k):
                diff = (exps[basis[i] ^ basis[j]] - L[i] - L[j]) % 4
                if diff not in (0, 2):
                    return True, None, {"n": n, "r": 1, "reason": "not_quadratic"}
                Q[i][j] = diff // 2
        for mask in range(1 << k):
            x = 0
            e = 0
            for i in range(k):
                if (mask >> i) & 1:
                    x ^= basis[i]
                    e += L[i]
                    for j in range(i + 1, k):
                        if (mask >> j) & 1:
                            e += 2 * Q[i][j]
            if (e % 4) != exps[x]:
                return True, None, {"n": n, "r": 1, "reason": "phase_mismatch"}
        return False, (0,), {"n": n, "r": 1, "reason": "is_stabilizer"}
    if n <= 3 and r <= 3:
        w = exact_rank_le_small(T_fp, n, r, P1)
        if w is not None:
            return False, w, {"n": n, "r": r, "method": "exhaustive_small"}
        return True, None, {"n": n, "r": r, "method": "exhaustive_small"}

    # Groundbreaking O(N) Codimension-0/1 shortcut for n <= 4 when d >= r - 1!
    # Covers (d=4, r=5), (d=4, r=4), (d=3, r=4), (d=2, r=3), (d=1, r=2) on n=4 in ~1.5ms!
    if n <= 4 and r >= 2 and d >= r - 1 and _CKERN is not None and hasattr(_CKERN, "exact_codim0_or_1_c"):
        get_all_stabs_fp(n)
        Vn_u = _STAB_U32_CACHE[n]
        T_u = np.ascontiguousarray(T_fp % P1, dtype=np.uint32)
        hit = _CKERN.exact_codim0_or_1_c(
            T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), d, r,
            Vn_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), Vn_u.shape[0], Vn_u.shape[1],
            ctypes.c_uint32(P1),
        )
        if hit == 0:
            return True, None, {"n": n, "r": r, "method": "codim01_direct"}
        if hit == 1:
            return False, (0,), {"n": n, "r": r, "method": "codim01_direct"}

    # Auto-detect qubit-permutation symmetries when no custom orbit_fn is supplied!
    if orbit_fn is None and n >= 4:
        classes = detect_qubit_swap_symmetries(T_fp, n, P1)
        orbit_fn = make_perm_orbit_fn(classes)

    # Build orbits of all 2*(4^n - 1) non-identity signed Paulis
    orbits: Dict[Tuple, List[int]] = {}
    dim_n = 1 << n
    for x in range(dim_n):
        for z in range(dim_n):
            if x == 0 and z == 0:
                continue
            for s in (0, 1):
                c = pauli_code(x, z, s, n)
                key = orbit_fn(x, z, s, n) if orbit_fn is not None else (c,)
                orbits.setdefault(key, []).append(c)

    if verbose:
        print(f"{depth_indent}[n={n}, exclude r={r}] {len(orbits)} Pauli orbits (dim={d})", flush=True)

    # For each orbit representative g, test if chi((I - g) T) >= r (if yes, g is NOT in cheap set C_{r-1}!)
    cheap_codes: Set[int] = set()
    cheap_pair_codes: Set[int] = set()  # chi((I-g) T) <= r - 2 (allowed to be shared by 2 terms!)
    orbit_lbs = {}
    total_paulis = 2 * ((1 << (2 * n)) - 1)
    cheap_cap = int(total_paulis * max_cheap_frac)
    t0 = time.time()
    sorted_orbs = sorted(orbits.items(), key=lambda kv: -len(kv[1]))

    # Lazy pair_cheap optimization: compute cheap_codes first, enumerate vocab, and ONLY compute
    # pair_cheap on orbits whose Paulis actually appear in >= 2 vocabulary states!
    cheap_orbits: List[Tuple[Tuple, List[int]]] = []
    if n == 5 and 3 <= r <= 6 and _CKERN is not None and hasattr(_CKERN, "batch_proj_n5_c"):
        get_all_stabs_fp(3)
        get_all_stabs_fp(4)
        V3_u = _STAB_U32_CACHE[3]
        V4_u = _STAB_U32_CACHE[4]
        T_u = np.ascontiguousarray(T_fp % P1, dtype=np.uint32)
        rep_codes = np.array([members[0] for _, members in sorted_orbs], dtype=np.int32)
        orb_sizes = np.array([len(members) for _, members in sorted_orbs], dtype=np.int32)
        out_lb = np.zeros(len(sorted_orbs), dtype=np.int32)
        cheap_cap_n4 = int(510 * max_cheap_frac)
        aborted = _CKERN.batch_proj_n5_c(
            T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), d, r,
            rep_codes.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            orb_sizes.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            len(sorted_orbs),
            V3_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), V3_u.shape[0],
            V4_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), V4_u.shape[0],
            ctypes.c_uint32(P1), ctypes.c_uint32(I1), cheap_cap, cheap_cap_n4,
            out_lb.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        )
        if aborted == 1:
            return False, None, {"n": n, "r": r, "aborted": True}
        for oi, (okey, members) in enumerate(sorted_orbs):
            lb_val = int(out_lb[oi])
            orbit_lbs[okey] = lb_val
            if lb_val < r:
                cheap_codes.update(members)
                cheap_orbits.append((okey, members))
    elif n == 4 and 2 <= r <= 5 and _CKERN is not None and hasattr(_CKERN, "batch_proj_exact_n4_c"):
        get_all_stabs_fp(3)
        V3_u = _STAB_U32_CACHE[3]
        T_u = np.ascontiguousarray(T_fp % P1, dtype=np.uint32)
        rep_codes = np.array([members[0] for _, members in sorted_orbs], dtype=np.int32)
        orb_sizes = np.array([len(members) for _, members in sorted_orbs], dtype=np.int32)
        out_lb = np.zeros(len(sorted_orbs), dtype=np.int32)
        aborted = _CKERN.batch_proj_exact_n4_c(
            T_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), d, r,
            rep_codes.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            orb_sizes.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            len(sorted_orbs),
            V3_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)), V3_u.shape[0],
            ctypes.c_uint32(P1), ctypes.c_uint32(I1), cheap_cap,
            out_lb.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        )
        if aborted == 1:
            return False, None, {"n": n, "r": r, "aborted": True}
        for oi, (okey, members) in enumerate(sorted_orbs):
            lb_val = int(out_lb[oi])
            if lb_val == -2:
                x, z, s = pauli_decode(members[0], n)
                proj = pauli_project_down(comps, n, x, z, s)
                ok_r, _, _ = prove_rank_ge(proj, n - 1, r, orbit_fn=None, verbose=False, max_cheap_frac=max_cheap_frac)
                if ok_r:
                    lb_val = r
                else:
                    lb_val = r - 1
                    cheap_orbits.append((okey, members))
            orbit_lbs[okey] = lb_val
            if lb_val < r:
                cheap_codes.update(members)
                if len(cheap_codes) > cheap_cap:
                    return False, None, {"n": n, "r": r, "cheap": len(cheap_codes), "aborted": True}
                if lb_val <= r - 2:
                    cheap_pair_codes.update(members)
    else:
        for oi, (okey, members) in enumerate(sorted_orbs):
            x, z, s = pauli_decode(members[0], n)
            proj = pauli_project_down(comps, n, x, z, s)
            sub_orb = None
            sub_gens = None
            if gens_with_inv and n >= 6:
                sub_orb, sub_gens = build_projected_group(n, (x, z, s), gens_with_inv, max_stab_gens=16)
            ok_r, _, _ = prove_rank_ge(
                proj, n - 1, r, orbit_fn=sub_orb, verbose=False,
                max_cheap_frac=min(max_cheap_frac, 0.45), gens_with_inv=sub_gens,
                max_vocab=(256 if max_vocab == 0 else max_vocab),
            )
            if ok_r:
                orbit_lbs[okey] = r
            else:
                cheap_codes.update(members)
                cheap_orbits.append((okey, members))
                orbit_lbs[okey] = r - 1
                if len(cheap_codes) > cheap_cap:
                    if verbose:
                        print(f"{depth_indent}  early abort: cheap={len(cheap_codes)} > cap={cheap_cap} (sound: treat as <= r)", flush=True)
                    return False, None, {"n": n, "r": r, "cheap": len(cheap_codes), "aborted": True}
            if verbose and (oi + 1) % 5 == 0 or (verbose and oi == len(orbits) - 1):
                print(f"{depth_indent}  checked {oi+1}/{len(orbits)} orbits ({time.time()-t0:.1f}s) | cheap={len(cheap_codes)}", flush=True)

    # Enumerate vocabulary!
    t1 = time.time()
    if max_vocab > 0 and _CKERN is not None and hasattr(_CKERN, "enumerate_vocab_c") and 1 <= n <= 8:
        codes_arr = np.array(sorted(cheap_codes), dtype=np.int32)
        out_buf = np.empty(max_vocab * 3 * n, dtype=np.int32)
        cnt = _CKERN.enumerate_vocab_c(
            n,
            codes_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            len(codes_arr),
            out_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            max_vocab,
        )
        if cnt == -1:
            return False, None, {"n": n, "r": r, "cheap": len(cheap_codes), "vocab_capped": True}
        arr = out_buf[: cnt * 3 * n].reshape(cnt, n, 3)
        vocab_groups = [[(int(arr[i, j, 0]), int(arr[i, j, 1]), int(arr[i, j, 2])) for j in range(n)] for i in range(cnt)]
    else:
        vocab_groups = enumerate_vocabulary_groups(n, cheap_codes)
    if verbose:
        print(f"{depth_indent}  vocab_groups = {len(vocab_groups)} (enum {time.time()-t1:.2f}s)", flush=True)
    if len(vocab_groups) < r:
        if len(vocab_groups) < d:
            return True, None, {"n": n, "r": r, "cheap": len(cheap_codes), "vocab": len(vocab_groups)}
        V = np.stack([stab_group_to_state_fp(g, n, P1, I1) for g in vocab_groups], axis=0)
        piv_v, bas_v = rref_basis_mod([V[i] for i in range(len(V))], P1)
        T_red = reduce_matrix_mod(T_fp, piv_v, bas_v, P1)
        if not T_red.any():
            return False, tuple(range(len(V))), {"n": n, "r": r, "vocab": len(V)}
        return True, None, {"n": n, "r": r, "cheap": len(cheap_codes), "vocab": len(vocab_groups)}

    # Build F_p vectors + signed-group sets for vocabulary
    V = np.stack([stab_group_to_state_fp(g, n, P1, I1) for g in vocab_groups], axis=0)
    if r <= 2:
        w = can_span_within_2_mod(T_fp, V, [], P1)
        return (w is None), w, {"n": n, "r": r, "cheap": len(cheap_codes), "vocab": len(V)}

    # Build pairwise compatibility bitsets: lazily compute pair_cheap ONLY on cheap orbits
    # whose Paulis actually appear in >= 2 vocabulary states!
    full_groups: List[Set[int]] = []
    pauli_freq: Dict[int, int] = {}
    for gens in vocab_groups:
        elems = [(0, 0, 0)]
        for gx, gz, gs in gens:
            elems = elems + [pauli_mul_commuting(gx, gz, gs, hx, hz, hs) for hx, hz, hs in elems]
        fg = {pauli_code(x, z, s, n) for x, z, s in elems if (x or z)}
        full_groups.append(fg)
        for c in fg:
            pauli_freq[c] = pauli_freq.get(c, 0) + 1

    if cheap_orbits and r >= 2:
        for okey, members in cheap_orbits:
            if any(pauli_freq.get(c, 0) >= 2 for c in members):
                x, z, s = pauli_decode(members[0], n)
                proj = pauli_project_down(comps, n, x, z, s)
                sub_orb = None
                if gens_with_inv and n >= 6:
                    sub_orb, _ = build_projected_group(n, (x, z, s), gens_with_inv, max_stab_gens=16)
                ok_rm1, _, _ = prove_rank_ge(
                    proj, n - 1, r - 1, orbit_fn=sub_orb, verbose=False,
                    max_cheap_frac=min(max_cheap_frac, 0.45), max_vocab=256,
                )
                if not ok_rm1:
                    orbit_lbs[okey] = r - 2
                    cheap_pair_codes.update(members)

    # Forbidden shared Paulis = cheap_codes \ cheap_pair_codes
    forbid_shared = cheap_codes - cheap_pair_codes
    nv = len(V)
    # Map each forbidden Pauli -> bitmask of vocab states containing it
    compat = [(1 << nv) - 1 for _ in range(nv)]
    for i in range(nv):
        compat[i] ^= (1 << i)
    if forbid_shared:
        pauli_holders: Dict[int, List[int]] = {}
        for i, grp in enumerate(full_groups):
            for c in grp:
                if c in forbid_shared:
                    pauli_holders.setdefault(c, []).append(i)
        for holders in pauli_holders.values():
            if len(holders) > 1:
                m = 0
                for idx in holders:
                    m |= (1 << idx)
                for idx in holders:
                    compat[idx] &= ~m

    # Symmetry-reduce first vertex WLOG using gens_with_inv when nv is non-trivial!
    seed_tuples = None
    if gens_with_inv and nv >= 16 and r >= 3:
        key_to_idx = {frozenset(fg): i for i, fg in enumerate(full_groups)}
        gen_perms = []
        valid_sym = True
        for f, _ in gens_with_inv:
            perm = [0] * nv
            for i, fg in enumerate(full_groups):
                img = frozenset(pauli_code(*f(*pauli_decode(c, n)), n) for c in fg)
                if img not in key_to_idx:
                    valid_sym = False
                    break
                perm[i] = key_to_idx[img]
            if not valid_sym:
                break
            gen_perms.append(perm)
        if valid_sym and gen_perms:
            seen_v = [False] * nv
            seed_tuples = []
            for i in range(nv):
                if seen_v[i]:
                    continue
                seed_tuples.append((i,))
                q = [i]
                seen_v[i] = True
                while q:
                    u = q.pop()
                    for perm in gen_perms:
                        w = perm[u]
                        if not seen_v[w]:
                            seen_v[w] = True
                            q.append(w)

    # Recursive search choosing r - 2 mutually compatible terms, then O(|avail|) quotient-pair check!
    if _CKERN is not None and hasattr(_CKERN, "search_k_c") and T_fp.shape[1] <= 512 and r >= 3:
        sol, _ = search_k_fast(T_fp, V, compat, r, p=P1, seed_tuples=seed_tuples)
        return (sol is None), sol, {"n": n, "r": r, "cheap": len(cheap_codes), "pair_cheap": len(cheap_pair_codes), "vocab": nv}

    def search_k(chosen: List[int], avail_mask: int) -> Optional[Tuple[int, ...]]:
        need = r - len(chosen)
        if need == 2:
            if avail_mask == 0:
                return None
            # Extract available indices
            idxs = []
            m = avail_mask
            while m:
                lb = m & -m
                idxs.append(lb.bit_length() - 1)
                m ^= lb
            res = can_span_within_2_mod(T_fp, V[idxs], [V[i] for i in chosen], P1)
            if res is not None:
                return tuple(chosen) + tuple(idxs[j] for j in res)
            return None
        m = avail_mask
        while m:
            lb = m & -m
            i = lb.bit_length() - 1
            m ^= lb
            # Only consider j > i (bits strictly above i) that are compatible with i
            next_avail = m & compat[i]
            res = search_k(chosen + [i], next_avail)
            if res is not None:
                return res
        return None

    w = search_k([], (1 << nv) - 1)
    return (w is None), w, {"n": n, "r": r, "cheap": len(cheap_codes), "pair_cheap": len(cheap_pair_codes), "vocab": nv}


if __name__ == "__main__":
    # Control tests (fast, 1 CPU core!)
    for m, lb in [(5, 3), (6, 3)]:
        t0 = time.time()
        ok, w, st = prove_rank_ge(target_cat(m), m - 1, lb, verbose=True)
        print(f"CONTROL cat-{m} >= {lb}: certified={ok} ({time.time()-t0:.2f}s) stats={st}")
    t0 = time.time()
    ok, w, st = prove_rank_ge(target_sqrtT(4), 4, 5, verbose=True)
    print(f"CONTROL sqrtT-4 >= 5: certified={ok} ({time.time()-t0:.2f}s) stats={st}")
