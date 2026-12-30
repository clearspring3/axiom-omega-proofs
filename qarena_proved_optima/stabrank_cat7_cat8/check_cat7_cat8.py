"""AXIOM-OMEGA Exact Independent Checker for QArena `stabrank / cat-7` and `stabrank / cat-8` (r* = 6).

Zero floating-point arithmetic anywhere: exact Z[i] and split-prime F_p (P1 = 2147483497, P2 = 2147483489)
arithmetic only. Single-threaded, self-contained replay.

Certifies:
1. Upper bounds: exact Z[i] verification of accepted 6-term witnesses `cat7_witness_2297.json` (QArena #116)
   and `cat8_witness_2298.json` (QArena #117) against the exact `stabrank.py` target definitions.
2. Symmetry verification: checks directly on all 64 computational amplitudes that the 4 generators
   (swap(0,1), 7-cycle, J_0 J_1, K = S^7 o conj) fix |cat_7> up to a nonzero scalar, partitioning the
   8,190 non-identity signed 6-qubit Paulis into 12 orbits.
3. Projected lower bounds: for each of the 12 orbit representatives g, recursively certifies the exact
   stabilizer-rank lower bound on the 5-qubit projection (I - g) c_7 via our Pauli-vocabulary engine.
4. Top-level exclusion (r = 5): enumerates all 1,088 6-qubit stabilizer states whose entire 63-element
   signed Pauli group lies in the cheap set (1,666 Paulis), enforces pairwise compatibility (only 140
   Paulis may be shared by 2 terms), and exhaustively verifies via symmetry-reduced pivot pairs +
   exact quotient-pair hashing that NO 5-term subset spans c_7 (verified over P1 and cross-checked over P2).
5. Immediate corollary (`cat-8`): projecting qubit 7 of |cat_8> onto |0> yields |cat_7>, so
   chi(cat_8) >= chi(cat_7) >= 6, establishing chi(cat_7) = chi(cat_8) = 6.
"""
from __future__ import annotations

import json
import os
import sys
import time
from typing import Dict, List, Set, Tuple

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FACTORY = os.path.join(os.path.dirname(HERE), "stabrank_factory")
sys.path.insert(0, FACTORY)

import pv_prover as pp
from pv_engine import I1, I2, P1, P2, PAR, POP, pauli_project_down, target_cat, zi_to_fp


def eval_qarena_state(st: dict, n: int) -> Tuple[np.ndarray, np.ndarray]:
    """Exact Z[i] evaluation of a QArena `stabrank.py` affine stabilizer state {h, G, Q, L}."""
    h = int(st["h"][::-1], 2)
    G = [int(g[::-1], 2) for g in st["G"]]
    Q = st["Q"]
    L = st["L"]
    k = len(G)
    dim = 1 << n
    re = np.zeros(dim, dtype=np.int64)
    im = np.zeros(dim, dtype=np.int64)
    for y in range(1 << k):
        x = h
        e = 0
        for t in range(k):
            if (y >> t) & 1:
                x ^= G[t]
                e += L[t]
        for a, b in Q:
            if ((y >> a) & 1) and ((y >> b) & 1):
                e += 2
        e &= 3
        if e == 0:
            re[x] += 1
        elif e == 1:
            im[x] += 1
        elif e == 2:
            re[x] -= 1
        else:
            im[x] -= 1
    return re, im


def cat_full_target(m: int) -> Tuple[np.ndarray, np.ndarray]:
    """Exact QArena `stabrank.py` target for cat-m: i^(w/2) on even weight w, 0 on odd."""
    x = np.arange(1 << m, dtype=np.int64)
    w = POP[x]
    even = (w % 2 == 0).astype(np.int64)
    e = (w // 2) & 3
    re = np.where(e == 0, 1, np.where(e == 2, -1, 0)) * even
    im = np.where(e == 1, 1, np.where(e == 3, -1, 0)) * even
    return re, im


def check_witness_exact(path: str, m: int) -> None:
    """Verify witness JSON spans cat-m over Q(i) exactly (checked mod P1 and P2)."""
    art = json.load(open(path, encoding="utf-8"))
    assert art["n"] == m and len(art["states"]) == 6
    tre, tim = cat_full_target(m)
    cols_re, cols_im = zip(*(eval_qarena_state(st, m) for st in art["states"]))
    for p, iu in [(P1, I1), (P2, I2)]:
        T_v = zi_to_fp(tre, tim, p, iu)
        S_vs = [zi_to_fp(r, i, p, iu) for r, i in zip(cols_re, cols_im)]
        piv, bas = pp.rref_basis_mod(S_vs, p)
        rem = pp.reduce_matrix_mod(T_v[None, :], piv, bas, p)
        assert not rem.any(), f"Witness {path} failed span check mod {p}!"
    print(f"[PASS] Witness {os.path.basename(path)}: exact 6-term span verified for cat-{m} (mod P1 & P2)")


# ---------------------------------------------------------------------------
# Exact symmetry group of |cat_7> in the compressed 6-qubit picture c_7
# ---------------------------------------------------------------------------

def lift6_to_7(x6: int, z6: int, s: int) -> Tuple[int, int, int]:
    return x6 | (int(PAR[x6]) << 6), z6, s


def proj7_to_6(x7: int, z7: int, s: int) -> Tuple[int, int, int]:
    if (z7 >> 6) & 1:
        x7, z7, s = pp.pauli_mul_commuting(x7, z7, s, 0, 0x7F, 0)
    assert ((z7 >> 6) & 1) == 0
    assert ((x7 >> 6) & 1) == int(PAR[x7 & 0x3F])
    return x7 & 0x3F, z7 & 0x3F, s


def act_perm7(x7: int, z7: int, s: int, perm: List[int]) -> Tuple[int, int, int]:
    nx = nz = 0
    for q in range(7):
        if (x7 >> q) & 1:
            nx |= 1 << perm[q]
        if (z7 >> q) & 1:
            nz |= 1 << perm[q]
    return nx, nz, s


def act_J0J1(x7: int, z7: int, s: int) -> Tuple[int, int, int]:
    nx, nz, ns = x7, z7, s
    for q in (0, 1):
        xb, zb = (x7 >> q) & 1, (z7 >> q) & 1
        if xb == 1 and zb == 0:
            nz |= 1 << q
        elif xb == 1 and zb == 1:
            nz ^= 1 << q
        elif xb == 0 and zb == 1:
            ns ^= 1
    return nx, nz, ns


def act_K(x7: int, z7: int, s: int) -> Tuple[int, int, int]:
    nx, nz, ns = x7, z7, s
    for q in range(7):
        xb, zb = (x7 >> q) & 1, (z7 >> q) & 1
        if xb == 1 and zb == 0:
            nz |= 1 << q
        elif xb == 1 and zb == 1:
            nz ^= 1 << q
    return nx, nz, ns


GENS7 = [
    lambda x, z, s: act_perm7(x, z, s, [1, 0, 2, 3, 4, 5, 6]),
    lambda x, z, s: act_perm7(x, z, s, [1, 2, 3, 4, 5, 6, 0]),
    act_J0J1,
    act_K,
]


def verify_symmetries_on_cat7() -> None:
    """Explicitly assert all 4 symmetry generators fix |cat_7> up to scalar on all 128 amplitudes."""
    re, im = cat_full_target(7)
    v = re + 1j * im  # only used for exact integer equality? No, do pure Z[i] tuple arithmetic!
    zvec = [(int(re[x]), int(im[x])) for x in range(128)]

    def z_mul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def z_ipow(e):
        return [(1, 0), (0, 1), (-1, 0), (0, -1)][e & 3]

    # 1 & 2: qubit permutations preserve Hamming weight identically -> fix zvec!
    for perm in ([1, 0, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 0]):
        for x in range(128):
            nx = sum(((x >> q) & 1) << perm[q] for q in range(7))
            assert zvec[nx] == zvec[x]

    # 3: J_0 J_1 where J|0>=|1>, J|1>=-i|0> => J|b> = (-i)^b |1-b>
    # On qubits 0,1: J_0 J_1 |x> = (-i)^{x0 + x1} |x ^ 3>
    # So (J_0 J_1 psi)[x] = (-i)^{((x^3)&1) + (((x^3)>>1)&1)} psi[x ^ 3]
    # Check proportionality to psi: ratio at x=0 is psi[3] * (-i)^2 / psi[0] = (i) * (-1) / 1 = -i!
    ratio = (0, -1)
    for x in range(128):
        src = x ^ 3
        b0, b1 = src & 1, (src >> 1) & 1
        out_x = z_mul(z_ipow(3 * (b0 + b1)), zvec[src])
        assert out_x == z_mul(ratio, zvec[x]), f"J0J1 failed at {x}"

    # 4: K = S^7 o conj: K(psi)[x] = i^{pop(x)} * conj(psi[x]) == psi[x]!
    for x in range(128):
        c = (zvec[x][0], -zvec[x][1])
        out_x = z_mul(z_ipow(bin(x).count("1")), c)
        assert out_x == zvec[x], f"K failed at {x}"

    print("[PASS] All 4 symmetry generators verified directly on all 128 Z[i] amplitudes of |cat_7>")


def build_cat7_orbits():
    all_codes = [pp.pauli_code(x, z, s, 6) for x in range(64) for z in range(64) if (x or z) for s in (0, 1)]
    idx_of = {c: i for i, c in enumerate(all_codes)}
    parent = list(range(len(all_codes)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for i, c in enumerate(all_codes):
        x6, z6, s = pp.pauli_decode(c, 6)
        x7, z7, s7 = lift6_to_7(x6, z6, s)
        for fn in GENS7:
            nx7, nz7, ns7 = fn(x7, z7, s7)
            nx6, nz6, ns6 = proj7_to_6(nx7, nz7, ns7)
            union(i, idx_of[pp.pauli_code(nx6, nz6, ns6, 6)])

    orbs: Dict[int, List[int]] = {}
    for i, c in enumerate(all_codes):
        orbs.setdefault(find(i), []).append(c)
    return all_codes, orbs


def main() -> None:
    t_start = time.time()
    print("=== AXIOM-OMEGA Exact Proved-Optimum Replay: stabrank / cat-7 & cat-8 (r* = 6) ===")

    # 1. Verify accepted 6-term witnesses
    check_witness_exact(os.path.join(HERE, "cat7_witness_2297.json"), 7)
    check_witness_exact(os.path.join(HERE, "cat8_witness_2298.json"), 8)

    # 2. Verify CNOT compression cat_7 -> c_7 and postselection cat_8 -> cat_7
    re7, im7 = cat_full_target(7)
    re8, im8 = cat_full_target(8)
    assert np.array_equal(re8[:128], re7) and np.array_equal(im8[:128], im7)
    c7_re, c7_im = target_cat(7)[0]
    for y in range(64):
        x = y | (int(PAR[y]) << 6)
        assert re7[x] == c7_re[y] and im7[x] == c7_im[y]
    print("[PASS] CNOT-ladder compression (cat_7 -> c_7) and <0|_7 postselection (cat_8 -> cat_7) verified")

    # 3. Verify symmetries & compute 12 Pauli orbits
    verify_symmetries_on_cat7()
    all_codes, orbs = build_cat7_orbits()
    print(f"[INFO] 8,190 signed Paulis -> {len(orbs)} orbits, sizes = {sorted(len(v) for v in orbs.values())}")

    # 4. Certify projected 5-qubit ranks on each of the 12 orbit representatives (bottom-up + Schreier orbits!)
    def wrap6(fn7):
        def f6(x6, z6, s6):
            x7, z7, s7 = lift6_to_7(x6, z6, s6)
            nx7, nz7, ns7 = fn7(x7, z7, s7)
            return proj7_to_6(nx7, nz7, ns7)
        return f6

    gens6_with_inv = [
        (wrap6(lambda x, z, s: act_perm7(x, z, s, [1, 0, 2, 3, 4, 5, 6])),
         wrap6(lambda x, z, s: act_perm7(x, z, s, [1, 0, 2, 3, 4, 5, 6]))),
        (wrap6(lambda x, z, s: act_perm7(x, z, s, [1, 2, 3, 4, 5, 6, 0])),
         wrap6(lambda x, z, s: act_perm7(x, z, s, [6, 0, 1, 2, 3, 4, 5]))),
        (wrap6(act_J0J1), wrap6(act_J0J1)),
        (wrap6(act_K), wrap6(act_K)),
    ]

    comps6 = target_cat(7)
    cheap_codes: Set[int] = set()
    pair_cheap_codes: Set[int] = set()
    triple_cheap_codes: Set[int] = set()

    for oi, (oid, members) in enumerate(sorted(orbs.items(), key=lambda kv: len(kv[1]))):
        x6, z6, s6 = pp.pauli_decode(members[0], 6)
        proj = pauli_project_down(comps6, 6, x6, z6, s6)
        sub_orb = pp.build_projected_orbit_fn(6, (x6, z6, s6), gens6_with_inv, max_stab_gens=32)
        t0 = time.time()
        # Bottom-up: stop immediately as soon as a witness of rank < lb is found!
        lb = 2
        ok3, _, _ = pp.prove_rank_ge(proj, 5, 3, orbit_fn=sub_orb, verbose=False)
        if not ok3:
            triple_cheap_codes.update(members)
            pair_cheap_codes.update(members)
            cheap_codes.update(members)
        else:
            lb = 3
            ok4, _, _ = pp.prove_rank_ge(proj, 5, 4, orbit_fn=sub_orb, verbose=False)
            if not ok4:
                pair_cheap_codes.update(members)
                cheap_codes.update(members)
            else:
                lb = 4
                ok5, _, _ = pp.prove_rank_ge(proj, 5, 5, orbit_fn=sub_orb, verbose=False)
                if not ok5:
                    cheap_codes.update(members)
                else:
                    lb = 5
        print(f"  orbit {oi+1:2d}/12 (size={len(members):4d}, rep=({x6:2d},{z6:2d},{s6})): chi_proj >= {lb} ({time.time()-t0:.2f}s)", flush=True)

    print(f"[INFO] Cheap sets: |C_4| = {len(cheap_codes)}, |C_3| = {len(pair_cheap_codes)}, |C_2| = {len(triple_cheap_codes)}")
    assert len(triple_cheap_codes) == 0, "Expected |C_2| = 0"

    # 5. Enumerate vocabulary groups in C_4
    t_v = time.time()
    vocab_groups = pp.enumerate_vocabulary_groups(6, cheap_codes)
    nv = len(vocab_groups)
    print(f"[INFO] Vocabulary size |V| = {nv} (enumerated in {time.time()-t_v:.2f}s)", flush=True)

    # Compute full signed groups for each vocabulary state + canonical key for symmetry reduction
    full_groups: List[Set[int]] = []
    group_key_to_idx: Dict[frozenset, int] = {}
    for i, gens in enumerate(vocab_groups):
        elems = [(0, 0, 0)]
        for gx, gz, gs in gens:
            elems = elems + [pp.pauli_mul_commuting(gx, gz, gs, hx, hz, hs) for hx, hz, hs in elems]
        fg = {pp.pauli_code(x, z, s, 6) for x, z, s in elems if (x or z)}
        full_groups.append(fg)
        group_key_to_idx[frozenset(fg)] = i

    # Build generator permutations on vocabulary indices 0..nv-1!
    vocab_gen_perms: List[List[int]] = []
    for fn in GENS7:
        perm = [0] * nv
        for i, fg in enumerate(full_groups):
            img = set()
            for c in fg:
                x6, z6, s6 = pp.pauli_decode(c, 6)
                x7, z7, s7 = lift6_to_7(x6, z6, s6)
                nx7, nz7, ns7 = fn(x7, z7, s7)
                nx6, nz6, ns6 = proj7_to_6(nx7, nz7, ns7)
                img.add(pp.pauli_code(nx6, nz6, ns6, 6))
            perm[i] = group_key_to_idx[frozenset(img)]
        vocab_gen_perms.append(perm)

    # Build pairwise compatibility bitsets (shared Paulis must lie in C_3)
    forbid_shared = cheap_codes - pair_cheap_codes
    compat = [(1 << nv) - 1 for _ in range(nv)]
    for i in range(nv):
        compat[i] ^= (1 << i)
    pauli_holders: Dict[int, List[int]] = {}
    for i, fg in enumerate(full_groups):
        for c in fg:
            if c in forbid_shared:
                pauli_holders.setdefault(c, []).append(i)
    for holders in pauli_holders.values():
        if len(holders) > 1:
            m = 0
            for idx in holders:
                m |= 1 << idx
            for idx in holders:
                compat[idx] &= ~m

    # Symmetry-reduce ordered compatible pairs (i, j) under G (acting on pairs!)
    # Every 5-term decomposition has a first pair (i, j) with j in compat[i].
    # By G-symmetry, WLOG (i, j) is an orbit representative of compatible ordered pairs!
    # Wait: compute orbits of compatible pairs (i, j) via BFS!
    seen_pair: Set[Tuple[int, int]] = set()
    pair_reps: List[Tuple[int, int]] = []
    for i in range(nv):
        m = compat[i]
        while m:
            lb = m & -m
            j = lb.bit_length() - 1
            m ^= lb
            if (i, j) in seen_pair:
                continue
            pair_reps.append((i, j))
            # BFS orbit of (i, j)
            q = [(i, j)]
            seen_pair.add((i, j))
            while q:
                a, b = q.pop()
                for perm in vocab_gen_perms:
                    na, nb = perm[a], perm[b]
                    if (na, nb) not in seen_pair:
                        seen_pair.add((na, nb))
                        q.append((na, nb))
                    if (nb, na) not in seen_pair:
                        seen_pair.add((nb, na))
                        q.append((nb, na))

    print(f"[INFO] Compatible pairs collapsed to ONLY {len(pair_reps)} symmetry orbit representatives!", flush=True)

    # 6. Exhaustively test every pivot triple (i, j, k) + quotient-pair hashing over BOTH P1 and P2!
    for pname, p, iu in [("P1", P1, I1), ("P2", P2, I2)]:
        t_p = time.time()
        T_fp = zi_to_fp(c7_re, c7_im, p, iu)[None, :]
        V = np.stack([pp.stab_group_to_state_fp(g, 6, p, iu) for g in vocab_groups], axis=0)
        triples_checked = 0
        for i, j in pair_reps:
            # All k compatible with both i and j (AND sharing no Pauli with both i & j since |C_2|=0!)
            common = compat[i] & compat[j]
            # Also exclude any k sharing ANY Pauli with both i and j
            shared_ij = full_groups[i] & full_groups[j]
            m = common
            cand_list = []
            while m:
                lb = m & -m
                k = lb.bit_length() - 1
                m ^= lb
                if not (full_groups[k] & shared_ij):
                    cand_list.append(k)
            for idx_k, k in enumerate(cand_list):
                # Remaining candidates l > k compatible with i, j, k
                rem_mask = common & compat[k]
                # Keep only l in cand_list[idx_k+1:] that are in rem_mask
                rem = [l for l in cand_list[idx_k + 1:] if (rem_mask >> l) & 1]
                if len(rem) < 2:
                    continue
                triples_checked += 1
                res = pp.can_span_within_2_mod(T_fp, V[rem], [V[i], V[j], V[k]], p)
                if res is not None:
                    raise AssertionError(f"UNEXPECTED RANK-5 WITNESS FOUND mod {pname}: {(i, j, k, res)}")
        print(f"[PASS] Exact rank-5 exclusion mod {pname}={p}: checked {triples_checked} pivot triples in {time.time()-t_p:.2f}s — 0 solutions!")

    print(f"\n=== CERTIFIED: chi(cat_7) = 6 AND chi(cat_8) = 6 (total time: {time.time()-t_start:.2f}s) ===")


if __name__ == "__main__":
    main()
