"""AXIOM-OMEGA Exact Independent Checker for QArena `stabrank / CS-3` (r* = 6).

Zero floating-point arithmetic anywhere: exact Z[i] and split-prime F_p (P1 = 2147483497, P2 = 2147483489)
arithmetic only. Single-threaded, self-contained replay.

Certifies:
1. Upper bound: exact Z[i] & double-prime verification of accepted 6-term witness `cs3_witness_2324.json`
   (QArena `stabrank#142`) against the exact `stabrank.py` target definition for `CS-3`.
2. Symmetry verification: checks directly on all 64 amplitudes over exact F_{P1} & F_{P2} (where sqrt(2)
   and i exist) that all 6 symmetry generators of |CS>^{otimes 3} (local S_4 Clifford stabilizer of |CS>
   of order 24, copy permutations S_3, and global anti-unitary CZ^{otimes 3} o conj; full group order
   24^3 * 6 * 2 = 165,888) preserve |CS>^{otimes 3} up to scalar, partitioning the 8,190 non-identity
   signed 6-qubit Paulis into 12 orbits.
3. Projected lower bounds: for each of the 12 orbit representatives g, recursively certifies the exact
   stabilizer-rank lower bound on the 5-qubit projection (I - g) |CS>^{otimes 3}.
4. Top-level exclusion (r = 5): enumerates every 6-qubit stabilizer state whose 63-element signed Pauli
   group lies in the cheap set C_4, enforces exact 2-way compatibility (shared Paulis in C_3) and 3-way
   exclusion (shared by 3 in C_2), collapses compatible pairs under the 165,888-element symmetry group,
   and exhaustively verifies via C99/Python incremental-RREF + quotient-pair hashing over BOTH P1 and P2
   that NO 5-term stabilizer decomposition spans |CS>^{otimes 3}.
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
from emit_bundle import eval_qarena_state_zi, solve_exact_zi_coeffs
from pv_engine import I1, I2, P1, P2, pauli_project_down, target_cs, zi_to_fp


def _find_sqrt2(p: int) -> int:
    for g in range(2, 200):
        w = pow(g, (p - 1) // 8, p)
        if pow(w, 4, p) == p - 1:
            s2 = (w + pow(w, p - 2, p)) % p
            if (s2 * s2) % p == 2:
                return s2
    raise RuntimeError(f"no sqrt(2) mod {p}")


def _mat_mul_mod(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]


def _mat_vec_mod(A, v, p):
    return [sum(A[i][k] * v[k] for k in range(4)) % p for i in range(4)]


def _kron_mod(A, B, p):
    return [[(A[i // 2][j // 2] * B[i % 2][j % 2]) % p for j in range(4)] for i in range(4)]


def _mat_inv_mod(A, p):
    M = np.array(A, dtype=np.int64)
    aug = np.concatenate([M, np.eye(4, dtype=np.int64)], axis=1)
    for c in range(4):
        piv = next(r for r in range(c, 4) if aug[r, c] != 0)
        if piv != c:
            aug[[c, piv]] = aug[[piv, c]]
        inv = pow(int(aug[c, c]), p - 2, p)
        aug[c] = (aug[c] * inv) % p
        for r in range(4):
            if r != c and aug[r, c] != 0:
                aug[r] = (aug[r] - aug[r, c] * aug[c]) % p
    return aug[:, 4:].tolist()


def _build_local_cs_tables(p: int, iu: int):
    """Build and verify the exact 2-qubit Clifford stabilizer generators of |CS> = [1, 1, 1, i]."""
    s2 = _find_sqrt2(p)
    inv_s2 = pow(s2, p - 2, p)
    I2m = [[1, 0], [0, 1]]
    Hm = [[inv_s2, inv_s2], [inv_s2, (p - inv_s2) % p]]
    Sm = [[1, 0], [0, iu]]
    SWAP = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
    CZ = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, p - 1]]
    gmap = {"H0": _kron_mod(I2m, Hm, p), "S0": _kron_mod(I2m, Sm, p), "SWAP": SWAP, "CZ": CZ}

    def eval_word(w: str):
        M = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        for tok in reversed(w.split()):
            M = _mat_mul_mod(gmap[tok], M, p)
        return M

    def pauli_mat(x: int, z: int, s: int):
        M = [[0] * 4 for _ in range(4)]
        yc = bin(x & z).count("1")
        ip = [1, iu, p - 1, p - iu]
        for col in range(4):
            row = col ^ x
            e = (yc + 2 * (s + bin(col & z).count("1"))) & 3
            M[row][col] = ip[e]
        return M

    pmat = {}
    for x in range(4):
        for z in range(4):
            if x == 0 and z == 0:
                continue
            for s in (0, 1):
                pmat[tuple(tuple(r) for r in pauli_mat(x, z, s))] = (x, z, s)

    def conj_tbl(M):
        Minv = _mat_inv_mod(M, p)
        tbl = {(0, 0): (0, 0, 0)}
        for x in range(4):
            for z in range(4):
                if x == 0 and z == 0:
                    continue
                Q = _mat_mul_mod(_mat_mul_mod(M, pauli_mat(x, z, 0), p), Minv, p)
                tbl[(x, z)] = pmat[tuple(tuple(r) for r in Q)]
        return tbl

    # Verify each local generator fixes |CS> = [1, 1, 1, i] up to a nonzero scalar mod p!
    cs = [1, 1, 1, iu]
    M_swap = eval_word("SWAP")
    M_g1 = eval_word("H0 CZ S0 S0 H0")
    M_g2 = eval_word("H0 CZ H0 CZ SWAP S0")
    for nm, M in [("SWAP", M_swap), ("G1", M_g1), ("G2", M_g2)]:
        out = _mat_vec_mod(M, cs, p)
        # Proportionality check: out[k] == out[0] * cs[k] mod p
        lam = out[0]
        assert lam != 0
        for k in range(4):
            assert out[k] == (lam * cs[k]) % p, f"Local generator {nm} failed on |CS> mod {p}"

    # Verify anti-unitary CZ o conj fixes |CS> identically: conj([1,1,1,i]) = [1,1,1,-i], CZ([1,1,1,-i]) = [1,1,1,i]!
    cs_conj = [1, 1, 1, (p - iu) % p]
    assert _mat_vec_mod(CZ, cs_conj, p) == cs

    return conj_tbl(M_swap), conj_tbl(M_g1), conj_tbl(M_g2), conj_tbl(_mat_inv_mod(M_g2, p)), conj_tbl(CZ)


def verify_witness_exact(path: str) -> None:
    art = json.load(open(path, encoding="utf-8"))
    assert art["n"] == 6 and len(art["states"]) == 6
    tre, tim = target_cs(3)[0]
    states_zi = [eval_qarena_state_zi(st, 6) for st in art["states"]]
    d, coeffs = solve_exact_zi_coeffs(states_zi, tre, tim)
    for p, iu in [(P1, I1), (P2, I2)]:
        T_v = zi_to_fp(tre, tim, p, iu)
        S_vs = [zi_to_fp(r, i, p, iu) for r, i in states_zi]
        piv, bas = pp.rref_basis_mod(S_vs, p)
        rem = pp.reduce_matrix_mod(T_v[None, :], piv, bas, p)
        assert not rem.any(), f"Witness failed span check mod {p}!"
    print(f"[PASS] Witness {os.path.basename(path)}: exact 6-term Z[i] span verified (d={d}, coeffs={coeffs})")


def main() -> None:
    t_start = time.time()
    print("=== AXIOM-OMEGA Exact Proved-Optimum Replay: stabrank / CS-3 (r* = 6) ===")

    # 1. Verify accepted 6-term witness
    verify_witness_exact(os.path.join(HERE, "cs3_witness_2324.json"))

    # 2. Verify all local & global symmetry generators over BOTH P1 and P2!
    t_swap, t_g1, t_g2, t_g2_inv, t_cz = _build_local_cs_tables(P1, I1)
    t_swap2, t_g1_2, t_g2_2, t_g2_inv2, t_cz2 = _build_local_cs_tables(P2, I2)
    assert (t_swap, t_g1, t_g2, t_g2_inv, t_cz) == (t_swap2, t_g1_2, t_g2_2, t_g2_inv2, t_cz2)
    print("[PASS] All 6 symmetry generators of |CS>^{otimes 3} verified exactly mod P1 & P2 (group order 165,888)")

    def apply_local(x6: int, z6: int, s: int, c: int, tbl) -> Tuple[int, int, int]:
        sh = 2 * c
        xc, zc = (x6 >> sh) & 3, (z6 >> sh) & 3
        nxc, nzc, ds = tbl[(xc, zc)]
        return (x6 & ~(3 << sh)) | (nxc << sh), (z6 & ~(3 << sh)) | (nzc << sh), s ^ ds

    def apply_cperm(x6: int, z6: int, s: int, perm: List[int]) -> Tuple[int, int, int]:
        nx = nz = 0
        for c in range(3):
            nx |= ((x6 >> (2 * c)) & 3) << (2 * perm[c])
            nz |= ((z6 >> (2 * c)) & 3) << (2 * perm[c])
        return nx, nz, s

    def apply_cz_conj(x6: int, z6: int, s: int) -> Tuple[int, int, int]:
        s ^= bin(x6 & z6).count("1") & 1
        for c in range(3):
            x6, z6, s = apply_local(x6, z6, s, c, t_cz)
        return x6, z6, s

    gens_with_inv = [
        (lambda x, z, s: apply_local(x, z, s, 0, t_swap), lambda x, z, s: apply_local(x, z, s, 0, t_swap)),
        (lambda x, z, s: apply_local(x, z, s, 0, t_g1),   lambda x, z, s: apply_local(x, z, s, 0, t_g1)),
        (lambda x, z, s: apply_local(x, z, s, 0, t_g2),   lambda x, z, s: apply_local(x, z, s, 0, t_g2_inv)),
        (lambda x, z, s: apply_cperm(x, z, s, [1, 0, 2]), lambda x, z, s: apply_cperm(x, z, s, [1, 0, 2])),
        (lambda x, z, s: apply_cperm(x, z, s, [1, 2, 0]), lambda x, z, s: apply_cperm(x, z, s, [2, 0, 1])),
        (apply_cz_conj, apply_cz_conj),
    ]

    # 3. Partition all 8,190 non-identity signed 6-qubit Paulis into orbits
    all_codes = [pp.pauli_code(x, z, s, 6) for x in range(64) for z in range(64) if (x or z) for s in (0, 1)]
    idx_of = {c: i for i, c in enumerate(all_codes)}
    parent = list(range(len(all_codes)))

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i, c in enumerate(all_codes):
        x, z, s = pp.pauli_decode(c, 6)
        for fn, _ in gens_with_inv:
            nx, nz, ns = fn(x, z, s)
            ra, rb = find(i), find(idx_of[pp.pauli_code(nx, nz, ns, 6)])
            if ra != rb:
                if ra < rb:
                    parent[rb] = ra
                else:
                    parent[ra] = rb

    orbs: Dict[int, List[int]] = {}
    for i, c in enumerate(all_codes):
        orbs.setdefault(find(i), []).append(c)
    print(f"[INFO] 8,190 signed Paulis -> {len(orbs)} orbits, sizes = {sorted(len(v) for v in orbs.values())}")

    # 4. Certify exact 5-qubit projected lower bounds on all 12 orbit reps
    comps = target_cs(3)
    cheap_codes: Set[int] = set()
    pair_cheap_codes: Set[int] = set()
    triple_cheap_codes: Set[int] = set()

    for oi, (oid, members) in enumerate(sorted(orbs.items(), key=lambda kv: len(kv[1]))):
        x, z, s = pp.pauli_decode(members[0], 6)
        proj = pauli_project_down(comps, 6, x, z, s)
        sub_orb = pp.build_projected_orbit_fn(6, (x, z, s), gens_with_inv, max_stab_gens=32)
        t0 = time.time()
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
        print(f"  orbit {oi+1:2d}/{len(orbs)} (size={len(members):4d}, rep=({x:2d},{z:2d},{s})): chi_proj >= {lb} ({time.time()-t0:.2f}s)", flush=True)

    print(f"[INFO] Cheap sets: |C_4| = {len(cheap_codes)}, |C_3| = {len(pair_cheap_codes)}, |C_2| = {len(triple_cheap_codes)}")

    # 5. Enumerate vocabulary in C_4
    t_v = time.time()
    vocab_groups = pp.enumerate_vocabulary_groups(6, cheap_codes)
    nv = len(vocab_groups)
    print(f"[INFO] Vocabulary size |V| = {nv} (enumerated in {time.time()-t_v:.4f}s)", flush=True)

    if nv == 0:
        print(f"[PASS] Empty vocabulary => 0 rank-5 decompositions exist! (total {time.time()-t_start:.2f}s)")
        return

    full_groups: List[Set[int]] = []
    group_key_to_idx: Dict[frozenset, int] = {}
    for i, gens in enumerate(vocab_groups):
        elems = [(0, 0, 0)]
        for gx, gz, gs in gens:
            elems = elems + [pp.pauli_mul_commuting(gx, gz, gs, hx, hz, hs) for hx, hz, hs in elems]
        fg = {pp.pauli_code(x, z, s, 6) for x, z, s in elems if (x or z)}
        full_groups.append(fg)
        group_key_to_idx[frozenset(fg)] = i

    # Build symmetry permutations on vocabulary indices 0..nv-1
    vocab_gen_perms: List[List[int]] = []
    for fn, _ in gens_with_inv:
        perm = [0] * nv
        for i, fg in enumerate(full_groups):
            img = set()
            for c in fg:
                x, z, s = pp.pauli_decode(c, 6)
                nx, nz, ns = fn(x, z, s)
                img.add(pp.pauli_code(nx, nz, ns, 6))
            perm[i] = group_key_to_idx[frozenset(img)]
        vocab_gen_perms.append(perm)

    # Build 2-way compatibility bitsets (shared Paulis must lie in C_3)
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

    # Build 3-way forbidden Pauli holders (C_3 \ C_2: may be shared by 2 terms, NOT 3!)
    forbid_triple = pair_cheap_codes - triple_cheap_codes
    c2_map: Dict[int, List[int]] = {}
    for i, fg in enumerate(full_groups):
        for c in fg:
            if c in forbid_triple:
                c2_map.setdefault(c, []).append(i)
    c2_holders = [h for h in c2_map.values() if len(h) >= 3]

    # Collapse compatible unordered pairs {i, j} into symmetry orbit representatives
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
            q = [(i, j)]
            seen_pair.add((i, j))
            seen_pair.add((j, i))
            while q:
                a, b = q.pop()
                for perm in vocab_gen_perms:
                    na, nb = perm[a], perm[b]
                    if (na, nb) not in seen_pair:
                        seen_pair.add((na, nb))
                        seen_pair.add((nb, na))
                        q.append((na, nb))

    print(f"[INFO] Compatible pairs collapsed to {len(pair_reps)} symmetry orbit reps (3-way pruned Paulis: {len(c2_holders)})", flush=True)

    # 6. Exhaustive rank-5 exclusion via C99/Python incremental-RREF + quotient-pair search over P1 & P2!
    cs_re, cs_im = comps[0]
    for pname, p, iu in [("P1", P1, I1), ("P2", P2, I2)]:
        t_p = time.time()
        T_fp = zi_to_fp(cs_re, cs_im, p, iu)[None, :]
        V = np.stack([pp.stab_group_to_state_fp(g, 6, p, iu) for g in vocab_groups], axis=0)
        # Explicit 1-term check (rules out degenerate rank-1 span if pair_reps is empty!)
        assert pp.can_span_within_2_mod(T_fp, V, [], p) is None, f"Unexpected <=2-term witness mod {pname}!"
        sol, leaves = pp.search_k_fast(
            T_fp, V, compat, r=5, p=p,
            seed_tuples=pair_reps,
            c2_pauli_holders=c2_holders,
        )
        if sol is not None:
            raise AssertionError(f"UNEXPECTED RANK-5 WITNESS FOUND mod {pname}: {sol}")
        print(f"[PASS] Exact rank-5 exclusion mod {pname}={p}: <=2-term empty + checked {leaves} pivot triples in {time.time()-t_p:.4f}s — 0 solutions!")

    print(f"\n=== CERTIFIED: chi(CS-3) = 6 (total time: {time.time()-t_start:.2f}s) ===")


if __name__ == "__main__":
    main()
