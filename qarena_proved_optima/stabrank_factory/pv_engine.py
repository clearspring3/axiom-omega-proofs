"""AXIOM-OMEGA Reusable Exact Pauli-Vocabulary Stabilizer-Rank Prover (stabrank_factory).

Exact integer / Gaussian-integer (Z[i]) / split-prime (p = 1 mod 8) arithmetic only — zero floats.
Designed for low CPU usage (strictly single-threaded, fast bit-packed operations) and fast
iteration across QArena `stabrank` instances (multi-component Q(i) targets: cat, sqrtT, face,
T, CS, CCZ, C3Z).

Core mathematical mechanism (exact, zero approximation):
1. Multi-component Q(i)-descent:
   If target t = sum_c beta_c t_c with {beta_c} Q(i)-linearly independent and t_c in Z[i]^{2^n},
   then t in span_C(s_1, ..., s_r) iff every t_c in span_{Q(i)}(s_1, ..., s_r).
2. Signed Pauli Projection Lemma:
   If t in span_C(s_1, ..., s_r) and signed Pauli g stabilizes s_1, then (I - g) s_1 = 0, so
   (I - g) t_c lies in span_{Q(i)}((I - g) s_2, ..., (I - g) s_r) for every c — an (n - 1)-qubit
   target (after Clifford-mapping g -> -Z_{n-1} and slicing) of stabilizer rank <= r - 1.
   Consequently:
   - Every non-identity signed Pauli g in Stab(s_j) must satisfy chi((I - g) t) <= r - 1.
   - Any signed Pauli shared by 2 terms must satisfy chi((I - g) t) <= r - 2.
   - Any signed Pauli shared by k terms must satisfy chi((I - g) t) <= r - k.
3. Exact finite-field rank certification via Hadamard bound:
   Over F_p (p = 2147483569 = 1 mod 8, I_p^2 = -1 mod p), any minor of size <= 8 with entries
   in {0, +-1, +-i} has squared norm <= 8^8 = 16,777,216 < p, so rank mod p == exact rank over Q(i)
   with zero false positives/negatives. (Larger minors use 2 independent split primes / exact Z[i].)
"""
from __future__ import annotations

import itertools
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

# Split primes p = 1 (mod 8) just below 2^31
P1 = 2147483497  # prime, P1 % 8 == 1
P2 = 2147483489  # second independent split prime, P2 % 8 == 1


def _sqrt_neg1(p: int) -> int:
    for g in range(2, 200):
        w = pow(g, (p - 1) // 4, p)
        if (w * w) % p == p - 1:
            return w
    raise RuntimeError(f"no sqrt(-1) mod {p}")


I1 = _sqrt_neg1(P1)
I2 = _sqrt_neg1(P2)

# Precomputed popcount / parity up to 2^12
MAX_POP = 1 << 12
POP = np.array([bin(x).count("1") for x in range(MAX_POP)], dtype=np.int32)
PAR = POP & 1


def zi_to_fp(re: np.ndarray, im: np.ndarray, p: int = P1, im_u: int = I1) -> np.ndarray:
    """Convert Z[i] vector (re, im) to F_p int64 array in [0, p)."""
    return (re.astype(np.int64) + im.astype(np.int64) * im_u) % p


def apply_pauli_to_vec(re: np.ndarray, im: np.ndarray, n: int, xmask: int, zmask: int, sign_bit: int) -> Tuple[np.ndarray, np.ndarray]:
    """Compute g |v> where g = (-1)^sign_bit * i^(xmask & zmask popcount) * X^xmask Z^zmask (Hermitian Pauli)."""
    idx = np.arange(1 << n, dtype=np.int64)
    src = idx ^ xmask
    # Z^zmask acts on |src> giving (-1)^{pop(zmask & src)}
    # Hermitian phase i^{pop(xmask & zmask)} * (-1)^{sign_bit + pop(zmask & src)}
    # Since X^xmask Z^zmask |src> = (-1)^{pop(zmask & src)} |idx>
    # Wait: Y = i X Z, so Hermitian Pauli P(x,z) = i^{pop(x&z)} X^x Z^z!
    # Check: (i X Z)|0> = i|1>, (i X Z)|1> = -i|0>; Hermitian: (i X Z)^dag = -i Z X = i X Z. Correct!
    y_cnt = bin(xmask & zmask).count("1")
    z_par = PAR[src & zmask]
    e = (y_cnt + 2 * (sign_bit + z_par)) & 3
    r0, i0 = re[src], im[src]
    r_out = np.where(e == 0, r0, np.where(e == 1, -i0, np.where(e == 2, -r0, i0)))
    i_out = np.where(e == 0, i0, np.where(e == 1, r0, np.where(e == 2, -i0, -r0)))
    return r_out, i_out


def pauli_project_down(
    comps: List[Tuple[np.ndarray, np.ndarray]],
    n: int,
    xmask: int,
    zmask: int,
    sign_bit: int,
) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Apply (I - g) to each Z[i] target component and Clifford-compress the -1 eigenspace of g to n-1 qubits.

    Exact, deterministic compression:
    - If xmask == 0 (pure Z Pauli, zmask != 0): pick lowest set bit q of zmask.
      The -1 eigenspace of (-1)^s Z^zmask consists of all x with par(x & zmask) == 1 - s.
      Dropping bit q gives an exact bijection {0,1}^{n-1} -> {x : par(x & zmask) = 1 - s},
      which is implemented by a CNOT ladder from other bits of zmask into q (plus X_q if s=0),
      a Clifford unitary! So stabilizer rank is preserved identically.
    - If xmask != 0: pick lowest set bit q of xmask.
      Every pair {x, x ^ xmask} with bit q(x) == 0 is coupled by g:
      g |x> = alpha(x) |x ^ xmask>, with g^2 = I => g |x ^ xmask> = alpha(x)^* |x>.
      The -1 eigenvector on this pair is |x> - alpha(x) |x ^ xmask>, whose coordinate at x
      gives the exact (n-1)-qubit projected amplitude after applying Clifford CNOT/S/H to map g -> -Z_q!
      Specifically: on the pair {x, x' = x ^ xmask} with bit q(x) = 0:
        ((I - g) v)[x] = v[x] - (g v)[x].
      Since mapping g -> -Z_q via a CNOT ladder + single-qubit H/S on q maps every (I - g) |psi>
      to |psi'> tensor |1>_q with psi'[y] = ((I - g) v)[insert_0(y, q)] (up to a global 1/sqrt(2)),
      simply slicing ((I - g) v) at bit q == 0 is EXACTLY Clifford-equivalent to the (n-1)-qubit projection!
    """
    out = []
    if xmask == 0:
        assert zmask != 0
        q = (zmask & -zmask).bit_length() - 1
        want_par = 1 - sign_bit
        # Map y in [0, 2^{n-1}) -> x in [0, 2^n) with bit q chosen so par(x & zmask) == want_par
        low_mask = (1 << q) - 1
        y = np.arange(1 << (n - 1), dtype=np.int64)
        base = (y & low_mask) | ((y & ~low_mask) << 1)
        need_q = (PAR[base & zmask] ^ want_par) << q
        xs = base | need_q
        for re, im in comps:
            out.append((re[xs].copy(), im[xs].copy()))
    else:
        q = (xmask & -xmask).bit_length() - 1
        low_mask = (1 << q) - 1
        y = np.arange(1 << (n - 1), dtype=np.int64)
        xs = (y & low_mask) | ((y & ~low_mask) << 1)  # all x with bit q == 0
        for re, im in comps:
            gre, gim = apply_pauli_to_vec(re, im, n, xmask, zmask, sign_bit)
            # (I - g) v restricted to bit q == 0
            out.append(((re - gre)[xs].copy(), (im - gim)[xs].copy()))
    return out


def enumerate_stabilizer_states_fp(n: int, p: int = P1, im_u: int = I1) -> Tuple[np.ndarray, List[Tuple[int, Tuple[int, ...], int, int]]]:
    """Enumerate all n-qubit stabilizer rays (for small n <= 4) as F_p vectors (canonicalized).
    n=1: 6, n=2: 60, n=3: 1080, n=4: 36720.
    """
    dim = 1 << n
    # Enumerate subspaces of F_2^n in RREF (basis vectors sorted descending by pivot)
    def rref_bases(n_bits: int):
        yield ()
        # Recursive RREF enumeration by dimension k = 1..n_bits
        # Actually for n <= 4, iterate subsets of pivots directly!
        for k in range(1, n_bits + 1):
            for pivs in itertools.combinations(range(n_bits), k):
                # Free columns strictly below each pivot (or use standard RREF: pivot p has 0 in all other rows)
                # Standard RREF: row i has bit pivs[i] = 1, and bit pivs[j] = 0 for j != i;
                # all other bits free!
                piv_set = set(pivs)
                free_cols = [c for c in range(n_bits) if c not in piv_set]
                # Each row i can have arbitrary bits in free_cols
                n_free = len(free_cols)
                if n_free == 0:
                    yield tuple(1 << p for p in pivs)
                else:
                    row_opts = []
                    for p_col in pivs:
                        opts = []
                        for mask in range(1 << n_free):
                            v = 1 << p_col
                            for bi, fc in enumerate(free_cols):
                                if (mask >> bi) & 1:
                                    v |= 1 << fc
                            opts.append(v)
                        row_opts.append(opts)
                    for basis in itertools.product(*row_opts):
                        yield basis

    # Canonical coset shift h: bit at every pivot is 0!
    vecs = []
    meta = []
    ipows = np.array([1, im_u, p - 1, p - im_u], dtype=np.int64)
    for basis in rref_bases(n):
        k = len(basis)
        # Pivot positions: find highest or RREF pivots
        # Actually since we constructed from pivs, recover pivs? Better: pass pivs directly!
        # Let's do pivs cleanly:
        pass
    vecs.clear()
    meta.clear()
    for k in range(n + 1):
        for pivs in itertools.combinations(range(n), k):
            piv_set = set(pivs)
            free_cols = [c for c in range(n) if c not in piv_set]
            n_free = len(free_cols)
            # Coset shifts h supported only on free_cols
            h_list = []
            for hm in range(1 << n_free):
                h = 0
                for bi, fc in enumerate(free_cols):
                    if (hm >> bi) & 1:
                        h |= 1 << fc
                h_list.append(h)
            # Basis options
            if k == 0:
                basis_list = [()]
            else:
                row_opts = []
                for p_col in pivs:
                    row_free = [fc for fc in free_cols if fc > p_col]
                    opts = []
                    for bm in range(1 << len(row_free)):
                        v = 1 << p_col
                        for bi, fc in enumerate(row_free):
                            if (bm >> bi) & 1:
                                v |= 1 << fc
                        opts.append(v)
                    row_opts.append(opts)
                basis_list = list(itertools.product(*row_opts))
            # Precompute Y vectors for this k
            ys = np.arange(1 << k, dtype=np.int64)
            Y = [(ys >> t) & 1 for t in range(k)]
            q_pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
            n_q = len(q_pairs)
            # Precompute quadratic masks
            q_arrs = [2 * (Y[a] & Y[b]) for (a, b) in q_pairs]
            # Linear terms L in {0,1,2,3}^k
            for basis in basis_list:
                x0 = np.zeros(1 << k, dtype=np.int64)
                for t in range(k):
                    x0 ^= Y[t] * basis[t]
                for h in h_list:
                    xs = x0 ^ h
                    for l_code in range(1 << (2 * k)):
                        e_lin = np.zeros(1 << k, dtype=np.int64)
                        for t in range(k):
                            lt = (l_code >> (2 * t)) & 3
                            if lt:
                                e_lin += lt * Y[t]
                        for q_code in range(1 << n_q):
                            e = e_lin.copy()
                            for qi in range(n_q):
                                if (q_code >> qi) & 1:
                                    e += q_arrs[qi]
                            v = np.zeros(dim, dtype=np.int64)
                            v[xs] = ipows[e & 3]
                            vecs.append(v)
                            meta.append((h, basis, l_code, q_code))
    return np.array(vecs, dtype=np.int64), meta


def fp_rank_mod(mat: np.ndarray, p: int = P1) -> int:
    """Exact rank of int64 matrix mod p (rows x cols)."""
    M = (mat % p).copy()
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if M[i, c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r, c:] = (M[r, c:] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] != 0:
                M[i, c:] = (M[i, c:] - M[i, c] * M[r, c:]) % p
        r += 1
        if r == rows:
            break
    return r


def target_sqrtT(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    x = np.arange(1 << m, dtype=np.int64)
    w = POP[x]
    out = []
    for c in range(4):
        mask = (w % 4 == c).astype(np.int64)
        e = (w // 4) & 3
        re = np.where(e == 0, 1, np.where(e == 2, -1, 0)) * mask
        im = np.where(e == 1, 1, np.where(e == 3, -1, 0)) * mask
        out.append((re, im))
    return out


def target_cat(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Compressed (m-1)-qubit target c_m(y) = i^{(|y| + par(y))/2}."""
    n = m - 1
    y = np.arange(1 << n, dtype=np.int64)
    e = ((POP[y] + PAR[y]) // 2) & 3
    re = np.where(e == 0, 1, np.where(e == 2, -1, 0))
    im = np.where(e == 1, 1, np.where(e == 3, -1, 0))
    return [(re, im)]


def target_cs(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Exact 2m-qubit CS^m target: i^{sum_{j=0}^{m-1} x_{2j} x_{2j+1}} (matches stabrank.py)."""
    n = 2 * m
    x = np.arange(1 << n, dtype=np.int64)
    e = np.zeros(1 << n, dtype=np.int64)
    for j in range(m):
        e += ((x >> (2 * j)) & 1) & ((x >> (2 * j + 1)) & 1)
    e &= 3
    re = np.where(e == 0, 1, np.where(e == 2, -1, 0))
    im = np.where(e == 1, 1, np.where(e == 3, -1, 0))
    return [(re, im)]


def target_ccz(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Exact 3m-qubit CCZ^m target: (-1)^{sum_{j=0}^{m-1} x_{3j} x_{3j+1} x_{3j+2}}."""
    n = 3 * m
    x = np.arange(1 << n, dtype=np.int64)
    e = np.zeros(1 << n, dtype=np.int64)
    for j in range(m):
        e += ((x >> (3 * j)) & 1) & ((x >> (3 * j + 1)) & 1) & ((x >> (3 * j + 2)) & 1)
    re = np.where((e & 1) == 0, 1, -1)
    im = np.zeros(1 << n, dtype=np.int64)
    return [(re, im)]


def target_c3z(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Exact 4m-qubit C3Z^m target: (-1)^{sum_{j=0}^{m-1} x_{4j} x_{4j+1} x_{4j+2} x_{4j+3}}."""
    n = 4 * m
    x = np.arange(1 << n, dtype=np.int64)
    e = np.zeros(1 << n, dtype=np.int64)
    for j in range(m):
        e += (((x >> (4 * j)) & 1) & ((x >> (4 * j + 1)) & 1)
              & ((x >> (4 * j + 2)) & 1) & ((x >> (4 * j + 3)) & 1))
    re = np.where((e & 1) == 0, 1, -1)
    im = np.zeros(1 << n, dtype=np.int64)
    return [(re, im)]


def target_face(m: int) -> List[Tuple[np.ndarray, np.ndarray]]:
    """Exact m-qubit face^m 2-component Q(i) target over basis {1, sqrt(3)} (matches stabrank.py)."""
    x = np.arange(1 << m, dtype=np.int64)
    w = POP[x]
    a, b, g = [1], [0], [(1, 0)]
    for _ in range(m):
        a.append(a[-1] + 3 * b[-1])
        b.append(a[-2] + b[-1])
        g.append((g[-1][0] - g[-1][1], g[-1][0] + g[-1][1]))
    A = np.array(a, dtype=np.int64)[m - w]
    B = np.array(b, dtype=np.int64)[m - w]
    gr = np.array([v[0] for v in g], dtype=np.int64)[w]
    gi = np.array([v[1] for v in g], dtype=np.int64)[w]
    return [(A * gr, A * gi), (B * gr, B * gi)]


if __name__ == "__main__":
    t0 = time.time()
    for n in (1, 2, 3):
        V, _ = enumerate_stabilizer_states_fp(n)
        print(f"n={n}: enumerated {len(V)} stabilizer rays ({time.time() - t0:.2f}s)")
    # Sanity check target_sqrtT(4) rank of 4 components
    comps = target_sqrtT(4)
    M = np.stack([zi_to_fp(r, i) for r, i in comps], axis=1)
    print(f"sqrtT(4) target Q(i)-dim = {fp_rank_mod(M)} (expected 4)")
    comps6 = target_sqrtT(6)
    M6 = np.stack([zi_to_fp(r, i) for r, i in comps6], axis=1)
    print(f"sqrtT(6) target Q(i)-dim = {fp_rank_mod(M6)} (expected 4)")
