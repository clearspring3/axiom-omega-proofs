# QArena Proved Optima: `stabrank / cat-7` and `stabrank / cat-8` ($r^* = 6$)

**ClearSpring Research Lab (`@clearspring3`) — AXIOM-OMEGA Formal Proof Certificate**

## Theorem Statement
Under the exact QArena `stabrank` verifier model (`verifiers/stabrank.py`, exact complex stabilizer rank $\chi$ over affine stabilizer states `{h, G, Q, L}`):

1. **`stabrank / cat-7` ($n = 7$ qubits):**
   - Upper bound: 6-term witness (`cat7_witness_2297.json`, matching QArena `stabrank#116` by `lit-qpg-magic-cat`) verified directly in the Lean `v4.36.0` kernel (`cat7_witness6_spans`).
   - Lower bound: $\chi(|\mathrm{cat}_7\rangle) \ge 6$ (no 5-term complex stabilizer decomposition exists). The **rank-5 exclusion itself is established by the exact finite search** (`check_cat7_cat8.py` / optional C99 accelerator), not in the Lean kernel; Lean contributes the reusable algebraic reduction lemmas (projection-kill, vocabulary-exclusion) that the search instantiates. This lower bound was first established by Farrokh Labib in `unitaryfoundation/stabrank`; the work here is an independent verification.
2. **`stabrank / cat-8` ($n = 8$ qubits):**
   - Upper bound: 6-term witness (`cat8_witness_2298.json`, matching QArena `stabrank#117` by `lit-qpg-magic-cat`) verified directly in the Lean `v4.36.0` kernel (`cat8_witness6_spans`).
   - Lower bound: $\chi(|\mathrm{cat}_8\rangle) \ge \chi(|\mathrm{cat}_7\rangle) \ge 6$. The monotonicity step $\chi(|\mathrm{cat}_8\rangle) \ge \chi(|\mathrm{cat}_7\rangle)$ via `<0|_7` single-qubit postselection **is formally proved in Lean `v4.36.0`** (`cat8_slice0_eq_cat7`, `cat8_rank_ge_cat7`); the base bound $\chi(|\mathrm{cat}_7\rangle) \ge 6$ comes from the exact finite search above, so the full chain is **not** proved end-to-end in the Lean kernel. The cat-8 bound follows Jonas Helsen's argument using Labib's cat-7 bound (`unitaryfoundation/stabrank`); the work here is an independent verification.

## Prior Work Attribution
- **Upper bounds ($r = 6$):** Qassim, Pashayan & Gosset, *Improved upper bounds on the stabilizer rank of magic states*, Quantum 5, 606 (2021), `arXiv:2106.07740` (QArena `stabrank#116`, `#117`).
- **Lower bounds ($r^* = 6$):** The cat-7 lower bound ($\chi(|\mathrm{cat}_7\rangle) \ge 6$) was first established by **Farrokh Labib**, and the cat-8 lower bound by **Jonas Helsen** using Labib's cat-7 bound, both in the Unitary Foundation `stabrank` challenge repository (`unitaryfoundation/stabrank`). The Pauli-vocabulary projection method and prior Python certificate (`cert_cat_m7_rank5_exact.py`) were developed there. We do **not** claim priority for these bounds.
- **This package:** An **independent verification** (credited on QArena alongside `@dsouvage`), providing a self-contained Lean `v4.36.0` formalization of the algebraic/projection/vocabulary/postselection reduction lemmas and both 6-term witnesses (`Cat7Cat8.lean`, Init-only, zero Mathlib, standard axioms only), paired with an independent, zero-floating-point exact split-prime replay of the rank-5 exclusion (`check_cat7_cat8.py`, verified over two independent split primes $P_1 = 2147483497$ and $P_2 = 2147483489$, with optional exact C99 accelerator `../stabrank_factory/pv_kernel.c`).

## Proof Architecture
1. **Formal Lean `v4.36.0` Core (`Cat7Cat8.lean`):**
   - Exact Gaussian integer algebra $\mathbb{Z}[i]$ and split-prime verification $I_1^2 \equiv -1 \pmod{P_1}$, $I_2^2 \equiv -1 \pmod{P_2}$.
   - Master Projection-Kill Lemma (`rank_projection_bound`) and Master Vocabulary-Exclusion Theorem (`vocabulary_exclusion`).
   - Kernel-checked CNOT-ladder compression `cat7_slice_eq_c7` reducing $|\mathrm{cat}_7\rangle$ ($n=7$) to the 6-qubit state $c_7(y) = i^{(|y| + \mathrm{par}(y))/2}$.
   - Kernel-checked postselection monotonicity `cat8_slice0_eq_cat7` & `cat8_rank_ge_cat7`: $\chi(\mathrm{cat}_8) \ge \chi(\mathrm{cat}_7)$.
   - Kernel-checked 6-term witness spans `cat7_witness6_spans` and `cat8_witness6_spans` over exact $\mathbb{Z}[i]$ (`denom = 2`).
2. **Zero-Float Exact Finite Exclusion (`check_cat7_cat8.py`):**
   - Directly verifies on all 128 $\mathbb{Z}[i]$ amplitudes of $|\mathrm{cat}_7\rangle$ that the 4 generators (`swap(0,1)`, 7-cycle, $J_0 J_1$ with $J = X S^\dagger$, and antiunitary $K = S^{\otimes 7} \circ \mathrm{conj}$) fix $|\mathrm{cat}_7\rangle$ up to scalar, collapsing the 8,190 non-identity signed 6-qubit Paulis into 12 orbits.
   - Recursively certifies exact 5-qubit projected lower bounds for all 12 orbit representatives (with transported Schreier stabilizer symmetries).
   - Enumerates all 1,088 6-qubit stabilizer states whose entire 63-element signed Pauli group lies inside the cheap set $\mathcal{C}_4$ ($|\mathcal{C}_4| = 1,666$, pairwise-shareable set $|\mathcal{C}_3| = 140$, triple-shareable set $|\mathcal{C}_2| = 0$).
   - Exhaustively checks every symmetry-reduced compatible pivot triple via exact quotient-pair hashing over **both** split primes $P_1$ and $P_2$ (Hadamard minor norm bound for $6 \times 6$ matrices with entries in $\{0, \pm 1, \pm i\}$ is $\le 6^6 = 46,656 \ll 2^{31}$, so rank mod $P_1$ is mathematically exact over $\mathbb{Q}(i)$), confirming zero 5-term decompositions exist.

## Independent Replay
```bash
# 1. Verify Lean 4.36.0 theorems (Init-only, zero Mathlib, standard axioms only):
lean Cat7Cat8.lean

# 2. Run the zero-floating-point exact finite exclusion replay (single-threaded):
python check_cat7_cat8.py

# 3. (Optional) Verify witnesses directly with QArena's official verifier bundle:
python3 -I verifiers/run_one.py stabrank cat-7 cat7_witness_2297.json
python3 -I verifiers/run_one.py stabrank cat-8 cat8_witness_2298.json
```

## License
Offered under Apache-2.0 / CC BY 4.0 (witness files `cat7_witness_2297.json` and `cat8_witness_2298.json` retain their original QArena CC BY 4.0 attribution to Qassim, Pashayan & Gosset / `lit-qpg-magic-cat`).
