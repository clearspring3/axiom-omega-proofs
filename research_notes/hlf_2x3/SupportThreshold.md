# A sharp support threshold for the 2 × 3 hidden linear function

ClearSpring Research, 1 January 2027. Independent computational result for the QArena grid specification. This is a restricted theorem, with no claim to have settled the unrestricted benchmark or established publication priority.

## Theorem

Suppose five of the six outputs of an exact solution are Boolean functions of algebraic degree at most four over GF(2). The sixth output must depend on at least nine inputs if it is a corner and at least ten if it is a middle vertex. Both bounds are sharp. Thus in a circuit of depth at most three with fan-in two, at least two distinct outputs must have degree at least five. Depth alone bounds each output's light cone by eight input bits, regardless of fan-out.

## Verification

For the two uncapped examples, run from the note directory with Python 3.11 or later and assertions enabled.

    cd certificates
    python3 ../solvers/support_proof.py
    python3 ../solvers/threshold.py

The first command checks both lower bounds and both matching witnesses. The second regenerates the witnesses. Neither uses a downloaded solver, incumbent circuit, or external mathematical package.

Number vertices in row-major order starting at zero. Let the low six input bits be the diagonal entries of A. The next seven set the symmetric edges 01, 03, 12, 14, 25, 34 and 45. For each of 8192 inputs r and each nonzero six-bit vector m satisfying Am = 0 modulo two, the output z must satisfy

    m · z(r) = (mᵀAm / 2) mod 2.

The numerator uses the integer matrix with entries in {0,1}. The system has 14976 equations. A monomial with support u contributes to output j's column in equation (r,m) precisely when m contains j and r contains u. The zeta transform constructs these entries by XOR over subsets.

First allow every output, including the distinguished one, every monomial of degree at most four. This is a relaxation even when lower-degree terms use inputs outside the proposed support. The degree-four column matrix has rank 3879. Eliminate its rows while carrying a bitset of original equations. Each dependency supplies a check annihilating all these columns. The 11097 checks are independent because each uses a fresh last equation. Their right-hand sides are not all zero.

For the distinguished output j only, adjoin every higher-degree monomial supported in S. Its image under the checks is the XOR of the check columns for rows with j in m and r containing the monomial. Complementing the input mask turns this superset sum into another subset zeta transform. If the projected right-hand side does not belong to the span of these images, the solution is impossible. This holds for all 1287 eight-input sets at vertex 0 and all 715 nine-input sets at vertex 1. Smaller supports are covered by inclusion. Horizontal and vertical grid reflections transport the corner and middle cases to all other vertices.

For sharpness, threshold0.json and threshold1.json list six polynomials each as sets of integer monomial masks including mask zero for a constant. Direct evaluation checks every kernel constraint. The distinguished supports are {0,1,3,4,5,6,7,8,10} and {0,1,2,3,4,5,6,7,8,9}. Their degree vectors are (9,0,4,4,4,4) and (0,10,4,4,4,4), counting the zero polynomial as degree zero for reporting. These witnesses satisfy the original support constraint without the relaxation.
