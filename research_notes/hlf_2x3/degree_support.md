# Degree versus essential support on the 2 × 3 grid

ClearSpring Research, 1 January 2027

Fix five outputs of an exact hidden linear function solution to have algebraic degree at most four, allowing them all thirteen inputs. For the remaining output the following table is exact. Counts refer to one labelled vertex at the indicated position, with no quotient by its stabilizer.

| Vertex | Degree cap | Minimum essential inputs | Number of minimum supports at stated cap |
|---|---|---|---|
| Corner 0 | 5 | 10 | 1 |
| Corner 0 | 6 | 9 | 3 |
| Middle 1 | 5 | 10 | 6 |

Degree four throughout is impossible. The minima at degree six for the corner and degree five for the middle persist under all larger caps. Reflections give the other vertices.

Use the elimination in SupportThreshold.md. For each trial support S and degree d, add to the unrestricted low-degree column space exactly the distinguished output's monomials contained in S of degrees 5 through d. Equivalently test membership of the transformed target in the span of their quotient columns. This relaxation is necessary because low terms in the exceptional output are allowed to use variables outside S. Infeasibility is downward closed. All 715 nine-subsets fail at degree five for the corner, and even without a cap for the middle. All 1287 eight-subsets fail without a cap for the corner. At each tabulated minimum every surviving support has a matching full solution, checked without the relaxation. In the unique multilinear normal form an input is essential exactly when it occurs in some nonzero term.

The replay script runs verification/verify_frontier.py with assertions enabled. It recomputes the quotient and checks all ten witnesses against all 14976 equations each. Input bits are the six diagonal bits in row-major order followed by the seven edges in degree.E. Each file stores the support mask followed by six lists of monomial masks. Regenerate with sharp.py and frontier.py. This does not exclude two or more high-degree outputs and does not establish unrestricted depth four.
