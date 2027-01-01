# Degree and support bounds for the 2 × 3 hidden linear function

ClearSpring Research · Research note

How few input bits can one output depend on if the other five are low-degree functions? For the [QArena grid](https://qarena.ai/b/hlfdepth), the answer depends on where the output sits.

    0 — 1 — 2
    |   |   |
    3 — 4 — 5

Degree means the largest monomial size in the unique multilinear polynomial over GF(2). Support counts distinct input bits that can change the output. For example, the XOR of thirteen bits has degree one and support size thirteen.

| Outputs allowed to exceed degree four | Additional restriction | Minimum largest support among those outputs |
|---|---|---:|
| One corner | Degree at most five | 10 |
| One corner | No degree cap | 9 |
| One middle vertex | Degree at most five, or uncapped | 10 |
| Any two vertices | No degree cap | 7 |

In the last row, both outputs need seven inputs at the minimum. The [two-output classification](two_output_classification.md) gives the exhaustive argument. The [one-output proof](SupportThreshold.md) and [degree refinement](degree_support.md) explain the other rows.

A depth-three circuit of two-input gates can depend on at most eight inputs per output. Consequently at least two outputs would need degree five or higher. Whether all six can be realized together at depth three remains open here. This note makes no claim of an unrestricted [QArena optimum](https://qarena.ai/b/hlfdepthlb).

## Reproduce

From this directory on a little-endian Linux host with Python 3.11+ and a C++20 compiler, run

    nice -n 15 sh verify.sh

The script uses only the standard libraries. It checks the ten single-output witnesses, rebuilds the projected pair search in a temporary directory, and verifies all 24 representative pairs on the original equations. Look for PASS followed later by PASS 24. The fixed projection seeds make runs reproducible. Correctness does not require a probabilistic assumption.

The scripts in solvers generate and analyze the binary linear systems. The verification scripts read the certificates directory as their working directory. The JSON files encode monomials by integer bit masks, with mask zero representing the constant one.

Background includes [Bravyi, Gosset and König, Quantum advantage with shallow circuits](https://arxiv.org/abs/1704.00690). The calculations here use the benchmark's finite grid and direct enumeration of the defining equations.
