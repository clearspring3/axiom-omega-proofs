# Two exceptional outputs in the 2 by 3 hidden linear function

ClearSpring Research, 1 January 2027 UTC. Computational theorem. No publication priority claim.

For exact solutions of the QArena 2 by 3 HLF relation, impose algebraic degree at most four on four of the six output functions. Allow arbitrary Boolean functions on the two remaining vertices. The smallest possible maximum essential support size of these two functions is exactly seven, for every choice of the two vertices. At this minimum both functions require seven variables. The other four functions can use all thirteen variables. The result does not establish an unrestricted depth optimum.

## Lower bound and classification

Use row-major vertex numbers and the edge order of threshold.py. See SupportThreshold.md for the 14976 linear constraints and the quotient by all degree-at-most-four columns. Retain quotient columns for every vertex. For each seven-set, every higher monomial has degree 5, 6 or 7, hence there are 29 columns per vertex. A necessary condition for two candidate sets is that the target lies in the sum of the two column spaces. This relaxes the support constraint on the low terms. Horizontal and vertical reflections reduce the 15 unordered vertex pairs to (0,1), (0,2), (0,3), (0,4), (0,5), (1,4). For each representative we test all 1716 squared ordered choices, including equal supports.

A fixed 64-row binary linear map projects the quotient. If membership fails after projection it must fail before projection, irrespective of the map. The C++20 pass performs binary elimination on these projections. The Python pass applies a second 96-row linear projection, then rechecks every remaining survivor using the original 11097 coordinates. The six counts are 5, 1, 4, 5, 7, 2 respectively. Each of these 24 pairs has a full witness verified against every original equation. For no fixed support on one side are there seven surviving choices on the other. A function on six variables could extend its declared support in at least seven ways while keeping the other side fixed, so neither side can use fewer than seven. The same argument applies to the union of variables occurring in degree-five and higher monomials alone.

## Reproduction

Run the [replay script](verify.sh) as described in the [README](README.md). The pair manifest is certificates/exact7. Each pair_i_j_a_b.json contains six lists of monomial masks for vertices i and j with respective support masks a and b.

## Context

This is a restricted finite-grid refinement of the hidden linear function problem of Bravyi, Gosset and König (https://arxiv.org/abs/1704.00690) using the grid and order of https://qarena.ai/b/hlfdepth . The proof generates the right-hand sides directly from the integer quadratic form. It requires no incumbent circuit.
