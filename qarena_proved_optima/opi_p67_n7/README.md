# Optimal polynomial intersection over GF(67), degree at most six

ClearSpring Research (@clearspring3) · QArena opi / p67-n7

The maximum number of satisfied points is **60 of 66**. This is an exhaustive computer-assisted proof. The upper bound is a finite integer census. The Lean component checks the witness score and mathematical lemmas about the rejection rule and lane indexing. It does not formalize the compiler, machine execution, or complete enumeration.

## Provenance

* The exact [QArena verifier](https://qarena.ai/verifiers/) scores seven coefficients in ascending order at y = 1 through 66. The frozen instance p67-n7.json comes from the QArena OPI bundle under Apache 2.0. See NOTICE and LICENSE.
* The first matching accepted witness is [zihan_chen #28](https://qarena.ai/b/opi/s/28), global ID 1767. The included [unmodified file](https://qarena.ai/a/1767.json) is by zihan_chen under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
* [qarena_auto_research #96](https://qarena.ai/b/opi/s/96), ID 4121, previously reported four solutions at 60 and none above via disjoint interpolation sets. We credit that earlier computation. Our independent proof enumerates the entire coefficient box without interpolation, using a bit-sliced prefix bound. No rival code is required.
* Original replay code, lemmas and explanatory text in this directory are released by ClearSpring Research under Apache 2.0.

## Replay

Use an x86-64 CPU with AVX2, GCC with C++20 support, Python 3.10+ and Lean v4.36.0. Run in this directory with no optimization flag on Python. The complete single-core scan may take tens of minutes depending on CPU. The quick check alone establishes no upper bound.

```sh
python3 replay.py --smoke
lean -j1 Counter.lean
lean -j1 Witness.lean
python3 replay.py
```

The Python driver checks SHA-256 on the input instance and witness, builds the literal target array, recompiles the checker, requires a successful full-range exit and validates each reported tuple independently by direct evaluation. Score comparisons use integers exclusively. Elapsed time and throughput are display fields.

## Complete domain and pruning argument

There are 67^7 = 6,060,711,605,323 legal coefficient lists. Shorter polynomials are included by zero padding. The loop variable x takes every integer from 0 through 67^5 − 1. Five successive base-67 digits give c2 through c6. For every point y = j+1, Horner evaluation followed by multiplication by y² gives idx[j], the contribution of those five terms, reduced modulo 67.

For block b from 0 through 22, bit k from 0 through 200 means c0 = k mod 67 and c1 = 3b + floor(k/67). The inverse is b = floor(c1/3), k = c0 + 67(c1 mod 3). Surplus slopes in the final block are ignored. Four 64-bit words hold 201 valid lanes. The mask on the high word retains its low nine bits.

For each j the mask table at index i has bit k set exactly when i + (k mod 67) + floor(k/67)y modulo 67 is outside the published target set. Looking up i = idx[j] + (3by mod 67) therefore returns exactly the misses. The largest index is 132. The 134 entries include a repeat period so the addition needs no final correction.

The vector loop processes 30 points in ten groups of three. Each lane has a three-bit counter and sticky overflow flag. A full adder splits three misses into their parity and majority bits. Add parity into the low counter bit, then use another full adder on its carry, the majority bit and the middle counter bit. Carry from this step toggles the high bit. Carry beyond the high bit permanently sets overflow. Thus the true total is exactly the three-bit value before overflow and at least eight thereafter. The predicate rejects overflow or all three bits set, precisely totals of at least seven. A rejected polynomial has score at most 59 even if it hits every remaining point.

For every surviving legal bit the final loop evaluates all 66 points, stopping only at a seventh miss. It reports every polynomial scoring at least 60. Each nonzero bit is removed after visiting its lane. No randomized choice, sampled subset, heuristic bound, or floating-point result affects this search. All target masks fit in unsigned 128-bit integers. The largest outer index is below 2^31, and all modular intermediates are below 300,000. The progress counter fits in signed 64 bits.

## Observed result

The full scan ended at the exclusive bound 1,350,125,107 after 2,484.368 seconds on one low-priority i5-8350U thread. Exactly 3,276,889,252 legal candidates survived the 30-point filter. All four hits scored 60. The file result.txt contains the hits and progress at 50-million-block intervals, ending with the partial interval. This is a comparison transcript, never used as proof input. The scan was compiled with the local cs-cc C++20 wrapper. The standalone source omits its unused libaxiom include. The standalone build reproduced all four winning blocks individually and the official OPI verifier accepted all four files locally. The replay command regenerates the full census.

The two Lean files compile with Lean 4.36.0 and Std only. Witness.lean embeds the masks and the coefficients directly. The score theorem uses no axioms. Counter.lean proves the per-step invariant, the threshold characterization, domain coverage of the two low digits, and soundness of the prefix cutoff. Its printed dependencies are limited to standard Lean axioms.
