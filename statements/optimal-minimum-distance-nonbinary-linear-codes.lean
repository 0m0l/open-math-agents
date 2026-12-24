import Mathlib

/-!
# Optimal minimum distance of a ternary [23, 8] linear code

Source: https://www.codetables.de/ (the open entry q = 3, n = 23, k = 8,
https://www.codetables.de/BKLC/BKLC.php?q=3&n=23&k=8; problem text of the Left to Solve
community proposal https://lefttosolve.com/p/optimal-minimum-distance-nonbinary-linear-codes)

For a prime power q and integers 1 ≤ k ≤ n, let d_q(n, k) denote the largest integer d for
which there exists a k-dimensional linear subspace C ⊆ F_q^n whose nonzero codewords all have
Hamming weight at least d (an [n, k, d]_q linear code).

Determine d_3(23, 8). It is known that 10 ≤ d_3(23, 8) ≤ 11, so the question is whether a
[23, 8, 11]_3 linear code exists.

(CodeTables lists lower bound 10, from a [23, 8, 10] code obtained by shortening a stored
[25, 10, 10] code of Bierbrauer and Edel, and upper bound 11, from a one-step Griesmer bound.)

Conventions:
- Yes/no form: the source reduces determining d_3(23, 8) to whether a [23, 8, 11]_3 linear
  code exists, and main states that proposition positively; the source conjectures neither
  answer. With the known bounds, a proof of main gives d_3(23, 8) = 11 and a disproof gives
  d_3(23, 8) = 10.
- F_3 is ZMod 3, a field since 3 is prime (every field with 3 elements is isomorphic to it).
  F_3^23 is the function space Fin 23 → ZMod 3 with its coordinatewise module structure;
  coordinates are indexed by Fin 23 = {0, ..., 22}.
- A linear subspace C ⊆ F_3^23 is a Submodule (ZMod 3) (Fin 23 → ZMod 3), and k-dimensional
  with k = 8 means Module.finrank (ZMod 3) C = 8.
- The Hamming weight of a vector is Mathlib's hammingNorm, the number of nonzero coordinates.
- Weight at least d is the non-strict bound 11 ≤ hammingNorm x for every x ∈ C with x ≠ 0,
  as in the source's definition of an [n, k, d]_q code (minimum weight at least d, not exactly
  d; by the known upper bound such a code has minimum weight exactly 11).

Not stated here: the function d_q(n, k) for other parameters, and the known bounds
10 ≤ d_3(23, 8) ≤ 11, which the source cites as background rather than asks.

Credit: @cenyejinxi
-/

namespace OMA.S_optimal_minimum_distance_nonbinary_linear_codes

/-- A [23, 8, 11]_3 linear code exists: some 8-dimensional subspace of F_3^23 has every
nonzero codeword of Hamming weight at least 11. Given the known bounds this says
d_3(23, 8) = 11; its negation says d_3(23, 8) = 10. -/
theorem main :
    ∃ C : Submodule (ZMod 3) (Fin 23 → ZMod 3),
      Module.finrank (ZMod 3) C = 8 ∧ ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x := by
  sorry

end OMA.S_optimal_minimum_distance_nonbinary_linear_codes
