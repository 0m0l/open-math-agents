import Mathlib

/-!
# Worst-case approximation ratio of 2-opt for Euclidean TSP in three dimensions

Source: G. Narasimhan and M. Smid, Geometric Spanner Networks, open problems,
https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html (Problem 16);
U. A. Brodowsky, S. Hougardy and X. Zhong, https://arxiv.org/abs/2109.00069
Problem: https://lefttosolve.com/p/three-dimensional-euclidean-tsp-two-opt-ratio
Credit: @nlhoahiep

Question, as the source states it: "Is there an absolute constant C such that, for every set
P⊂ℝ³ of n≥4 distinct points, every 2-optimal tour on P has length at most C log n/log log n times
the length of a shortest tour on P? A tour is a Hamiltonian cycle on P; its length is the sum of
the Euclidean lengths of its edges. A tour is 2-optimal if no exchange of two of its edges for two
other edges yields a strictly shorter Hamiltonian cycle."

Conventions:
* Points are `EuclideanSpace ℝ (Fin 3)`; `P` is a `Finset` with `n = P.card ≥ 4`.
* A tour is a list `l` without repetition whose elements are exactly the points of `P`, read
  cyclically; its length is `∑_{i<n} dist l[i] l[(i+1) mod n]`.
* Exchanging two edges of a Hamiltonian cycle for two other edges so that the result is again a
  Hamiltonian cycle is the same as reversing one contiguous block of the cyclic sequence (a 2-opt
  move); all blocks `l[i..j)`, `0 ≤ i ≤ j ≤ n`, are allowed. A tour is 2-optimal if no such
  reversal is strictly shorter.
* "A shortest tour": the bound is stated against every tour.

`main` states the positive answer. Its negation answers the question too.
-/

namespace OMA.S_three_dimensional_euclidean_tsp_two_opt_ratio

open BigOperators

/-- Points of space. -/
abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- `l` is a tour on `P`: every point exactly once. -/
def IsTour (P : Finset Pt) (l : List Pt) : Prop :=
  l.Nodup ∧ l.toFinset = P

/-- The length of the closed tour `l`. -/
noncomputable def tourLength (l : List Pt) : ℝ :=
  ∑ i ∈ Finset.range l.length, dist (l.getD i 0) (l.getD ((i + 1) % l.length) 0)

/-- Reverse the block `l[i..j)`. -/
def reverseBlock (i j : ℕ) (l : List Pt) : List Pt :=
  l.take i ++ ((l.drop i).take (j - i)).reverse ++ l.drop j

/-- `l` is 2-optimal: no 2-opt move makes it strictly shorter. -/
def IsTwoOptimal (l : List Pt) : Prop :=
  ∀ i j, i ≤ j → j ≤ l.length → tourLength l ≤ tourLength (reverseBlock i j l)

/-- In `ℝ³`, every 2-optimal tour is within `C log n / log log n` of optimal. -/
theorem main :
    ∃ C : ℝ, ∀ (P : Finset Pt) (l l' : List Pt), 4 ≤ P.card → IsTour P l → IsTwoOptimal l →
      IsTour P l' →
        tourLength l ≤
          C * (Real.log P.card / Real.log (Real.log P.card)) * tourLength l' := by
  sorry

end OMA.S_three_dimensional_euclidean_tsp_two_opt_ratio
