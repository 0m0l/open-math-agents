import Mathlib

/-!
# OEIS A386251: shortest closed walks of noncongruent full diagonals in the cubic lattice

Source: https://oeis.org/A386251
Credit: Sudharsan Rajendiran

Consider the graph on the points of `ℤ^n` in which two points are joined when the segment between them
is a diagonal of integer length that traverses all `n` dimensions (every coordinate of the difference
is nonzero) and meets no intermediate lattice point (the difference vector is primitive). A386251(n),
for `n ≥ 2`, is the total length of the shortest closed walk in this graph whose segments are pairwise
noncongruent. The entry conjectures that for all `n ≥ 6` the minimum is attained by a 3-segment walk.

Conventions: a closed walk from the origin is a nonempty list of segment vectors `v : Fin n → ℤ`
with sum zero. Two segments are congruent when one is carried to the other by a symmetry of the
lattice (a permutation of coordinates together with sign changes), i.e. their multisets of absolute
coordinates agree; this is the reading confirmed by the entry's example for `n = 3`
(two noncongruent segments of length 9), and with it a brute-force search reproduces
a(3) = 28 and a(4) = 20. The conjecture is stated as: for every `n ≥ 6` some 3-segment closed walk
has total length at most that of every closed walk.
-/

namespace OMA.S_oeis_a386251

/-- `v` is an allowed segment: all coordinates nonzero, integer Euclidean length, primitive. -/
def IsDiag {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ (∃ L : ℕ, ∑ i, v i ^ 2 = (L : ℤ) ^ 2) ∧ Finset.univ.gcd v = 1

/-- The Euclidean length of an allowed segment (an integer for allowed segments). -/
def segLen {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  Nat.sqrt (∑ i, (v i).natAbs ^ 2)

/-- Two segments are congruent under the lattice symmetries (coordinate permutations and sign
changes). -/
def SegCongr {n : ℕ} (v w : Fin n → ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, |w i| = |v (σ i)|

/-- A closed walk with pairwise noncongruent allowed segments, given by its list of segment vectors. -/
def IsClosedWalk (n : ℕ) (w : List (Fin n → ℤ)) : Prop :=
  w ≠ [] ∧ (∀ v ∈ w, IsDiag v) ∧ w.Pairwise (fun u v => ¬ SegCongr u v) ∧ w.sum = 0

/-- The total length of a walk. -/
def totalLen {n : ℕ} (w : List (Fin n → ℤ)) : ℕ :=
  (w.map segLen).sum

theorem main : ∀ n : ℕ, 6 ≤ n →
    ∃ w : List (Fin n → ℤ), IsClosedWalk n w ∧ w.length = 3 ∧
      ∀ w' : List (Fin n → ℤ), IsClosedWalk n w' → totalLen w ≤ totalLen w' := by
  sorry

end OMA.S_oeis_a386251
