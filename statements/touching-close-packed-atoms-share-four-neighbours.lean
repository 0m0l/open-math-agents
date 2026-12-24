import Mathlib

/-!
# Do two touching atoms with twelve neighbours each always share at least four of them?

Source: L. C. Flatley and F. Theil, Face-centred cubic crystallization of atomistic configurations,
https://arxiv.org/abs/1407.0692 (2014)
Problem: https://lefttosolve.com/p/touching-close-packed-atoms-share-four-neighbours
Credit: @nlhoahiep

Question, as the source states it: "Let Z⊂ℝ³ be a set of points with |z−w|≥1 for all distinct
z,w∈Z. For z∈Z let N(z)={w∈Z:|w−z|=1} be its set of nearest neighbours; it never has more than 12
elements. Prove or disprove: if z,z'∈Z satisfy |z−z'|=1 and both N(z) and N(z') have exactly 12
elements, then N(z)∩N(z') has at least 4 elements."

Conventions:
* Points are `EuclideanSpace ℝ (Fin 3)` with the Euclidean distance `dist`; `Z` is any set of points
  (finite or not) with pairwise distances at least `1`.
* `nbrs Z z` is `N(z) = {w ∈ Z | dist w z = 1}`. Sizes are `Set.ncard`; a neighbour set has at most
  `12` elements (kissing number), so `ncard = 12` means exactly `12` elements.

`main` states the claim. A counterexample (a set `Z` and two touching points with `12` neighbours each
sharing at most `3`) proves its negation.
-/

namespace OMA.S_touching_close_packed_atoms_share_four_neighbours

/-- The nearest neighbours `N(z)` of `z` in `Z`: the points of `Z` at distance exactly `1`. -/
def nbrs (Z : Set (EuclideanSpace ℝ (Fin 3))) (z : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w ∈ Z ∧ dist w z = 1}

/-- Two touching points of a unit-separated set, each with `12` nearest neighbours, share at least
four of them. -/
theorem main :
    ∀ Z : Set (EuclideanSpace ℝ (Fin 3)), (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → 1 ≤ dist a b) →
      ∀ z ∈ Z, ∀ z' ∈ Z, dist z z' = 1 →
        (nbrs Z z).ncard = 12 → (nbrs Z z').ncard = 12 →
          4 ≤ (nbrs Z z ∩ nbrs Z z').ncard := by
  sorry

end OMA.S_touching_close_packed_atoms_share_four_neighbours
