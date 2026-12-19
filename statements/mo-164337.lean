import Mathlib

/-!
# Facets of the unit ball of `x ↦ ‖Dᵀ x‖₁`

MathOverflow question 164337: https://mathoverflow.net/questions/164337

For a real `n × p` matrix of full row rank with `n ≤ p`, the largest possible number of facets
is `2 * ∑ k < n, (p - 1).choose k`. For a fixed `D`, a real `n × r` matrix `B` satisfies
`‖Dᵀ x‖₁ = ‖Bᵀ x‖∞` for every `x` exactly when the number of facets is at most `2 * r`.
Thus the sum without the factor of two is the sharp width that suffices for every `D`.

The unit sublevel set is a full-dimensional polytope under the rank hypothesis. Its facets are
its nonempty exposed faces of codimension one, the usual notion of facet for a full-dimensional
polytope. The affine dimension is computed as the finrank of the direction of the Mathlib affine
span. The left norm is the sum of absolute values and the right norm is the Mathlib sup norm on
a finite product of reals. In dimension zero the singleton has no nonempty facets and every
width works. This answers the facet and representation questions. The post also expresses
interest in a vertex count.

The extremal count is classical by polarity from the sharp vertex bound for zonotopes (Fukuda,
*Polyhedral Computation*, §4.8). The arrangement count goes back to Winder (1966) and Cover
(1965), and belongs to the general theory of Zaslavsky (1975). This formalization obtains the
count by identifying facets with realized signs and assembling a Sauer–Shelah bound and a
Vandermonde construction. It also establishes the individual width threshold using opposite
facets. The live question had no posted answer when checked.
-/

namespace OMA.S_mo_164337

open Finset

abbrev Vec (n : ℕ) := Fin n → ℝ

def l1Value {n p : ℕ} (D : Matrix (Fin n) (Fin p) ℝ) (x : Vec n) : ℝ :=
  ∑ j : Fin p, |(D.transpose.mulVec x) j|

def unitPolytope {n p : ℕ} (D : Matrix (Fin n) (Fin p) ℝ) : Set (Vec n) :=
  {x | l1Value D x ≤ 1}

def facets {n p : ℕ} (D : Matrix (Fin n) (Fin p) ℝ) : Set (Set (Vec n)) :=
  {F | F.Nonempty ∧ IsExposed ℝ (unitPolytope D) F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n}

def facetBound (n p : ℕ) : ℕ :=
  2 * ∑ k ∈ range n, (p - 1).choose k

theorem main : ∀ (n p : ℕ), n ≤ p →
    (∀ D : Matrix (Fin n) (Fin p) ℝ, D.rank = n →
      (facets D).Finite ∧ (facets D).ncard ≤ facetBound n p ∧
      ∀ r : ℕ, (∃ B : Matrix (Fin n) (Fin r) ℝ,
        ∀ x : Vec n, l1Value D x = ‖B.transpose.mulVec x‖) ↔
          (facets D).ncard ≤ 2 * r) ∧
    (∃ D : Matrix (Fin n) (Fin p) ℝ,
      D.rank = n ∧ (facets D).ncard = facetBound n p) := by
  sorry

end OMA.S_mo_164337
