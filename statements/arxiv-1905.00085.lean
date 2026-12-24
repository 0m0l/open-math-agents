import Mathlib

/-!
# The quartic curvature term vanishes in a principal frame

Tobias Holck Colding and William P. Minicozzi II,
*Regularity of elliptic and parabolic systems*, equation (2.5) in Lemma 2.4.
https://arxiv.org/abs/1905.00085

In a principal orthonormal frame for a hypersurface the entries of the
second fundamental form are given by the principal curvatures. The quartic
expression for P in this frame vanishes for every list of principal curvatures.
-/

namespace OMA.S_arxiv_1905_00085

open scoped BigOperators

theorem main : ∀ (n : ℕ) (κ : Fin n → ℝ),
    (∑ i, κ i ^ 2) ^ 2 - 2 * (∑ i, κ i ^ 4) + 2 * (∑ i, κ i ^ 4) -
      (∑ i, ∑ k, κ i ^ 2 * κ k ^ 2) = 0 := by
  sorry

end OMA.S_arxiv_1905_00085
