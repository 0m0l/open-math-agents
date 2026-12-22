import Mathlib

/-!
# Sard's theorem for self-maps of Euclidean space

The question asks for the volume growth of tubular neighbourhoods of the set of critical values of a
smooth or algebraic map, starting from Sard's theorem: the set of critical values of a smooth map
has measure zero. Formalized here: Sard's theorem in the equidimensional case `ℝⁿ → ℝⁿ`: if `f` is
differentiable and `s` is a set of points where the derivative has determinant zero (the critical
points), then `f '' s` has Lebesgue measure zero.

Source: https://mathoverflow.net/questions/45005
-/

namespace OMA.S_mo_45005

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))), (∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) →
    (∀ x ∈ s, (f' x).det = 0) → MeasureTheory.volume (f '' s) = 0 := by
  sorry

end OMA.S_mo_45005
