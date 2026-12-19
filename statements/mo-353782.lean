import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Derivatives of a locally finite partition of unity

Source: https://mathoverflow.net/questions/353782

This answers the original partition-of-unity question, using derivatives
relative to the subset K of the real line. The sum of the derivatives
is zero everywhere on K. Each derivative has no larger relative support
than its function, so it remains subordinate to the same cover. These
facts hold for any such cover. The later density question is separate.
-/

namespace OMA.S_mo_353782

open Set Filter Topology

theorem main : ∀ {ι : Type} (K : Set ℝ) (φ ψ : ι → ℝ → ℝ) (V : ι → Set ℝ),
    (∀ x ∈ K, AccPt x (𝓟 K)) →
    (∀ x ∈ K, ∃ (s : Finset ι) (U : Set ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ i ∉ s, ∀ y ∈ U ∩ K, φ i y = 0) →
    (∀ x ∈ K, ∑' i, φ i x = 1) →
    (∀ i, ∀ x ∈ K, HasDerivWithinAt (φ i) (ψ i x) K x) →
    (∀ i, closure (K ∩ Function.support (φ i)) ∩ K ⊆ V i) →
    (∀ x ∈ K, ∑' i, ψ i x = 0) ∧
    (∀ i, closure (K ∩ Function.support (ψ i)) ∩ K ⊆ V i) := by
  sorry

end OMA.S_mo_353782
