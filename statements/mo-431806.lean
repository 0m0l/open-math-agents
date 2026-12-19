import Mathlib

/-!
# Transitivity under a commuting finite-order perturbation

Source: https://mathoverflow.net/questions/431806
Credit: @marcusbuffett
-/

namespace OMA.S_mo_431806

open scoped BigOperators

/-- A commuting perturbation of finite order preserves the existence of a
dense orbit if the corresponding power of the original homeomorphism has
a dense orbit. This applies in particular to boundary-fixing homeomorphisms
of a connected surface. Orbits here include forward and backward iterates. -/
theorem main : ∀ (S : Type*) [TopologicalSpace S]
    (f g : S ≃ₜ S) (m : ℕ),
    0 < m → (∃ x, DenseRange fun k : ℤ => (f ^ k) x) →
    Commute g f → g ^ m = 1 →
    (∃ x, DenseRange fun k : ℤ => ((f ^ m) ^ k) x) →
    ∃ x, DenseRange fun k : ℤ => ((g * f) ^ k) x := by
  sorry

end OMA.S_mo_431806
