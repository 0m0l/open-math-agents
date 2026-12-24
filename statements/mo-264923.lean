import Mathlib
/-
Source: https://mathoverflow.net/questions/264923
Credit: @Kay0k1
Numerical sufficient condition for degree e equations on every curve in a family: the space of forms has binomial dimension and the restriction target has dimension at most ed+1. Rank-nullity gives a uniform kernel bound; geometry and smoothness of hypersurfaces are not asserted.
-/

namespace OMA.S_mo_264923

theorem main :
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (d e r : ℕ) (f : V →ₗ[ℂ] W),
    Module.finrank ℂ V = Nat.choose (r+e) e → Module.finrank ℂ W ≤ e*d+1 →
    e*d+1 < Nat.choose (r+e) e →
    Nat.choose (r+e) e - (e*d+1) ≤ Module.finrank ℂ (LinearMap.ker f) ∧ LinearMap.ker f ≠ ⊥ := by
  sorry

end OMA.S_mo_264923
