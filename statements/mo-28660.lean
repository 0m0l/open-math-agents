import Mathlib

/-!
Source: https://mathoverflow.net/questions/28660
Credit: @Kay0k1

For the monodromy operator restricted to inertia invariants, the Deligne conductor correction equals its rank. Assumes the conductor formula, not local Langlands compatibility.
-/

namespace OMA.S_mo_28660

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : V →ₗ[ℂ] V) (a : ℕ),
    a + (Module.finrank ℂ V - Module.finrank ℂ (LinearMap.ker N)) =
    a + Module.finrank ℂ (LinearMap.range N) := by
  sorry

end OMA.S_mo_28660
