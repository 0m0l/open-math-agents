import Mathlib

/-!
Source: https://mathoverflow.net/questions/47416
Credit: @Kay0k1

Discrete coarse sheaf moduli, for example isolated reduced points. Every based path loop equals the constant path already before taking homotopy classes. No stack automorphisms or positive dimensional moduli.
-/

namespace OMA.S_mo_47416

theorem main :
  ∀ (M : Type) [TopologicalSpace M] [DiscreteTopology M] (x : M)
    (p : Path x x), p = Path.refl x := by
  sorry

end OMA.S_mo_47416
