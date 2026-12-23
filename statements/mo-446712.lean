import Mathlib

namespace OMA.S_mo_446712

/-- If `V` is a semisimple submodule of an `R`-module `W` (e.g., a global theta lift inside
the space of automorphic forms) and `C` is a submodule of `W` (e.g., the space of cusp forms)
such that every irreducible (simple) submodule of `V` is contained in `C`, then `V ≤ C`. -/
theorem main :
    ∀ (R : Type) [Ring R] (W : Type) [AddCommGroup W] [Module R W]
      (V C : Submodule R W) [IsSemisimpleModule R V],
      (∀ S : Submodule R W, S ≤ V → IsSimpleModule R S → S ≤ C) →
      V ≤ C := by
  sorry

end OMA.S_mo_446712
