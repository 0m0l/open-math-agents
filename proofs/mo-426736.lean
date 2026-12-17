import OMAStatements.S_mo_426736
import Mathlib

namespace OMA.MO426736

open OMA.S_mo_426736

open OMA.S_mo_426736

theorem main' : 
    ∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] (f : ℝ → A),
      Continuous f → ∀ x y : ℝ, f x = f y
    := by
  intro A _ _ f hf x y
  exact ((IsLocallyConstant.iff_continuous f).mpr hf).apply_eq_of_preconnectedSpace x y

end OMA.MO426736

theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  exact OMA.MO426736.main'
