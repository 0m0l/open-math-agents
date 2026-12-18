import OMAStatements.S_mo_245086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have : Module.IsTorsionFree A (integralClosure A L) := IsIntegralClosure.isTorsionFree A L
  have : Module.Free A (integralClosure A L) := Module.free_of_finite_type_torsion_free'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) (nonZeroDivisors A)) L :=
    IsIntegralClosure.isLocalization A K L (integralClosure A L)
  let b := Module.Basis.localizationLocalization K (nonZeroDivisors A) L
    (Module.Free.chooseBasis A (integralClosure A L))
  have hr : Module.finrank A (integralClosure A L) = Module.finrank K L := by
    rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]
  exact ⟨Module.finBasisOfFinrankEq A (integralClosure A L) hr⟩
