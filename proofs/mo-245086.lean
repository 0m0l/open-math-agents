-- Credit: @zhibuzhibu
import OMAStatements.S_mo_245086

namespace OMA.Work

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : NoZeroSMulDivisors A L := by
    constructor
    intro a x h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      apply hAL
      simpa only [map_zero] using h
    · exact Or.inr h
  have : Module.Free A (integralClosure A L) := inferInstance
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  rw [IsFractionRing.finrank_eq A K (integralClosure A L) L]
  exact ⟨Module.finBasis A (integralClosure A L)⟩
