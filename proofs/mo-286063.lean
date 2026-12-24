import OMAStatements.S_mo_286063
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_286063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]
    change (algebraMap ℝ ℂ).Finite
    rw [RingHom.finite_algebraMap]
    infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change (algebraMap ℝ ℂ).Etale
    rw [RingHom.etale_algebraMap]
    have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
    have : Algebra.FinitePresentation ℝ ℂ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact ⟨inferInstance, inferInstance⟩
  · infer_instance
  · refine ⟨fun f => ?_⟩
    let g : ℂ →+* ℝ := (Spec.preimage f).hom
    have h : g Complex.I * g Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (g Complex.I)]
