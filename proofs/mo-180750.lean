import OMAStatements.S_mo_180750
import Mathlib.Analysis.InnerProductSpace.Dual

open OMA.S_mo_180750

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  letI := u.toBasis.finiteDimensional_of_finite
  letI := FiniteDimensional.complete ℂ V
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap φ
  let x := (InnerProductSpace.toDual ℂ V).symm L
  have h (b : OrthonormalBasis (Fin d) ℂ V) :
      ∑ i : Fin d, ‖φ (b i)‖ ^ 2 = ‖x‖ ^ 2 := by
    change ∑ i : Fin d, ‖L (b i)‖ ^ 2 = ‖x‖ ^ 2
    simpa only [x, InnerProductSpace.toDual_symm_apply] using b.sum_sq_norm_inner_left x
  exact (h u).trans (h w).symm
