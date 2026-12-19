import OMAStatements.S_mo_272730
import Mathlib
open OMA.S_mo_272730
theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hcomp : ∀ i, (fun x : Fin 4 → ℝ => cusp x i) = if i = 0 then (fun x => |x 0|) else (fun _ => 0) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · refine continuous_pi fun i => ?_
    rw [hcomp i]; split_ifs <;> fun_prop
  · intro h
    have h0 := differentiableAt_pi.1 h 0
    have hl : DifferentiableAt ℝ (fun t : ℝ => (fun _ : Fin 4 => t)) 0 := differentiableAt_pi.2 fun _ => differentiableAt_id
    have := h0.comp (0:ℝ) hl
    exact not_differentiableAt_abs_zero (by simpa [cusp, Function.comp_def] using this)
  · have hd : DifferentiableAt ℝ cusp x := by
      refine differentiableAt_pi.2 fun i => ?_
      rw [hcomp i]; split_ifs
      · exact (differentiableAt_apply 0 x).abs hx
      · exact differentiableAt_const _
    refine ⟨hd, ?_⟩
    refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j => ?_
    have hc := fderiv_comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt hd
    rw [ContinuousLinearMap.fderiv] at hc
    have hz : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) ∘ cusp = fun _ => 0 := by
      funext y; rfl
    rw [hz, fderiv_const_apply] at hc
    have := congrArg (fun L => L (Pi.single j 1)) hc
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    simpa using this.symm
