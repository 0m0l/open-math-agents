import OMAReductions.R_mo_344831_R1
open Real

open OMA.S_mo_344831
open MeasureTheory
theorem OMA.solution : OMA.R_mo_344831_R1.H2 := by
  intro L
  refine ⟨by unfold extremal; fun_prop, ?_, ?_⟩
  · have eq (x:ℝ) : deriv (extremal L) x = tanh (x-L/2)*extremal L x := by
      have h := (hasDerivAt_cosh (x-L/2)).comp x ((hasDerivAt_id x).sub_const (L/2))
      change deriv (fun z:ℝ => cosh (z-L/2)) x = _
      rw [show deriv (fun z:ℝ => cosh (z-L/2)) x = sinh (x-L/2) by simpa using h.deriv]
      simp [extremal,tanh_eq_sinh_div_cosh,(cosh_pos _).ne']
    simp [defect,eq]
  · unfold ends extremal
    have h := cosh_pos (0-L/2)
    positivity
