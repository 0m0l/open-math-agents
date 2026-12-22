import OMAStatements.S_mo_106407
import Mathlib

open MeasureTheory Set

open OMA.S_mo_106407 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106407.main) := by
  intro h
  have hfin : volume disk < ⊤ := measure_ball_lt_top
  have hpos : 0 < volume disk := Metric.measure_ball_pos _ _ one_pos
  obtain ⟨u, g, -, hN⟩ := h (fun _ => 1) (integrableOn_const hfin.ne)
  have := hN (fun _ => 1) contDiff_const
  have hd : ∀ x, fderiv ℝ (fun _ : Plane => (1:ℝ)) x = 0 := fun x => fderiv_const_apply 1
  simp only [hd, Pi.zero_apply, ContinuousLinearMap.zero_apply, integral_zero,
    mul_one, setIntegral_const, smul_eq_mul] at this
  have h2 : 0 < volume.real disk := ENNReal.toReal_pos hpos.ne' hfin.ne
  linarith
