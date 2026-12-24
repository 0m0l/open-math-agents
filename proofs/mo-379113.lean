import OMAStatements.S_mo_379113
import Mathlib.Analysis.Normed.Group.Continuity

open OMA.S_mo_379113

theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  have hnorm (x : ℝ) : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]
    exact Complex.norm_exp_I_mul_ofReal (ξ * x)
  refine ⟨hnorm, ?_⟩
  intro h
  have hzero : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (Filter.cocompact ℝ) (nhds 0) := by
    simpa only [hnorm, norm_zero] using (Filter.Tendsto.norm h)
  have hone : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (Filter.cocompact ℝ) (nhds 1) :=
    tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hone hzero)
