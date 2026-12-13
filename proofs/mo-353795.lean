import OMAStatements.S_mo_353795

-- Weight z⁻¹ + 1 on the real axis and 0 elsewhere, so F vanishes off the axis: the differences are
-- identically zero (simp handles integrability and the integral) and both limits are eventually zero.
open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_353795.main := by
  refine ⟨fun z => ite (z.im = 0) (z⁻¹ + 1) 0, by simp, ?_⟩
  intro F
  have hd (x y : ℝ) : F (x + y * I) - F (x - y * I) = 0 := by
    by_cases y = 0 <;> simp [F, *]
  simp [hd]
  intro x
  constructor <;>
  exact tendsto_nhds_of_eventually_eq ((Filter.eventually_ne_atTop 0).mono fun y hy => by simp [F, hy])
