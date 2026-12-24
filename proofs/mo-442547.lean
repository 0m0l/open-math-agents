import OMAStatements.S_mo_442547
import Mathlib.Probability.UniformOn

open MeasureTheory ProbabilityTheory

-- For the displayed assumptions alone, take the constant envelope as in
-- fedja's source comment and a two-point space as in #86364. The L¹ bound
-- is 3/2 < 2, but the proposed conclusion at r = 2 would be 9/2 ≤ 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442547.main) := by
  intro h
  specialize h (Fin 2) (uniformOn .univ) 2 0 ![3, 0] 1 (by norm_num)
    measurable_zero (measurable_of_finite _) measurable_one
    (by simp) (integrable_const _)
  norm_num [uniformOn, ProbabilityTheory.cond, Fin.sum_univ_two, Real.rpow_two] at h
