import OMAStatements.S_mo_514701
import Mathlib

open MeasureTheory Filter OMA.S_mo_514701

theorem OMA.solution : type_of% @OMA.S_mo_514701.main := by
  rintro ⟨μ, _, h⟩
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (As := fun n => {x : UnitCube | 1/2 ≤ x.val n}) (A := ∅) atTop μ (fun n => measurableSet_le measurable_const ((measurable_pi_apply n).comp measurable_subtype_coe)) fun x => (x.2.1.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).mono fun n hn => by simp; nlinarith
  simp only [h, measure_empty] at this
  exact absurd (tendsto_nhds_unique tendsto_const_nhds this) (by norm_num)
