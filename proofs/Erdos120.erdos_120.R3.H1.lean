import OMAReductions.R_Erdos120_erdos_120_R3
import Mathlib

namespace Erdos120R3H1

open MeasureTheory Set

private theorem solve_H1 : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hopen hsum
  have hmeasU : MeasurableSet (⋃ m, U m) :=
    MeasurableSet.iUnion (fun m => (hopen m).measurableSet)
  refine ⟨measurableSet_Icc.diff hmeasU, ?_⟩
  have hvolU : volume (⋃ m, U m) ≤ ∑' m, volume (U m) := measure_iUnion_le U
  have hvolU_lt : volume (⋃ m, U m) < 1 := lt_of_le_of_lt hvolU hsum
  have hvolI : volume (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hsub : Icc (0 : ℝ) 1 ⊆ (Icc (0 : ℝ) 1 \ ⋃ m, U m) ∪ ⋃ m, U m := by
    intro x hx
    by_cases hxU : x ∈ ⋃ m, U m
    · exact Or.inr hxU
    · exact Or.inl ⟨hx, hxU⟩
  have hle : volume (Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) + volume (⋃ m, U m) :=
    le_trans (measure_mono hsub) (measure_union_le _ _)
  rw [hvolI] at hle
  by_contra hnotpos
  have hzero : volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnotpos)
  rw [hzero, zero_add] at hle
  exact not_lt_of_ge hle hvolU_lt

end Erdos120R3H1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 :=
  Erdos120R3H1.solve_H1
