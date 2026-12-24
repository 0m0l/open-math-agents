import OMAReductions.R_mse_3534503_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3534503_R2_H2_R1_H2
-- For P at most 10 every geometric sum has a prime factor above 10, so a constant rank works.
end OMA.P_mse_3534503_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1.H2 := by
  intro P hP
  refine ⟨fun _ => 0, ?_⟩
  intro p hp hp2 hpP r hr hr2 hrP
  have hp10 : p ≤ 10 := by omega
  have hr10 : r ≤ 9 := by omega
  interval_cases p <;> norm_num at hp <;> interval_cases r <;> norm_num at hr <;>
    first
    | (refine ⟨13, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨11, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨1093, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨31, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨71, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨19531, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨19, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨2801, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
    | (refine ⟨29, ?_, ?_, Or.inl ?_⟩ <;> [norm_num; norm_num [Finset.sum_range_succ]; omega] <;> done)
