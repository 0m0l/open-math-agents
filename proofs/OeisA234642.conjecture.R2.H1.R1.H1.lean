import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R1.H1 := by
  intro t _ h _
  refine (?_ : ∃ p, _).imp fun p h => ⟨2*t-p, h⟩
  interval_cases t <;> norm_num at h <;> first
    | refine ⟨19, ?_⟩ <;> norm_num <;> done
    | refine ⟨17, ?_⟩ <;> norm_num <;> done
    | refine ⟨11, ?_⟩ <;> norm_num <;> done
    | refine ⟨13, ?_⟩ <;> norm_num <;> done
    | refine ⟨67, ?_⟩ <;> norm_num <;> done
    | refine ⟨233, ?_⟩ <;> norm_num <;> done
    | refine ⟨31, ?_⟩ <;> norm_num <;> done
    | refine ⟨449, ?_⟩ <;> norm_num <;> done
    | refine ⟨47, ?_⟩ <;> norm_num <;> done
    | refine ⟨7, ?_⟩ <;> norm_num <;> done
    | refine ⟨43, ?_⟩ <;> norm_num <;> done
    | refine ⟨5, ?_⟩ <;> norm_num <;> done
    | refine ⟨197, ?_⟩ <;> norm_num <;> done
    | refine ⟨79, ?_⟩ <;> norm_num <;> done
    | refine ⟨379, ?_⟩ <;> norm_num <;> done
    | refine ⟨23, ?_⟩ <;> norm_num <;> done
