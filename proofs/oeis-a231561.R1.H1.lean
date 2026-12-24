import OMAReductions.R_oeis_a231561_R1
import Mathlib

-- Credit: @jeonbik

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a231561_R1.H1 := by
  refine ⟨fun n hn => Finset.card_pos.2 ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;>
    obtain ⟨_, _⟩ := Finset.mem_Icc.1 hn <;> interval_cases n <;>
    refine (?_ : ∃ x ∈ [1, 2, 3, 4, 5, 7, 9, 10], _).imp fun _ => And.right <;> norm_num
