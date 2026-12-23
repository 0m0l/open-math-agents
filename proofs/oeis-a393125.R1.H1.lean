import OMAReductions.R_oeis_a393125_R1
-- Step oeis-a393125.R1.H1: hypothesis H1 of reduction oeis-a393125.R1
-- Credit: @lennyRug
-- Finite orbit computation under the 5x+1 map f. Each equality f^[k] n = v is evaluated by
-- unfolding the iterate and reducing f step by step.

open OMA.S_oeis_a393125

theorem OMA.solution : OMA.R_oeis_a393125_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [f, Function.iterate_succ_apply', Function.iterate_zero_apply] <;> norm_num
