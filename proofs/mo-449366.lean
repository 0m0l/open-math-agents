import OMAStatements.S_mo_449366
import Mathlib

/-!
This is Jensen's inequality ConvexOn.map_sum_le over Finset.univ; on ℝ the scalar action is
multiplication, so its conclusion is literally the statement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449366.main := by
  intro f n w x hf hw hsum
  exact hf.map_sum_le (t := Finset.univ) (fun i _ => hw i) hsum (fun i _ => Set.mem_univ (x i))
