import OMAStatements.S_mo_107779
import Mathlib

namespace OMA.MO107779

open OMA.S_mo_107779

open OMA.S_mo_107779

theorem main' : 
    Function.Periodic (fun x : ℝ => Int.fract x - 1 / 2) 1 ∧
    ∀ x : ℝ, |Int.fract x - 1 / 2| ≤ 1 / 2
    := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · show Int.fract (x + 1) - 1 / 2 = Int.fract x - 1 / 2
    rw [Int.fract_add_one]
  · rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

end OMA.MO107779

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  exact OMA.MO107779.main'
