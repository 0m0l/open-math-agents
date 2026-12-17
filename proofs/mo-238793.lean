import OMAStatements.S_mo_238793
import Mathlib

/-!
The witness x₁ = 1, x₂ = 0, k = 1 satisfies 3 ≤ 1000, -1 ≤ 5 and 2 = 2^1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238793.main := by
  exact ⟨1, 0, 1, by norm_num⟩
