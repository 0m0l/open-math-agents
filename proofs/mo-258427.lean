import OMAStatements.S_mo_258427
import Mathlib
open Matrix OMA.S_mo_258427

theorem OMA.solution : type_of% @OMA.S_mo_258427.main := by
  refine ⟨fun R _ m n k => ?_, fun R _ m n A B => trace_mul_comm A B, ⟨!![2], fun n A B h => ?_, fun n A B h => ?_, fun ⟨U, h, _⟩ => by simpa [mul_apply] using congrArg (· 0 0) h⟩⟩
  · have e {I J K : Type} [Fintype J] (A : Matrix I J R) (B : Matrix J K R) : compose A B = A * B := rfl
    refine ⟨fun A B => ⟨fromRows A B, by simp [e, fromCols_mul_fromRows], fun C ⟨h, k⟩ => ?_⟩, fun A B => ⟨fromCols A B, by simp [e, fromCols_mul_fromRows], fun C ⟨h, k⟩ => ?_⟩⟩
    · rw [← h, ← k, e, e, ← fromRows_toRows C, fromCols_mul_fromRows, fromCols_mul_fromRows]
      simp
    · rw [← h, ← k, e, e, ← fromCols_toCols C, fromCols_mul_fromRows, fromCols_mul_fromRows]
      simp
  · ext i j
    simpa [mul_apply, Subsingleton.elim i 0] using congrArg (· i j) h
  · ext i j
    simpa [mul_apply, Subsingleton.elim j 0] using congrArg (· i j) h
