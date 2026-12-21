import OMAStatements.S_mo_416771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416771.main := by
  intro α _ _ a b ha hab
  refine ⟨fun x => x ⊔ a, ?_, fun x => rfl, ?_, ?_, ⟨⊥, b, ?_⟩, ⟨⊥, ?_⟩⟩
  · exact ((ScottContinuous.id (α := α)).prodMk (ScottContinuous.const (α := α) a)).comp ScottContinuous.sup₂
  · simpa using ha.ne'
  · simpa using hab.le
  · simp only [bot_sup_eq, sup_of_le_left hab.le]; exact hab.ne
  · simpa using ha.ne'
