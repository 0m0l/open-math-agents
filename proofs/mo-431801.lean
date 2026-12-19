import OMAStatements.S_mo_431801
import Mathlib.Tactic.Ring

open OMA.S_mo_431801

theorem OMA.solution : type_of% @OMA.S_mo_431801.main := by
  refine ⟨fun p q => ?_, fun v => ⟨rfl, ?_⟩, fun q hq => ?_, fun c u v => ⟨?_, ?_⟩, fun u v => ?_⟩
  · simp; ring
  · ext i; fin_cases i <;> rfl
  · ext <;> simp [imQuat, vecOfQuat, hq]
  · ext <;> simp <;> simp [imQuat]
  · ext <;> simp <;> simp [imQuat]
  · ext <;> simp [crossProduct] <;> simp [imQuat] <;> ring
