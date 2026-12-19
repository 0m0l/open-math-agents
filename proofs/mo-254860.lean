import OMAStatements.S_mo_254860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K _ _ A χ hχ b hb hact
  refine ⟨LinearMap.mulLeft K b, ⟨fun x y h => ?_, fun y => ⟨b⁻¹ * y, ?_⟩⟩, fun g x => ?_⟩
  · simpa [hb] using h
  · simp [hb]
  · simp only [LinearMap.mulLeft_apply]
    rw [A.act_mulK, hact]; ring
