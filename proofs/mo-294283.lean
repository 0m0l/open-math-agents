import OMAStatements.S_mo_294283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294283.main := by
  intro G _ n q
  refine ⟨fun t => ⟨fun o => o.elim 1 t, funext fun i => by simp [q]⟩, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨y none * (x none)⁻¹, fun o => ?_⟩
    cases o with
    | none => simp
    | some i =>
      have := congrFun h i
      simp only [q] at this
      rw [mul_assoc, this, mul_inv_cancel_left]
  · rintro ⟨g, hg⟩
    funext i
    simp [q, hg, mul_assoc]
