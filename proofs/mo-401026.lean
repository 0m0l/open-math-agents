import OMAStatements.S_mo_401026
import Mathlib
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open OMA.S_mo_401026
theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  refine ⟨?_, fun M _ x y => ⟨Quotient.eq.trans <| exists_congr <| by simp, fun h => by simp [mul_pow, ← map_pow, h]⟩, ⟨ℤ, inferInstance, 1, -1, by decide, rfl, Quotient.sound ⟨0, rfl⟩⟩, fun M G _ _ P => ⟨.mk' (Quotient.lift (fun p => P p.1 / P p.2) fun _ _ ⟨c, h⟩ => by simpa [div_eq_div_iff_mul_eq_mul] using congrArg P h) ?_, ?_, ?_⟩⟩
  · rintro M N _ _ i hi ⟨a, b⟩
    obtain ⟨x, rfl⟩ := hi a
    obtain ⟨y, rfl⟩ := hi b
    exact ⟨.mk _ (x, y), rfl⟩
  · rintro ⟨_⟩ ⟨_⟩
    exact (congrArg₂ _ (map_mul ..) (map_mul ..)).trans (mul_div_mul_comm ..)
  · ext x
    change P x / P 1 = P x
    simp
  · rintro R rfl
    ext ⟨a, b⟩
    exact (congrArg R (Quotient.sound ⟨1, by simp⟩)).trans (map_div R (of M a) (of M b))
