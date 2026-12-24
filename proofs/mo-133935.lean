import OMAStatements.S_mo_133935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133935.main := by
  intro K _ a b
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨1, one_ne_zero, Or.inl (by simp [ha, hb])⟩
      · exact ⟨b, hb, Or.inr (Or.inr (by simp [ha, hb]))⟩
    · have hb : b = 0 := (mul_eq_zero.mp h).resolve_left ha
      exact ⟨a⁻¹, inv_ne_zero ha, Or.inr (Or.inl (by simp [ha, hb]))⟩
  · rintro ⟨u, hu, h⟩
    have e : a * b = (u * a) * (b / u) := by field_simp
    rw [e]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
