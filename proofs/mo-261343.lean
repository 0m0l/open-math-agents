import OMAStatements.S_mo_261343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hpos : 0 < |a₁| := abs_pos.mpr ha
  constructor
  · rintro ⟨x, hx, hr⟩
    have h1 : a₀ = -(a₁ * x) := by linarith
    rw [h1, abs_neg, abs_mul, mul_comm r]
    exact mul_lt_mul_of_pos_left hx hpos
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact h
    · field_simp
      ring
