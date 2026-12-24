import OMAStatements.S_mo_248065
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_248065.main := by
  intro K _ x z w y
  unfold OMA.S_mo_248065.Inc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨by linear_combination -h1, by linear_combination -h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl one_ne_zero, by linear_combination -h1, by linear_combination -h2⟩
  · intro t
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr one_ne_zero, by linear_combination h1, by linear_combination h2⟩
  · intro u v
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by ring, by ring⟩
  · constructor
    · intro h
      by_cases h1 : x ≠ 0 ∨ z ≠ 0
      · exact ⟨x, z, h1, by ring, by linear_combination -h⟩
      · by_cases h2 : w ≠ 0 ∨ y ≠ 0
        · exact ⟨w, y, h2, by linear_combination h, by ring⟩
        · push_neg at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨1, 0, Or.inl one_ne_zero, by ring, by ring⟩
    · rintro ⟨u, v, h | h, h1, h2⟩
      · apply mul_right_cancel₀ h
        linear_combination -x * h2 + w * h1
      · apply mul_right_cancel₀ h
        linear_combination y * h1 - z * h2
  · rintro h u v r s ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    rcases h with h | h | h | h
    · apply mul_left_cancel₀ h
      linear_combination u * h3 - r * h1
    · apply mul_left_cancel₀ h
      linear_combination v * h3 - s * h1
    · apply mul_left_cancel₀ h
      linear_combination u * h4 - r * h2
    · apply mul_left_cancel₀ h
      linear_combination v * h4 - s * h2
  · rintro u v ⟨h, h1, h2⟩ a b c d
    exact ⟨h, by linear_combination a * h1 + b * h2, by linear_combination c * h1 + d * h2⟩
