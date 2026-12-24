import OMAStatements.S_mo_44608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44608.main := by
  intro a b c z q hq ha hb
  have hab : b - a ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, ha] at hb
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, hne, h1, h2⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by simpa using hne
      left
      have : a * x = z * x := by simpa using h1
      exact (mul_right_cancel₀ hx this).symm
    · right
      exact (mul_right_cancel₀ hy h2).symm
  · rintro (h | h)
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [h]
    · refine ⟨c, b - a, Or.inr hab, ?_, ?_⟩
      · rw [h]; ring
      · rw [h]
  · rintro (h | h)
    · left; rw [h, ha]
    · right; rw [h, hb]
