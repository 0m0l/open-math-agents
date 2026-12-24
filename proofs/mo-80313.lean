import OMAStatements.S_mo_80313
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_80313.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
    have h2 : v ^ 2 = (x * y) ^ 2 := by rw [← h, ← hx, ← hy]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · exact ⟨x, y, hx.symm, h3, hy.symm⟩
    · exact ⟨x, -y, hx.symm, by rw [h3]; ring, by rw [← hy]; ring⟩
  · intro x y x' y' h1 h2 h3
    by_cases hx : x = 0
    · subst hx
      have hx' : x' = 0 := by
        have : x' ^ 2 = 0 := by rw [← h1]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      subst hx'
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3.symm with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨by simp, h⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1.symm with h | h
      · subst h
        exact Or.inl ⟨rfl, (mul_left_cancel₀ hx h2).symm⟩
      · subst h
        refine Or.inr ⟨rfl, mul_left_cancel₀ hx ?_⟩
        linear_combination h2
  · intro t x y
    ext <;> simp <;> ring
