import OMAStatements.S_mo_168359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168359.main := by
  intro R _ _ t x y z ht
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨h1, -, -⟩ := h1
    obtain ⟨h3, h4, -⟩ := h2
    have hy : y = 0 := neg_eq_zero.mp h4
    subst hy
    have hx : x = 0 := by
      have h5 : x * (1 - t) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h5 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h).symm ht
    subst hx
    exact ⟨rfl, rfl, by linear_combination -h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp
