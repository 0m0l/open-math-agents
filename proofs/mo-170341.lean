import OMAStatements.S_mo_170341

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_170341.main) := by
  rintro ⟨ev, rhs, hc, h⟩
  have h₁ := h 1 0 (C (1 : ℂ)) (C (1 : ℂ))
    (by simp) (by simp) (by simp) (by simp)
  have h₂ := h 1 0 (C (1 : ℂ)) (C (2 : ℂ))
    (by simp) (by simp) (by norm_num) (by simp)
  have he := h₁.trans h₂.symm
  rw [hc 1 1 (by norm_num), hc 2 1 (by norm_num)] at he
  norm_num at he
