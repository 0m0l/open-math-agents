import OMAStatements.S_mo_69426
import Mathlib
open OMA.S_mo_69426 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69426.main) := by
  rintro ⟨I,s,hs,h,r⟩
  have e := r (-X 1) (X 0)
  rw [h,h] at e
  simp [pull] at e
  have h₁ : period (-X 1) (X 0) = 2*Real.pi := by
    unfold period
    simp [← sq, Real.sin_sq_add_cos_sq]
  have h₂ : period (X 1) (-X 0) = -(2*Real.pi) := by
    unfold period
    have hh : ∀ t : ℝ, -(Real.sin t * Real.sin t) + -(Real.cos t * Real.cos t) = -1 := by
      intro t
      nlinarith [Real.sin_sq_add_cos_sq t]
    simp [hh]
  rw [h₁,h₂] at e
  rcases hs with rfl | rfl <;> rcases e with he | he <;> linarith [Real.pi_pos]
