import OMAStatements.S_mo_83728
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have hrw : (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) * FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    simp only [map_mul, Units.val_mul, Int.cast_mul]; ring
  rw [hrw]
  have hnn := FractionalIdeal.absNorm_nonneg (I₁ * I₂ * I₃)
  constructor
  · rintro ⟨hle, heq⟩
    have hs : s₁ * s₂ * s₃ = 1 := by
      rcases Int.units_eq_one_or (s₁ * s₂ * s₃) with h | h
      · exact h
      · rw [h] at heq; push_cast at heq; linarith
    rw [hs] at heq
    simp only [Units.val_one, Int.cast_one, one_mul] at heq
    refine ⟨?_, hs⟩
    obtain ⟨I₀, hI₀⟩ := (FractionalIdeal.le_one_iff_exists_coeIdeal).mp hle
    rw [← hI₀] at heq ⊢
    rw [FractionalIdeal.coeIdeal_absNorm] at heq
    have h1 : Ideal.absNorm I₀ = 1 := by exact_mod_cast heq
    rw [Ideal.absNorm_eq_one_iff] at h1
    rw [h1, FractionalIdeal.coeIdeal_top]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp
