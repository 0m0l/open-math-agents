import OMAStatements.S_mo_361003
import Mathlib

open OMA.S_mo_361003

theorem OMA.solution : type_of% @OMA.S_mo_361003.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Relative Conley-Zehnder grading in ZMod (2N)
    intro N μ₀ μ₁ μ₂ u₁ u₂ c a b m₁ m₂
    refine ⟨⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩, by abel, ?_, fun h1 h2 => ?_⟩
    · have hdiff : (a + 2 * (N : ℤ) * m₁) - (b + 2 * (N : ℤ) * m₂) =
          (a - b) + ((2 * N : ℕ) : ℤ) * (m₁ - m₂) := by push_cast; ring
      rw [hdiff, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    · rw [h1, h2]; abel
  · -- (2) Source sign-mismatch witness in ZMod 4
    refine ⟨0, -1, 1, by decide, by decide⟩
  · -- (3) Exact SL(2, ℝ) symplecticity, nondegeneracy criterion, and trace dichotomy
    intro A hdet
    have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rwa [Matrix.det_fin_two] at hdet
    have hsymp : ∀ u v : Fin 2 → ℝ, symp2 (A.mulVec u) (A.mulVec v) = symp2 u v := fun u v => by
      unfold symp2 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_two]
      linear_combination (u 0 * v 1 - u 1 * v 0) * hdet'
    have hchar : (A - 1).det = 2 - A.trace := by
      rw [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      linarith
    have hiff : (A - 1).det ≠ 0 ↔ A.trace ≠ 2 := by
      rw [hchar]
      exact ⟨fun h ht => h (by linarith), fun h ht => h (by linarith)⟩
    have hdich : (A - 1).det ≠ 0 → 2 < A.trace ∨ A.trace < -2 ∨ A.trace = -2 ∨ |A.trace| < 2 := by
      intro _
      by_cases h1 : 2 < A.trace
      · exact Or.inl h1
      · by_cases h2 : A.trace < -2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : A.trace = -2
          · exact Or.inr (Or.inr (Or.inl h3))
          · right; right; right
            rw [abs_lt]
            have hne : A.trace ≠ 2 := hiff.mp ‹_›
            exact ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3),
              lt_of_le_of_ne (not_lt.mp h1) hne⟩
    exact ⟨hsymp, hchar, hiff, hdich⟩
