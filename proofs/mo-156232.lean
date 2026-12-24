import OMAStatements.S_mo_156232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156232.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Sylvester criterion for 2x2 real symmetric matrix
    intro a b c Y
    have hq : ∀ x : Fin 2 → ℝ,
        dotProduct x (Y.mulVec x) = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := fun x ↦ by
      simp [Y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    constructor
    · intro hpos
      have ha : 0 < a := by
        have := hpos ![1, 0] (by intro h; have := congrFun h 0; simp at this)
        rw [hq] at this; simpa using this
      have hdet : 0 < a * c - b ^ 2 := by
        have hne : (![-b, a] : Fin 2 → ℝ) ≠ 0 := by
          intro h; have := congrFun h 1; simp at this; linarith
        have := hpos ![-b, a] hne
        rw [hq] at this
        have hsimp : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        rw [hsimp] at this
        nlinarith
      exact ⟨ha, hdet⟩
    · rintro ⟨ha, hdet⟩ x hx
      rw [hq]
      have hid : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
      have hpos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := by
            intro hx0; apply hx; funext i; fin_cases i <;> assumption
          rw [hx1]; simp only [mul_zero, add_zero]; simpa using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) hx0)
        · have h2 : 0 < (a * c - b ^ 2) * x 1 ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
          nlinarith [sq_nonneg (a * x 0 + b * x 1)]
      nlinarith
  · -- 2. Siegel inversion -tau^-1 is symmetric and inverse of -tau
    intro K _ t₁ t₁₂ t₂ τ τinv hdet
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [τinv]
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [τ, τinv] <;> try (field_simp [hdet]; ring)
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [τ, τinv] <;> try (field_simp [hdet]; ring)
  · -- 3. Weight-0 invariance of absolute Igusa invariants
    intro K _ I₂ I₄ I₆ I₁₀ lam hlam hI10
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hlam, hI10]
  · -- 4. Diagonal product locus tau_12 = 0
    intro z₁ z₂ τ
    refine ⟨⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by nlinarith⟩⟩,
      fun hz₁ hz₂ ↦ ?_⟩
    have hdet : τ.det = z₁ * z₂ := by rw [Matrix.det_fin_two]; simp [τ]
    rw [hdet]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz₁, hz₂]
