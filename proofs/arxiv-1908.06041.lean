import OMAStatements.S_arxiv_1908_06041

open OMA.S_arxiv_1908_06041
open scoped Matrix

lemma OMA.interval_matrix_spectrum (d b α : ℂ) :
    α ∈ spectrum ℂ (!![d, b; b, d] : Matrix (Fin 2) (Fin 2) ℂ) ↔
      α = d + b ∨ α = d - b := by
  classical
  change ¬ IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - !![d, b; b, d]) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet :
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - !![d, b; b, d]).det =
        (α - (d + b)) * (α - (d - b)) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ha k _h α
  let z : ℂ := 2 * (a : ℂ) * k
  let d : ℂ := k * (-Complex.cot z)
  let b : ℂ := k * (Complex.sin z)⁻¹
  change α ∈ spectrum ℂ (!![d, b; b, d] : Matrix (Fin 2) (Fin 2) ℂ) ↔
    α = k * ((Complex.sin z)⁻¹ - Complex.cot z) ∨
    α = k * (-(Complex.sin z)⁻¹ - Complex.cot z)
  rw [OMA.interval_matrix_spectrum]
  have hplus : d + b = k * ((Complex.sin z)⁻¹ - Complex.cot z) := by
    dsimp [d, b]
    ring
  have hminus : d - b = k * (-(Complex.sin z)⁻¹ - Complex.cot z) := by
    dsimp [d, b]
    ring
  rw [hplus, hminus]
