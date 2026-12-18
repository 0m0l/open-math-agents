import OMAStatements.S_arxiv_1908_06041

open scoped Matrix
open OMA.S_arxiv_1908_06041

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ha k _h α
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  set z : ℂ := 2 * (a : ℂ) * k
  have hmat : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - intervalDtN a k =
      !![α - k * (-Complex.cot z), -(k * (Complex.sin z)⁻¹);
         -(k * (Complex.sin z)⁻¹), α - k * (-Complex.cot z)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [intervalDtN, z, Algebra.algebraMap_eq_smul_one]
  rw [hmat, Matrix.det_fin_two_of]
  have hfact :
      (α - k * -Complex.cot z) * (α - k * -Complex.cot z) -
        -(k * (Complex.sin z)⁻¹) * -(k * (Complex.sin z)⁻¹) =
      (α - k * ((Complex.sin z)⁻¹ - Complex.cot z)) *
        (α - k * (-(Complex.sin z)⁻¹ - Complex.cot z)) := by
    ring
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
