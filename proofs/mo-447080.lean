import OMAStatements.S_mo_447080
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_447080.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z₁ w₁ z₂ w₂
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_447080.sp1ToSU2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro A
    constructor
    · rintro ⟨hunit, hdet⟩
      refine ⟨A 0 0, A 1 0, ?_, ?_⟩
      · have h00 := congr_fun (congr_fun hunit 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h00
      · have h00 : starRingEnd ℂ (A 0 0) * A 0 0 + starRingEnd ℂ (A 1 0) * A 1 0 = 1 := by
          have := congr_fun (congr_fun hunit 0) 0
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
        have h01 : starRingEnd ℂ (A 0 0) * A 0 1 + starRingEnd ℂ (A 1 0) * A 1 1 = 0 := by
          have := congr_fun (congr_fun hunit 0) 1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
        have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hdet
        have hA01 : A 0 1 = -starRingEnd ℂ (A 1 0) := by
          linear_combination
            -A 0 1 * h00 + A 0 0 * h01 - starRingEnd ℂ (A 1 0) * hd
        have hA11 : A 1 1 = starRingEnd ℂ (A 0 0) := by
          linear_combination
            -A 1 1 * h00 + A 1 0 * h01 + starRingEnd ℂ (A 0 0) * hd
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_447080.sp1ToSU2, hA01, hA11]
    · rintro ⟨z, w, hnorm, rfl⟩
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_447080.sp1ToSU2, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two]
        · exact hnorm
        · ring
        · ring
        · linear_combination hnorm
      · simp [OMA.S_mo_447080.sp1ToSU2, Matrix.det_fin_two]
        linear_combination hnorm
  · intro R _ x y t
    dsimp only
    ring
  · intro c_plus c_minus σ χ h1 h2
    constructor <;> linarith
  · intro c_plus c_minus h1 h2
    constructor <;> linarith
