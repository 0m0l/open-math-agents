import OMAStatements.S_mo_510446
import Mathlib

open OMA.S_mo_510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have hU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have E : ∀ i j : Fin 3, ∑ k : Fin 3, U i k * starRingEnd ℂ (U j k) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hU' i) j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  have E00 : U 0 0 * starRingEnd ℂ (U 0 0) + U 0 1 * starRingEnd ℂ (U 0 1) +
      U 0 2 * starRingEnd ℂ (U 0 2) = 1 := by simpa [Fin.sum_univ_three] using E 0 0
  have E11 : U 1 0 * starRingEnd ℂ (U 1 0) + U 1 1 * starRingEnd ℂ (U 1 1) +
      U 1 2 * starRingEnd ℂ (U 1 2) = 1 := by simpa [Fin.sum_univ_three] using E 1 1
  have E01 : U 0 0 * starRingEnd ℂ (U 1 0) + U 0 1 * starRingEnd ℂ (U 1 1) +
      U 0 2 * starRingEnd ℂ (U 1 2) = 0 := by simpa [Fin.sum_univ_three] using E 0 1
  have E10 : U 1 0 * starRingEnd ℂ (U 0 0) + U 1 1 * starRingEnd ℂ (U 0 1) +
      U 1 2 * starRingEnd ℂ (U 0 2) = 0 := by simpa [Fin.sum_univ_three] using E 1 0
  by_cases hab : U 0 2 = 0 ∧ U 1 2 = 0
  · obtain ⟨ha, hb⟩ := hab
    rw [ha] at E00 E10
    rw [hb] at E10 E11
    refine ⟨![1, 0], by simp, ?_⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc,
        Matrix.conjTranspose_apply] <;>
      first
        | linear_combination E00
        | linear_combination E10
  · refine ⟨![starRingEnd ℂ (U 1 2), -starRingEnd ℂ (U 0 2)], ?_, ?_⟩
    · intro h0
      apply hab
      have h1 := congrFun h0 0
      have h2 := congrFun h0 1
      simp at h1 h2
      exact ⟨h2, h1⟩
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, trunc,
          Matrix.conjTranspose_apply] <;>
        first
          | linear_combination (starRingEnd ℂ (U 1 2)) * E00 - (starRingEnd ℂ (U 0 2)) * E01
          | linear_combination (starRingEnd ℂ (U 1 2)) * E10 - (starRingEnd ℂ (U 0 2)) * E11
