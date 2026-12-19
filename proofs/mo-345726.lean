import OMAStatements.S_mo_345726
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  have intRoot (x : ℝ) (hx : x ^ 2 = x + 1) : IsIntegral ℤ x := by
    refine ⟨X ^ 2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
    · have hd : (X + 1 : ℤ[X]).degree ≤ 1 := by
        simpa using degree_add_le (X : ℤ[X]) 1
      exact hd.trans_lt (by decide)
    · simp
      linarith
  refine ⟨Real.goldenRatio, ⟨1 / 2, 1 / 2, ?_⟩, intRoot _ Real.goldenRatio_sq, ?_,
    Real.one_lt_goldenRatio, ?_⟩
  · norm_num [Real.goldenRatio]
    ring
  · rw [Real.inv_goldenRatio]
    exact (intRoot _ Real.goldenConj_sq).neg
  · have h : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact Real.goldenRatio_lt_two.trans h
