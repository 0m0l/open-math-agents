import OMAStatements.S_oeis_a217976
import Mathlib

open OMA.S_oeis_a217976 Real

theorem OMA.solution : type_of% @OMA.S_oeis_a217976.main := by
  intro n i j _ _ hi hj
  simp only [A217865, A050504] at hi hj
  by_contra! h
  have mono : Monotone fun k : ℕ => ((k : ℝ) + 1) * log ((k : ℝ) + 1) - k * log k := by
    refine monotone_nat_of_le_succ fun k => ?_
    have := convexOn_mul_log.2 (Set.mem_Ici.2 (Nat.cast_nonneg k))
      (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ k + 1 + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, (by ring : (1 / 2 : ℝ) * k + 1 / 2 * (k + 1 + 1) = k + 1)] at this
    push_cast
    linarith
  have := mono h
  have f (a : ℝ) : (⌊a⌋ : ℝ) ≤ a ∧ a < ⌊a⌋ + 1 := ⟨Int.floor_le a, Int.lt_floor_add_one a⟩
  have := f (((i : ℝ) + 1) * log ((i : ℝ) + 1))
  have := f ((i : ℝ) * log i)
  have := f (((j : ℝ) + 1) * log ((j : ℝ) + 1))
  have := f ((j : ℝ) * log j)
  have a := congrArg (Int.cast (R := ℝ)) hi
  have b := congrArg (Int.cast (R := ℝ)) hj
  push_cast at a b
  linarith

