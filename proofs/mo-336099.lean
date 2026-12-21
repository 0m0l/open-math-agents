import OMAStatements.S_mo_336099
import Mathlib.Algebra.Order.Star.Real

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336099.main) := by
  intro h
  have p (a : Fin 4 → ℝ) : (vecMulVec a a).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star a
  have := (h 4 (by norm_num) _ _ ((p ![1, 1, 0, 0]).add (p ![0, 0, 1, 1]))
    ((p ![1, 0, 1, 0]).add (p ![0, 1, 0, 1])) ?_ ?_ ?_ ?_).dotProduct_mulVec_nonneg ![1, -1, -1, 1]
  · simp [dotProduct, mulVec, Fin.sum_univ_four, OMA.S_mo_336099.hadamardL2, vecMulVec] at this
    norm_num at this
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  all_goals simp [Fin.forall_fin_succ, vecMulVec]
