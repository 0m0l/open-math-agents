import OMAStatements.S_mo_361022
import Mathlib
open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361022.main) := by
  intro h
  have := h (X ^ 2 - C (1 / 2) * X + C (1 / 4)) (1/2) (fun h => by simpa using congrArg (eval 0) h) (by norm_num) (by norm_num) (fun w hw => ?_) 1 (by simp)
  · rw [OMA.S_mo_361022.conjRecip, show (X ^ 2 - C (1 / 2) * X + C (1 / 4) : ℂ[X]).natDegree = 2 by compute_degree!] at this
    simp [Finset.sum_range_succ, map_ofNat] at this
    norm_num at this
  · have := congrArg norm (by linear_combination (w + 1 / 2) * (by simpa [IsRoot] using hw : w ^ 2 - 1 / 2 * w + 1 / 4 = 0) : w ^ 3 = -1 / 8)
    simp at this
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1/2)]
