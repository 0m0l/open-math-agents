import OMAStatements.S_mo_146245
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_146245.main := by
  have k (x : ℝ) n (h : n ≠ 0) (i : x ^ n = 1) : x = 1 ∨ x = -1 := ((pow_eq_one_iff_of_ne_zero h).1 i).imp_right And.left
  refine ⟨k, fun V _ _ h f n i j => ?_⟩
  obtain ⟨c, d, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h f.toLinearMap
  have e v : f v = c • v := congr($d v)
  have : c ^ n = 1 := by
    simpa [Units.ext_iff, d, h] using congrArg LinearEquiv.det j
  obtain rfl | rfl := k c n i this <;> simp [e]
