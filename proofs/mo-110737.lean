import OMAStatements.S_mo_110737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110737.main := by
  refine ⟨fun a b p hp h => ?_, fun a b h => ?_, fun a b p M ha hb hM hd => ?_,
    by rw [Matrix.card_GL_field]; simp [Fin.prod_univ_two, ZMod.card], by norm_num⟩
  · exact eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h ((a - b).natAbs + 1)
      (by omega)) (by
        rw [Int.natAbs_pow, Int.natAbs_natCast]
        exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp)))
  · obtain ⟨q, hq, hd⟩ := h (a - b).natAbs
    exact eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hq)
  · exact eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd (abs_lt_of_sq_lt_sq (by
      nlinarith [sq_nonneg (a + b), (by exact_mod_cast hM : (16 : ℤ) * p < M ^ 2)])
      (by positivity)))
