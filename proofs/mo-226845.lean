import OMAStatements.S_mo_226845
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_226845

theorem OMA.solution : type_of% @OMA.S_mo_226845.main := by
  have integral_log (ε : ℝ) (hε : 0 < ε) :
      (∫ x in ε..1, (1 : ℝ) ^ 2 / x) = -Real.log ε := by
    simpa only [one_pow, one_div, Real.log_inv] using integral_inv_of_pos hε zero_lt_one
  refine ⟨?_, ⟨fun ε hε _ => integral_log ε hε, ?_⟩, ?_⟩
  · intro lam c S hlam
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun k _ => sq_nonneg (c k)) (fun k _ => ?_) (fun k _ => ?_)
    · exact mul_nonneg (by linarith [hlam k]) (sq_nonneg (c k))
    · rw [mul_pow, Real.sq_sqrt (by linarith [hlam k] : 0 ≤ 1 + lam k)]
      exact le_of_eq (by ring)
  · intro M
    let ε := Real.exp (-(max M 0 + 1))
    have hε : 0 < ε := Real.exp_pos _
    refine ⟨ε, hε, Real.exp_lt_one_iff.mpr (by linarith [le_max_right M 0]), ?_⟩
    rw [integral_log ε hε]
    dsimp [ε]
    rw [Real.log_exp]
    linarith [le_max_left M 0]
  · intro h
    have hharm : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) := by
      refine h.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      push_cast
      have hd : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc
        1 / ((m : ℝ) + 1) ≤ 8 / (2 * (m : ℝ) + 1) := by
          apply (div_le_div_iff₀ hm hd).2
          linarith [Nat.cast_nonneg (α := ℝ) m]
        _ = _ := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hd.ne']
          <;> ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm)
