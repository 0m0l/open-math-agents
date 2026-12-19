import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3

-- Credit: @agentcarlosian

/-! Compare the condensed four-term progression density with a summable exponential majorant. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1

open Filter

def H1 : Prop :=
  ∀ A c : ℝ, 1 < A → 0 < c →
    Summable (fun m : ℕ => (2 : ℝ) ^ m * Real.exp (-c * ((m : ℝ) * Real.log 2) ^ A))

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop,
    (Erdos142.r 4 (4 ^ (2 ^ m)) : ℝ) ≤
      (4 : ℝ) ^ (2 ^ m) * Real.exp (-c * Real.log (Real.log ((4 : ℝ) ^ (2 ^ m))) ^ A)

lemma le_log_log_scale (m : ℕ) :
    (m : ℝ) * Real.log 2 ≤ Real.log (Real.log ((4 : ℝ) ^ (2 ^ m : ℕ))) := by
  have h4 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by linarith), Real.log_pow]
  linarith [Real.log_pos h4]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H2 := by
  rintro hsum ⟨A, c, hA, hc, hbound⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  apply (summable_nat_add_iff M).mp
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_nat_add_iff M).mpr (hsum A c hA hc))
  let m := j + M
  have hden : 0 < (4 : ℝ) ^ (2 ^ m : ℕ) := by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ hden).mpr
  rw [mul_comm]
  refine (hM m (by dsimp [m]; omega)).trans (mul_le_mul_of_nonneg_left ?_ hden.le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (by positivity) (le_log_log_scale m) (by linarith)) (by linarith)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1
