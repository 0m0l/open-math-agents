import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1


private lemma exp_square_bound (A c : ℝ) (ha : 1 < A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (-c * Real.log x ^ A) * x ^ (2 : ℝ) ≤ K := by
  let T := (2 / c) ^ (A - 1)⁻¹
  have ht : 0 < T := by unfold T; positivity
  refine ⟨Real.exp (2*T), Real.exp_pos _, ?_⟩
  intro x hx
  have hlog := Real.log_nonneg hx
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add, Real.exp_le_exp]
  by_cases h : Real.log x ≤ T
  · have h' := mul_nonneg hc.le (Real.rpow_nonneg hlog A)
    linarith
  · have h' : 2 / c ≤ Real.log x ^ (A-1) := by
      calc
        2 / c = T ^ (A - 1) := (Real.rpow_inv_rpow (by positivity) (sub_pos.mpr ha).ne').symm
        _ ≤ _ := Real.rpow_le_rpow ht.le (le_of_not_ge h) (sub_pos.mpr ha).le
    have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h') hlog
    have hpow : Real.log x ^ A = Real.log x ^ (A-1) * Real.log x := by
      simpa using Real.rpow_add_of_nonneg hlog (sub_pos.mpr ha).le (show (0:ℝ) ≤ 1 by norm_num)
    rw [hpow]
    linarith
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H2_R1.H1 := by
  intro A c ha hc
  obtain ⟨K,hK,bound⟩ := exp_square_bound A c ha hc
  have geo := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (by norm_num)).mul_left K
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) geo
  have h := bound ((2:ℝ)^m) (one_le_pow₀ (by norm_num))
  rw [Real.log_pow, Real.rpow_two] at h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_comm ((2:ℝ)^m), mul_assoc, ← sq]
  exact h
