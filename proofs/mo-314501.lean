import OMAStatements.S_mo_314501
import Mathlib

open OMA.S_mo_314501

theorem OMA.solution : type_of% @OMA.S_mo_314501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Veronese homogeneity, nonvanishing, and binomial Fubini-Study norm pullback
    intro d c z₀ z₁ hd1
    refine ⟨?_, ?_, ?_⟩
    · intro j; unfold veronese
      rw [mul_pow, mul_pow]
      have hpow : c ^ (d - j.val) * c ^ j.val = c ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
      linear_combination z₀ ^ (d - j.val) * z₁ ^ j.val * hpow
    · constructor
      · intro h
        have h0 := h ⟨0, Nat.zero_lt_succ d⟩
        have hd := h ⟨d, Nat.lt_succ_self d⟩
        unfold veronese at h0 hd
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul] at h0 hd
        exact ⟨eq_zero_of_pow_eq_zero h0, eq_zero_of_pow_eq_zero hd⟩
      · rintro ⟨rfl, rfl⟩ j
        unfold veronese
        by_cases hj : j.val = 0
        · simp [hj, zero_pow (by omega : d ≠ 0)]
        · simp [zero_pow hj]
    · have hterm : ∀ j : Fin (d + 1),
          (Nat.choose d j.val : ℝ) * ‖veronese d z₀ z₁ j‖ ^ 2 =
          (‖z₁‖ ^ 2) ^ j.val * (‖z₀‖ ^ 2) ^ (d - j.val) * (Nat.choose d j.val : ℝ) := fun j => by
        unfold veronese
        rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
          mul_comm (d - j.val) 2, mul_comm j.val 2, pow_mul, pow_mul]
        ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (‖z₁‖ ^ 2) ^ k * (‖z₀‖ ^ 2) ^ (d - k) * (Nat.choose d k : ℝ)) (d + 1),
        ← add_pow (‖z₁‖ ^ 2) (‖z₀‖ ^ 2) d, add_comm]
  · -- (2) Exact Fubini-Study instanton charge integral on [0, R]
    intro d R hd hR
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => -(d : ℝ) / (1 + x ^ (2 * d)))
          (2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2) r := fun r _ => by
      have hden : HasDerivAt (fun x : ℝ => 1 + x ^ (2 * d)) (((2 * d : ℕ) : ℝ) * r ^ (2 * d - 1)) r := by
        simpa using (hasDerivAt_pow (2 * d) r).const_add 1
      have hpos : 0 < 1 + r ^ (2 * d) := by
        have hnn : 0 ≤ r ^ (2 * d) := by
          rw [mul_comm, pow_mul]; exact sq_nonneg _
        linarith
      have h := (hasDerivAt_const r (-(d : ℝ))).fun_div hden hpos.ne'
      have hv : (0 * (1 + r ^ (2 * d)) - -(d : ℝ) * (((2 * d : ℕ) : ℝ) * r ^ (2 * d - 1))) /
          (1 + r ^ (2 * d)) ^ 2 = 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2 := by
        push_cast; ring
      rwa [hv] at h
    have hc : ContinuousOn (fun r : ℝ => 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2)
        (Set.uIcc (0 : ℝ) R) := by
      refine (continuousOn_const.mul (continuousOn_id.pow _)).div
        ((continuousOn_const.add (continuousOn_id.pow _)).pow 2) fun r _ => ?_
      have hnn : 0 ≤ r ^ (2 * d) := by
        rw [mul_comm, pow_mul]; exact sq_nonneg _
      positivity
    have hi : ∫ r in (0 : ℝ)..R, 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2 =
        (d : ℝ) * (1 - 1 / (1 + R ^ (2 * d))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
      rw [zero_pow (by omega : 2 * d ≠ 0)]; ring
    have hlt : (d : ℝ) * (1 - 1 / (1 + R ^ (2 * d))) < (d : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hden : 0 < 1 + R ^ (2 * d) := by positivity
      have hdiv : 0 < 1 / (1 + R ^ (2 * d)) := by positivity
      nlinarith
    exact ⟨hi, by rw [hi]; exact hlt⟩
  · -- (3) Limit as R → +∞ equals d
    intro d hd
    have hpow : Filter.Tendsto (fun R : ℝ => R ^ (2 * d)) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by omega : 2 * d ≠ 0)
    have hinv : Filter.Tendsto (fun R : ℝ => 1 / (1 + R ^ (2 * d))) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1 hpow)
      simpa [Function.comp_def, one_div] using h
    simpa using (hinv.const_sub 1).const_mul (d : ℝ)
  · -- (4) Degree-1 multiplicativity
    intro d e
    exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
