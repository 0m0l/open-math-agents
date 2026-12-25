import OMAStatements.S_mo_314501

open OMA.S_mo_314501
open Filter MeasureTheory
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_314501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d c z₀ z₁ hd
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj : j.val ≤ d := by omega
      simp only [veronese, mul_pow]
      calc
        _ = (c ^ (d - j.val) * c ^ j.val) * (z₀ ^ (d - j.val) * z₁ ^ j.val) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]
    · constructor
      · intro h
        have h₀ := h 0
        have h₁ := h ⟨d, by omega⟩
        simp [veronese] at h₀ h₁
        exact ⟨h₀.1, h₁.1⟩
      · rintro ⟨rfl, rfl⟩ j
        by_cases hj : j.val = 0
        · simp [veronese, hj, zero_pow (by omega : d ≠ 0)]
        · simp [veronese, zero_pow hj]
    · rw [add_comm (‖z₀‖ ^ 2) (‖z₁‖ ^ 2), add_pow]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp only [veronese, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
  · intro d R hd hR
    have he : 0 < 2 * d := by omega
    have hn (r : ℝ) (hr : 0 ≤ r) : 1 + r ^ (2 * d) ≠ 0 := by positivity
    have hder (r : ℝ) (hr : 0 ≤ r) :
        HasDerivAt (fun x : ℝ => (d : ℝ) * (1 - 1 / (1 + x ^ (2 * d))))
          (2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2) r := by
      have hp := (hasDerivAt_id r).pow (2 * d)
      have hq := (hasDerivAt_const r (1 : ℝ)).add hp
      have hi := (hasDerivAt_const r (1 : ℝ)).div hq (hn r hr)
      have hh := ((hasDerivAt_const r (1 : ℝ)).sub hi).const_mul (d : ℝ)
      have hEq :
          (d : ℝ) * (0 - (0 * (1 + r ^ (2 * d)) -
            1 * (0 + ((2 * d : ℕ) : ℝ) * r ^ (2 * d - 1) * 1)) /
            (1 + r ^ (2 * d)) ^ 2) =
          2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2 := by
        push_cast
        ring
      rw [← hEq]
      exact hh
    have hint : IntervalIntegrable
        (fun r : ℝ => 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2)
        volume 0 R := by
      apply ContinuousOn.intervalIntegrable
      apply (continuous_const.mul (continuous_id.pow _)).continuousOn.div
        ((continuous_const.add (continuous_id.pow _)).pow _).continuousOn
      intro r hr
      rw [Set.uIcc_of_le hR] at hr
      exact pow_ne_zero _ (hn r hr.1)
    have hval : (∫ r in (0 : ℝ)..R, 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) /
        (1 + r ^ (2 * d)) ^ 2) = (d : ℝ) * (1 - 1 / (1 + R ^ (2 * d))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hder r (by rw [Set.uIcc_of_le hR] at hr; exact hr.1)) hint]
      simp [zero_pow (Nat.ne_of_gt he)]
    refine ⟨hval, ?_⟩
    rw [hval]
    have hdreal : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    calc
      _ < (d : ℝ) * 1 := mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) hdreal
      _ = _ := mul_one _
  · intro d hd
    have hp : Tendsto (fun R : ℝ => R ^ (2 * d)) atTop atTop :=
      tendsto_pow_atTop (by omega : 2 * d ≠ 0)
    have hq : Tendsto (fun R : ℝ => 1 + R ^ (2 * d)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hp
    have hi : Tendsto (fun R : ℝ => (1 + R ^ (2 * d))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hq
    simpa [one_div] using (tendsto_const_nhds (x := (d : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)
  · intro d e
    constructor
    · intro h
      have hd : 1 ≤ d := by
        cases d <;> simp_all
      have he : 1 ≤ e := by
        cases e <;> simp_all
      exact (mul_eq_one_iff_of_one_le hd he).mp h
    · rintro ⟨rfl, rfl⟩
      rfl
