import OMAStatements.S_mo_384717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hsum hlow hpos
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hf.continuous, Filter.Tendsto.mono_right ?_ atTop_le_cocompact⟩
  set M := ∑ k ∈ Finset.range d, ‖p k‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => norm_nonneg _
  have key (x) (hx : 1 ≤ ‖x‖) : c * ‖x‖ ^ d - M * ‖x‖ ^ (d - 1) ≤ f x := by
    have h1 := sum_le_hasSum (Finset.range (d + 1))
      (fun k hk => hpos k (by rw [Finset.mem_range] at hk; omega) x) (hsum x)
    rw [Finset.sum_range_succ] at h1
    have h2 : -(M * ‖x‖ ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, p k (fun _ => x) := by
      rw [hM, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have e1 := (p k).le_opNorm_mul_pow_of_le (pi_norm_const_le x)
      have e2 : ‖x‖ ^ k ≤ ‖x‖ ^ (d - 1) := pow_le_pow_right₀ hx (by rw [Finset.mem_range] at hk; omega)
      have e3 := neg_abs_le (p k (fun _ => x))
      rw [Real.norm_eq_abs] at e1
      nlinarith [norm_nonneg (p k)]
    linarith [hlow x]
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [(isCompact_closedBall 0 (max 1 ((M + |B|) / c))).compl_mem_cocompact] with x hx
  simp [div_lt_iff₀ hc] at hx
  obtain ⟨h1x, h2x⟩ := hx
  have hpow : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have h4 : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ h1x.le
  have h5 := key x h1x.le
  rw [hpow] at h5
  nlinarith [mul_nonneg (sub_nonneg.2 h2x.le) (sub_nonneg.2 h4),
    mul_nonneg (abs_nonneg B) (sub_nonneg.2 h4), le_abs_self B]
