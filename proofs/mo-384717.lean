import OMAStatements.S_mo_384717
import Mathlib

/-!
f is continuous since it is analytic. The terms of degree above d are
nonnegative, so f x is at least the partial sum up to degree d, hence at least
c ‖x‖^d - M ‖x‖^(d-1) when ‖x‖ ≥ 1, where M bounds the norms of the lower
coefficients. This tends to +∞ at infinity, so f tends to atTop along the
cocompact filter, which makes it proper.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hsum hlow hpos
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hf.continuous, Filter.Tendsto.mono_right ?_ atTop_le_cocompact⟩
  have hM0 : 0 ≤ ∑ k ∈ Finset.range d, ‖p k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have key : ∀ x : OMA.S_mo_384717.Domain n, 1 ≤ ‖x‖ →
      c * ‖x‖ ^ d - (∑ k ∈ Finset.range d, ‖p k‖) * ‖x‖ ^ (d - 1) ≤ f x := by
    intro x hx
    have h1 := sum_le_hasSum (Finset.range (d + 1))
      (fun k hk => hpos k (by rw [Finset.mem_range] at hk; omega) x) (hsum x)
    rw [Finset.sum_range_succ] at h1
    have h2 : -((∑ k ∈ Finset.range d, ‖p k‖) * ‖x‖ ^ (d - 1)) ≤
        ∑ k ∈ Finset.range d, p k (fun _ => x) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : k ≤ d - 1 := by rw [Finset.mem_range] at hk; omega
      have e1 := (p k).le_opNorm_mul_pow_of_le (pi_norm_const_le x)
      have e2 : ‖x‖ ^ k ≤ ‖x‖ ^ (d - 1) := pow_le_pow_right₀ hx hk'
      have e3 := neg_abs_le (p k (fun _ => x))
      rw [Real.norm_eq_abs] at e1
      nlinarith [norm_nonneg (p k)]
    linarith [hlow x]
  rw [Filter.tendsto_atTop]
  intro B
  have hK := isCompact_closedBall (0 : OMA.S_mo_384717.Domain n)
    (max 1 (((∑ k ∈ Finset.range d, ‖p k‖) + |B|) / c))
  filter_upwards [hK.compl_mem_cocompact] with x hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have h1x : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx.le
  have h2x := le_trans (le_max_right _ _) hx.le
  rw [div_le_iff₀ hc] at h2x
  have hpow : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ h1x
  have h5 := key x h1x
  rw [hpow] at h5
  nlinarith [mul_nonneg (sub_nonneg.2 h2x) (sub_nonneg.2 h4),
    mul_nonneg (abs_nonneg B) (sub_nonneg.2 h4), le_abs_self B]
