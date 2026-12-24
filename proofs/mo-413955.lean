import OMAStatements.S_mo_413955
import Mathlib

-- Problem: mo-413955
-- Upstream: https://mathoverflow.net/questions/413955
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_413955.main := by
  intro K θ ε q M A he het _ hq hM hA hm hk hsmall hlarge
  have hq0 : 0 < q := by linarith
  have hp := mul_pos he hq0
  have hn := mul_pos (sub_pos.mpr het) hq0
  let f := fun t : ℝ => (t ^ (-(θ - ε)) * K t) ^ q / t
  have hf : Measurable f := by unfold f; fun_prop
  have compare (s : Set ℝ) (hs : MeasurableSet s) (pos : ∀ t ∈ s, 0 < t)
      (C r : ℝ) (hc : 0 ≤ C)
      (bound : ∀ t ∈ s, t ^ (-(θ - ε)) * K t ≤ C * t ^ r)
      (hi : IntegrableOn (fun t : ℝ => t ^ (r * q - 1)) s) :
      IntegrableOn f s ∧ ∫ t in s, f t ≤ C ^ q * ∫ t in s, t ^ (r * q - 1) := by
    let g := fun t : ℝ => C ^ q * t ^ (r * q - 1)
    have hg : IntegrableOn g s := Integrable.const_mul hi _
    have le : ∀ t ∈ s, f t ≤ g t := by
      intro t ht
      have ht0 := pos t ht
      have hkt := hk t ht0
      unfold f g
      rw [Real.rpow_sub_one ht0.ne', Real.rpow_mul ht0.le, ← mul_div_assoc,
        ← Real.mul_rpow hc (Real.rpow_nonneg ht0.le r)]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (bound t ht) hq0.le) ht0.le
    have hi' : IntegrableOn f s := by
      apply Integrable.mono' hg hf.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hs] with t ht
      have ht0 := pos t ht
      have hkt := hk t ht0
      rw [Real.norm_of_nonneg (show 0 ≤ f t by unfold f; positivity)]
      exact le t ht
    refine ⟨hi', ?_⟩
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi' hg hs le
  have h₁ : -1 < ε * q - 1 := by linarith
  have h₂ : -(θ - ε) * q - 1 < -1 := by linarith
  obtain ⟨i₁, b₁⟩ := compare (Set.Ioc 0 1) measurableSet_Ioc (fun _ h => h.1) M ε hM
    (by
      intro t ht
      refine (mul_le_mul_of_nonneg_left (hsmall t ht.1) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add ht.1, show -(θ - ε) + θ = ε by ring])
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) h₁).1
  obtain ⟨i₂, b₂⟩ := compare (Set.Ioi 1) measurableSet_Ioi
    (fun _ h => lt_trans zero_lt_one h) A (-(θ - ε)) hA
    (by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left (hlarge t ht0) (Real.rpow_nonneg ht0.le _))
    (integrableOn_Ioi_rpow_of_lt h₂ zero_lt_one)
  rw [← intervalIntegral.integral_of_le (f := fun t : ℝ => t ^ (ε * q - 1)) zero_le_one, integral_rpow (Or.inl h₁),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, ← mul_div_assoc, mul_one] at b₁
  rw [integral_Ioi_rpow_of_lt h₂ zero_lt_one, sub_add_cancel, Real.one_rpow,
    neg_mul, neg_div_neg_eq, ← mul_div_assoc, mul_one] at b₂
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨i₁.union i₂, ?_⟩
  have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_gt h'
  rw [setIntegral_union hd measurableSet_Ioi i₁ i₂]
  exact add_le_add b₁ b₂
