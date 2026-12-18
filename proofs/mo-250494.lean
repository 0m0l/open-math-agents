import OMAStatements.S_mo_250494
import Mathlib
open MeasureTheory Set
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_250494.main := by
  have ii : IntegrableOn (id : ℝ → ℝ) (Ioo (-1) 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨id, ⟨ii, fun _ => 1, continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩, ?_, 1/4,
    by norm_num, ?_⟩
  · intro φ hs ht
    have he (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))
    simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hv := hs.differentiable (by simp)
    have eqn := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
      (fun x _ => hasDerivAt_id x) (fun x _ => (hv x).hasDerivAt)
      (continuous_const.intervalIntegrable _ _) ((hs.continuous_deriv (by simp)).intervalIntegrable _ _)
    simpa [he (-1) (by simp), he 1 (by simp)] using eqn
  · simpa using ae_restrict_of_ae (μ := volume) (s := Ioo (-1) 1) (p := fun x : ℝ => x ≠ 0) (by simp [ae_iff])
  · intro h hc hm hi
    have hn (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : h x ≠ 0 := by simpa using hm hx
    have hc0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hint : IntegrableOn (fun x => ‖x - h x‖) (Ioo (-1 : ℝ) 1) := (ii.sub hi).norm
    have key : ∀ a : ℝ, Ioo a (a + 1/2) ⊆ Ioo (-1) 1 → (∀ x ∈ Ioo (-1 : ℝ) 1, x ∈ Ioo a (a + 1/2) →
        (1/2 : ℝ) ≤ ‖x - h x‖) → 1/4 ≤ ∫ x in Ioo (-1 : ℝ) 1, ‖x - h x‖ := by
      intro a hsub hle
      calc
        1/4 = ∫ x in Ioo a (a + 1/2), (1/2 : ℝ) := by norm_num [setIntegral_const, measureReal_def, Real.volume_Ioo]
        _ ≤ ∫ x in Ioo a (a + 1/2), ‖x - h x‖ :=
          setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (hint.mono_set hsub) measurableSet_Ioo fun x hx => hle x (hsub hx) hx
        _ ≤ _ := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (ae_of_all _ hsub)
    rcases (hn 0 hc0).lt_or_gt with h0 | h0
    · refine key (1/2) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun x hx hx' => ?_
      rw [Real.norm_eq_abs]
      have hh : h x < 0 := by
        by_contra! hbad
        obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hc0 hx hc ⟨le_of_lt h0, hbad⟩
        exact hn y hy hy0
      exact le_trans (by linarith [hh, hx'.1]) (le_abs_self _)
    · refine key (-1) (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) fun x hx hx' => ?_
      rw [Real.norm_eq_abs]
      have hh : 0 < h x := by
        by_contra! hbad
        obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hx hc0 hc ⟨hbad, le_of_lt h0⟩
        exact hn y hy hy0
      exact le_trans (by linarith [hh, hx'.2]) (neg_le_abs _)
