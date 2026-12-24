import OMAStatements.S_mo_290554
import Mathlib

open MeasureTheory

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  intro n Ω hb
  obtain ⟨R, hR, hball⟩ := hb.subset_closedBall_lt 0 0
  refine ⟨2 * R, by positivity, ?_⟩
  intro u hu hs
  have hc : HasCompactSupport u :=
    (isCompact_closedBall (0 : (Fin (n + 1) → ℝ)) R).of_isClosed_subset (isClosed_tsupport u)
      (hs.trans hball)
  have hz : ∀ x, x ∉ Ω → u x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
  have hd : ∀ x, x ∉ Ω → fderiv ℝ u x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hx (hs (tsupport_fderiv_subset ℝ h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => (u x) ^ 2) (fun x hx => by simp [hz x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => ‖fderiv ℝ u x‖ ^ 2) (fun x hx => by simp [hd x hx])]
  let v : (Fin (n + 1) → ℝ) := fun _ => 1
  let g : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let f : (Fin (n + 1) → ℝ) → ℝ := fun x => u x * u x
  have hf : ContDiff ℝ 1 f := hu.mul hu
  have hfc : HasCompactSupport f := hc.mul_right (f' := u)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hj : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
    have H : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) := (hu.continuous_fderiv one_ne_zero).norm.pow 2
    apply H.integrable_of_hasCompactSupport
    exact (hc.fderiv ℝ).comp_left (g := fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have hk : Integrable (fun x => fderiv ℝ f x v * g x) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul g.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply ℝ v).mul_right (f' := ⇑g))
  have hg (x : (Fin (n + 1) → ℝ)) : fderiv ℝ g x v = 1 := by rw [g.hasFDerivAt.fderiv]; rfl
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := ⇑g) (v := v) hk (by simpa only [hg, mul_one] using hi)
    ((hf.continuous.mul g.continuous).integrable_of_hasCompactSupport
      (hfc.mul_right (f' := ⇑g)))
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => g.differentiableAt)
  simp only [hg, mul_one] at he
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [v])
  have hp (x : (Fin (n + 1) → ℝ)) :
      -(fderiv ℝ f x v * g x) ≤ (f x + (2 * R) ^ 2 * ‖fderiv ℝ u x‖ ^ 2) / 2 := by
    have du := hu.differentiable one_ne_zero x
    dsimp [f]
    rw [fderiv_fun_mul du du]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Ω
    · have h1 : ‖g x‖ ≤ R := (norm_le_pi_norm x 0).trans (by
        simpa [Metric.mem_closedBall] using hball hx)
      have h2 := (fderiv ℝ u x).le_opNorm v
      have h3 : |fderiv ℝ u x v * g x| ≤ ‖fderiv ℝ u x‖ * R := by
        rw [← Real.norm_eq_abs, norm_mul]
        exact mul_le_mul (h2.trans (mul_le_of_le_one_right (norm_nonneg _) hv)) h1
          (norm_nonneg _) (norm_nonneg _)
      nlinarith [sq_nonneg (u x + 2 * (fderiv ℝ u x v * g x)),
        sq_abs (fderiv ℝ u x v * g x), pow_le_pow_left₀ (abs_nonneg _) h3 2]
    · simp [hz x hx, hd x hx]
  have hm := integral_mono hk.neg ((hi.add (hj.const_mul ((2 * R) ^ 2))).div_const 2) hp
  simp only [Pi.add_apply, Pi.neg_apply, integral_neg, integral_div, integral_add hi (hj.const_mul _),
    integral_const_mul] at hm
  simp only [pow_two, f] at he hm ⊢
  linarith
