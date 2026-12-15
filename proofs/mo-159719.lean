import OMAStatements.S_mo_159719
import Mathlib

open Complex Filter Set MeasureTheory Topology

namespace OMA.P_mo_159719

/-- Integrand of the complex-rate Gamma integral. -/
noncomputable def lapF (a w : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (a - 1) * cexp (-(w * u))

lemma norm_lapF (a w : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖lapF a w u‖ = u ^ (a.re - 1) * Real.exp (-(w.re * u)) := by
  unfold lapF
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
  simp [sub_re]

lemma integrableOn_bound {r c : ℝ} (hr : -1 < r) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => u ^ r * Real.exp (-(c * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow hr zero_lt_one hc
  simpa [Real.rpow_one, neg_mul] using this

lemma aesm_lapF (a w : ℂ) : AEStronglyMeasurable (lapF a w) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro u hu
  apply ContinuousAt.continuousWithinAt
  unfold lapF
  apply ContinuousAt.mul
  · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hu)).comp
      continuous_ofReal.continuousAt
  · fun_prop

lemma integrableOn_lapF {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) :
    IntegrableOn (lapF a w) (Ioi 0) := by
  have hb := integrableOn_bound (r := a.re - 1) (by linarith) hw
  refine Integrable.mono' hb (aesm_lapF a w) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ (fun u hu => (norm_lapF a w hu).le)

lemma hasDerivAt_lap {a : ℂ} (ha : 0 < a.re) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasDerivAt (fun w => ∫ u in Ioi (0:ℝ), lapF a w u)
      (∫ u in Ioi (0:ℝ), -(u:ℂ) * lapF a w₀ u) w₀ := by
  set c := w₀.re / 2 with hc
  have hc0 : 0 < c := by positivity
  have hball : Metric.ball w₀ c ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hc0
  have hre : ∀ w ∈ Metric.ball w₀ c, c < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := abs_re_le_norm (w - w₀)
    rw [sub_re] at h1
    have h2 := (abs_lt.mp (h1.trans_lt hw)).1
    linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w u => lapF a w u) (F' := fun w u => -(u:ℂ) * lapF a w u)
    (bound := fun u => u ^ a.re * Real.exp (-(c * u))) hball
    (Eventually.of_forall (fun w => aesm_lapF a w)) (integrableOn_lapF ha hw₀)
    ((continuous_ofReal.neg.aestronglyMeasurable).mul (aesm_lapF a w₀)) ?_
    (integrableOn_bound (by linarith) hc0) ?_).2
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun u hu w hw => ?_)
    have hu' : (0:ℝ) < u := hu
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hu'.le, norm_lapF a w hu']
    have e1 : u * (u ^ (a.re - 1) * Real.exp (-(w.re * u)))
        = u ^ a.re * Real.exp (-(w.re * u)) := by
      rw [Real.rpow_sub_one hu'.ne']
      field_simp
    rw [e1]
    gcongr
    exact (hre w hw).le
  · refine ae_of_all _ (fun u w _ => ?_)
    show HasDerivAt (fun x => (u:ℂ) ^ (a - 1) * cexp (-(x * u))) _ w
    have h0 : HasDerivAt (fun x : ℂ => x * (u:ℂ)) (u:ℂ) w := hasDerivAt_mul_const (u:ℂ)
    have h := (h0.neg.cexp).const_mul ((u:ℂ) ^ (a - 1))
    refine h.congr_deriv ?_
    simp only [lapF, Pi.neg_apply]
    ring

lemma laplace {a : ℂ} (ha : 0 < a.re) {w : ℂ} (hw : 0 < w.re) :
    ∫ u in Ioi (0:ℝ), lapF a w u = w ^ (-a) * Gamma a := by
  let U : Set ℂ := {c | 0 < c.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun w => ∫ u in Ioi (0:ℝ), lapF a w u) U := by
    intro w₀ hw₀
    exact (hasDerivAt_lap ha hw₀).differentiableAt.differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun w : ℂ => w ^ (-a) * Gamma a) U := by
    intro w₀ hw₀
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul_const
    exact differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hw₀)
  have hreal : ∀ r : ℝ, 0 < r →
      (∫ u in Ioi (0:ℝ), lapF a (r:ℂ) u) = (r:ℂ) ^ (-a) * Gamma a := by
    intro r hr
    have := integral_cpow_mul_exp_neg_mul_Ioi ha hr
    simp only [lapF]
    rw [this, one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
      cpow_neg]
  have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (1:ℝ) + 1 / ((n:ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add h1
      rw [add_zero] at h2
      have h3 := (continuous_ofReal.tendsto (1:ℝ)).comp h2
      rw [ofReal_one] at h3
      exact h3
    · refine Eventually.of_forall (fun n => ?_)
      simp only [mem_compl_iff, mem_singleton_iff]
      rw [← ofReal_one, ofReal_inj]
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      intro h
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1:ℂ), (fun w => ∫ u in Ioi (0:ℝ), lapF a w u) z =
      (fun w : ℂ => w ^ (-a) * Gamma a) z :=
    ht.frequently (Frequently.of_forall (fun n => hreal _ (by positivity)))
  exact (hdiff.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hUo)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ) ∈ U by simp [U]) hfreq hw

/-- If `‖1 - w‖ ≤ 1` then `‖1 - t w‖ ^ 2 ≤ 1 - 2 t (1 - t) re w`. -/
lemma norm_sq_le {w : ℂ} (hw1 : ‖1 - w‖ ≤ 1) (t : ℝ) :
    ‖1 - (t:ℂ) * w‖ ^ 2 ≤ 1 - 2 * t * (1 - t) * w.re := by
  have h1 : ‖1 - w‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (1 - w)
    nlinarith
  rw [Complex.sq_norm, normSq_apply] at h1 ⊢
  simp only [sub_re, one_re, sub_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im] at h1 ⊢
  nlinarith [sq_nonneg t]

lemma norm_pow_le {w : ℂ} (hw1 : ‖1 - w‖ ≤ 1) {t : ℝ} (n : ℕ) :
    ‖(1 - (t:ℂ) * w) ^ n‖ ≤ Real.exp (-(n * (t * (1 - t) * w.re))) := by
  rw [norm_pow]
  have hb : ‖1 - (t:ℂ) * w‖ ≤ Real.exp (-(t * (1 - t) * w.re)) := by
    have h1 := norm_sq_le hw1 t
    have h2 : 1 - 2 * t * (1 - t) * w.re ≤ Real.exp (-(t * (1 - t) * w.re)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (↑(2:ℕ) * -(t * (1 - t) * w.re))
      push_cast at this ⊢
      linarith
    have h3 := h1.trans h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h3
  calc ‖1 - (t:ℂ) * w‖ ^ n ≤ Real.exp (-(t * (1 - t) * w.re)) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) hb n
    _ = Real.exp (-(n * (t * (1 - t) * w.re))) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-! ## Part b: the Beta integral representation -/

lemma cpow_add_nat_of_re_pos {y : ℂ} (hy : 0 < y.re) (x : ℂ) (k : ℕ) :
    x ^ (y + (k:ℂ)) = x ^ y * x ^ k := by
  by_cases hx : x = 0
  · subst hx
    have hy0 : y ≠ 0 := by
      intro h; rw [h] at hy; simp at hy
    have hyk : y + (k:ℂ) ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      simp at h1
      linarith
    rw [zero_cpow hyk, zero_cpow hy0, zero_mul]
  · rw [cpow_add _ _ hx, cpow_natCast]

/-- The integrand of `J`. -/
noncomputable def Fi (s : ℝ) (n : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ) ^ ((s:ℂ) - 1) * (1 - (t:ℂ)) ^ (s:ℂ) * (1 - (t:ℂ) * w) ^ n

/-- `J s n w = ∫₀¹ t^(s-1) (1-t)^s (1 - t w)^n dt`. -/
noncomputable def J (s : ℝ) (n : ℕ) (w : ℂ) : ℂ := ∫ t in (0:ℝ)..1, Fi s n w t

/-- The Beta values `B(s+k, s+n-k+1)`. -/
noncomputable def Bk (s : ℝ) (n k : ℕ) : ℂ := betaIntegral ((s:ℂ) + k) ((s:ℂ) + n - k + 1)

lemma intInt_Fi {s : ℝ} (hs : 0 < s) (n : ℕ) (w : ℂ) :
    IntervalIntegrable (Fi s n w) volume 0 1 := by
  have hB := betaIntegral_convergent (u := (s:ℂ)) (v := (s:ℂ) + 1) (by simpa using hs)
    (by simp; linarith)
  simp only [add_sub_cancel_right] at hB
  exact hB.mul_continuousOn (by fun_prop)

lemma J_expand {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    J s n (1 - z) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * z ^ k * Bk s n k := by
  have hpt : ∀ t : ℝ, t ∈ Ioc (0:ℝ) 1 → Fi s n (1 - z) t
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * z ^ k *
          ((t:ℂ) ^ ((s:ℂ) + k - 1) * (1 - (t:ℂ)) ^ ((s:ℂ) + n - k + 1 - 1)) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    unfold Fi
    rw [show (1 - (t:ℂ) * (1 - z)) = (t:ℂ) * z + (1 - t) by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : (t:ℂ) ^ ((s:ℂ) + k - 1) = (t:ℂ) ^ ((s:ℂ) - 1) * (t:ℂ) ^ k := by
      rw [show (s:ℂ) + k - 1 = ((s:ℂ) - 1) + (k:ℂ) by ring, cpow_add _ _ ht0, cpow_natCast]
    have e2 : (1 - (t:ℂ)) ^ ((s:ℂ) + n - k + 1 - 1)
        = (1 - (t:ℂ)) ^ (s:ℂ) * (1 - (t:ℂ)) ^ (n - k) := by
      rw [show (s:ℂ) + n - k + 1 - 1 = (s:ℂ) + ((n - k : ℕ) : ℂ) by
        push_cast [Nat.cast_sub hk]; ring]
      exact cpow_add_nat_of_re_pos (by simpa using hs) _ _
    rw [e1, e2, mul_pow]
    ring
  unfold J
  rw [intervalIntegral.integral_congr_ae (g := fun t => ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * z ^ k *
        ((t:ℂ) ^ ((s:ℂ) + k - 1) * (1 - (t:ℂ)) ^ ((s:ℂ) + n - k + 1 - 1))) ?_]
  · rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [intervalIntegral.integral_const_mul]
      rfl
    · intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkr : (k:ℝ) ≤ n := by exact_mod_cast hk'
      refine (betaIntegral_convergent (u := (s:ℂ) + k) (v := (s:ℂ) + n - k + 1) ?_ ?_).const_mul _
      · simp; positivity
      · simp; linarith
  · refine ae_of_all _ (fun t ht => hpt t ?_)
    rwa [uIoc_of_le zero_le_one] at ht

lemma J_one {s : ℝ} (hs : 0 < s) (n : ℕ) : J s n 1 = Bk s n 0 := by
  have h := J_expand hs n 0
  rw [sub_zero, Finset.sum_range_succ'] at h
  simpa using h

lemma pochhammerC_succ (a : ℂ) (k : ℕ) :
    OMA.S_mo_159719.pochhammerC a (k + 1) = OMA.S_mo_159719.pochhammerC a k * (a + k) := by
  simp [OMA.S_mo_159719.pochhammerC, Finset.prod_range_succ]

lemma Bk_rec {s : ℝ} (hs : 0 < s) {n k : ℕ} (hkn : k < n) :
    ((s:ℂ) + k) * Bk s n k = ((s:ℂ) + n - k) * Bk s n (k + 1) := by
  have hkr : (k:ℝ) < n := by exact_mod_cast hkn
  have h := betaIntegral_recurrence (u := (s:ℂ) + k) (v := (s:ℂ) + n - k)
    (by simp; positivity) (by simp; linarith)
  unfold Bk
  convert h using 3 <;> push_cast <;> ring

lemma coef_identity {s : ℝ} (hs : 0 < s) (n : ℕ) : ∀ k, k ≤ n →
    (n.choose k : ℂ) * Bk s n k *
      (OMA.S_mo_159719.pochhammerC (-(n:ℂ) - (s:ℂ)) k * (k.factorial : ℂ))
    = OMA.S_mo_159719.pochhammerC (s:ℂ) k * OMA.S_mo_159719.pochhammerC (-(n:ℂ)) k *
      Bk s n 0 := by
  intro k
  induction k with
  | zero => intro _; simp [OMA.S_mo_159719.pochhammerC]
  | succ k ih =>
    intro hk
    have hkn : k < n := hk
    have IH := ih hkn.le
    have hrec := Bk_rec hs hkn
    have hch : ((n.choose (k+1) : ℕ) : ℂ) * ((k:ℂ) + 1) = (n.choose k : ℂ) * ((n:ℂ) - k) := by
      have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq n k)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn.le] at h
      exact h
    simp only [pochhammerC_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (Bk s n (k+1) * OMA.S_mo_159719.pochhammerC (-(n:ℂ) - (s:ℂ)) k *
        (k.factorial : ℂ) * (-(n:ℂ) - s + k)) * hch
      + (((n:ℂ) - k) * OMA.S_mo_159719.pochhammerC (-(n:ℂ) - (s:ℂ)) k * (k.factorial : ℂ) *
        (n.choose k : ℂ)) * hrec
      - (((s:ℂ) + k) * ((n:ℂ) - k)) * IH

lemma pochhammer_den_ne_zero {s : ℝ} (hs : 0 < s) {n k : ℕ} (hk : k ≤ n) :
    OMA.S_mo_159719.pochhammerC (-(n:ℂ) - (s:ℂ)) k * (k.factorial : ℂ) ≠ 0 := by
  refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  unfold OMA.S_mo_159719.pochhammerC
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
  have hjk : j < k := Finset.mem_range.mp hj
  have hjn : (j:ℝ) ≤ n := by exact_mod_cast (hjk.le.trans hk)
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

lemma hypF_mul {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    OMA.S_mo_159719.hypF s n z * J s n 1 = J s n (1 - z) := by
  rw [J_one hs, J_expand hs, OMA.S_mo_159719.hypF, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hD := pochhammer_den_ne_zero hs hk
  have h := coef_identity hs n k hk
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hD]
  linear_combination (-(z ^ k)) * h

/-! ## Part c: asymptotics of `J` -/

lemma norm_Fi {s : ℝ} (hs : 0 < s) (n : ℕ) (w : ℂ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖Fi s n w t‖ = t ^ (s - 1) * (1 - t) ^ s * ‖(1 - (t:ℂ) * w) ^ n‖ := by
  unfold Fi
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
  rw [show (1 - (t:ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring]
  rw [norm_cpow_eq_rpow_re_of_nonneg (by linarith) (by simp; exact hs.ne')]
  simp

lemma measurable_Fi (s : ℝ) (n : ℕ) (w : ℂ) : Measurable (Fi s n w) := by
  unfold Fi
  fun_prop

/-- The rescaled integrand on `(0, n/2]`. -/
noncomputable def gA (s : ℝ) (n : ℕ) (w : ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 ((n:ℝ) / 2)) (fun u => (n:ℂ) ^ ((s:ℂ) - 1) * Fi s n w (u / n))

lemma partA {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖1 - w‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℂ) ^ (s:ℂ) * ∫ t in (0:ℝ)..(1/2), Fi s n w t) atTop
      (𝓝 (w ^ (-(s:ℂ)) * Gamma s)) := by
  rw [← laplace (a := (s:ℂ)) (by simpa using hs) hw]
  have hrw : ∀ᶠ n : ℕ in atTop, (∫ u in Ioi (0:ℝ), gA s n w u)
      = (n:ℂ) ^ (s:ℂ) * ∫ t in (0:ℝ)..(1/2), Fi s n w t := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn0
    have h1 : (∫ u in (0:ℝ)..((n:ℝ)/2), Fi s n w (u / n))
        = (n:ℝ) • ∫ t in (0:ℝ)..(1/2), Fi s n w t := by
      rw [intervalIntegral.integral_comp_div _ hn0, zero_div,
        show (n:ℝ) / 2 / n = 1 / 2 by field_simp]
    have hns : (n:ℂ) ^ (s:ℂ) = (n:ℂ) ^ ((s:ℂ) - 1) * (n:ℂ) := by
      conv_lhs => rw [show (s:ℂ) = (s:ℂ) - 1 + 1 by ring]
      rw [cpow_add _ _ hnC, cpow_one]
    symm
    calc (n:ℂ) ^ (s:ℂ) * ∫ t in (0:ℝ)..(1/2), Fi s n w t
        = (n:ℂ) ^ ((s:ℂ) - 1) * ((n:ℝ) • ∫ t in (0:ℝ)..(1/2), Fi s n w t) := by
          rw [hns, real_smul, ofReal_natCast]; ring
      _ = (n:ℂ) ^ ((s:ℂ) - 1) * ∫ u in (0:ℝ)..((n:ℝ)/2), Fi s n w (u / n) := by rw [h1]
      _ = ∫ u in (0:ℝ)..((n:ℝ)/2), (n:ℂ) ^ ((s:ℂ) - 1) * Fi s n w (u / n) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ u in Ioi (0:ℝ), gA s n w u := by
          unfold gA
          rw [MeasureTheory.integral_indicator measurableSet_Ioc,
            intervalIntegral.integral_of_le (by positivity),
            Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  refine Tendsto.congr' hrw ?_
  refine tendsto_integral_of_dominated_convergence
    (fun u => u ^ (s - 1) * Real.exp (-((w.re / 2) * u))) ?_
    (integrableOn_bound (by linarith) (by positivity)) ?_ ?_
  · intro n
    exact (((measurable_Fi s n w).comp (measurable_id.div_const _)).const_mul
      _).aestronglyMeasurable.indicator measurableSet_Ioc
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun u hu => ?_)
    have hu' : (0:ℝ) < u := hu
    unfold gA
    by_cases hmem : u ∈ Ioc 0 ((n:ℝ) / 2)
    · rw [indicator_of_mem hmem]
      have hnpos : (0:ℝ) < n := by linarith [hmem.2]
      have hn1 : 0 < n := by exact_mod_cast hnpos
      have ht0 : 0 < u / n := by positivity
      have ht1 : u / n ≤ 1 / 2 := by rw [div_le_iff₀ hnpos]; linarith [hmem.2]
      rw [norm_mul, norm_natCast_cpow_of_pos hn1, norm_Fi hs n w ht0 (by linarith)]
      simp only [sub_re, ofReal_re, one_re]
      have e1 : (n:ℝ) ^ (s - 1) * (u / n) ^ (s - 1) = u ^ (s - 1) := by
        rw [← Real.mul_rpow hnpos.le ht0.le, mul_div_cancel₀ _ hnpos.ne']
      have e2 : (1 - u / n) ^ s ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hs.le
      have e3 : ‖(1 - ((u / n : ℝ) : ℂ) * w) ^ n‖ ≤ Real.exp (-((w.re / 2) * u)) := by
        refine (norm_pow_le hw1 n).trans (Real.exp_le_exp.mpr ?_)
        have hnu : (n:ℝ) * (u / n) = u := by field_simp
        have : (w.re / 2) * u ≤ n * (u / n * (1 - u / n) * w.re) := by
          have : (n:ℝ) * (u / n * (1 - u / n) * w.re) = u * (1 - u / n) * w.re := by
            rw [show (n:ℝ) * (u / n * (1 - u / n) * w.re) = ((n:ℝ) * (u / n)) * (1 - u / n) * w.re
              by ring, hnu]
          rw [this]
          nlinarith [mul_pos hu' hw]
        linarith
      calc (n:ℝ) ^ (s - 1) * ((u / n) ^ (s - 1) * (1 - u / n) ^ s *
            ‖(1 - ((u / n : ℝ) : ℂ) * w) ^ n‖)
          = ((n:ℝ) ^ (s - 1) * (u / n) ^ (s - 1)) * ((1 - u / n) ^ s *
            ‖(1 - ((u / n : ℝ) : ℂ) * w) ^ n‖) := by ring
        _ ≤ u ^ (s - 1) * (1 * Real.exp (-((w.re / 2) * u))) := by
            rw [e1]
            gcongr
        _ = u ^ (s - 1) * Real.exp (-((w.re / 2) * u)) := by ring
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hu'.le _) (Real.exp_pos _).le
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun u hu => ?_)
    have hu' : (0:ℝ) < u := hu
    have hev : ∀ᶠ n : ℕ in atTop, (u:ℂ) ^ ((s:ℂ) - 1) * (1 - ((u / n : ℝ) : ℂ)) ^ (s:ℂ) *
        (1 + (-(w * u)) / n) ^ n = gA s n w u := by
      filter_upwards [eventually_ge_atTop ⌈2 * u⌉₊, eventually_ge_atTop 1] with n hn hn1
      have hn' : 2 * u ≤ n := Nat.ceil_le.mp hn
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
      unfold gA
      rw [indicator_of_mem (show u ∈ Ioc 0 ((n:ℝ) / 2) from ⟨hu', by linarith⟩)]
      unfold Fi
      have e1 : (n:ℂ) ^ ((s:ℂ) - 1) * ((u / n : ℝ) : ℂ) ^ ((s:ℂ) - 1) = (u:ℂ) ^ ((s:ℂ) - 1) := by
        rw [← ofReal_natCast, ← mul_cpow_ofReal_nonneg hnpos.le (by positivity), ← ofReal_mul,
          mul_div_cancel₀ _ hnpos.ne']
      have e2 : (1 - ((u / n : ℝ) : ℂ) * w) = 1 + (-(w * u)) / n := by push_cast; ring
      rw [e2, ← e1]
      ring
    refine Tendsto.congr' hev ?_
    have hlim1 : Tendsto (fun n : ℕ => (1 - ((u / n : ℝ) : ℂ)) ^ (s:ℂ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 - ((u / n : ℝ) : ℂ))) atTop (𝓝 1) := by
        have h3 := (continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat u)
        have h2 := (tendsto_const_nhds (x := (1:ℂ))).sub h3
        rw [ofReal_zero, sub_zero] at h2
        exact h2
      have hc := ((continuousAt_cpow_const (b := (s:ℂ))
        (by simp : (1:ℂ) ∈ slitPlane)).tendsto).comp h0
      rw [one_cpow] at hc
      exact hc
    have hlim2 := tendsto_one_add_div_pow_exp (-(w * u))
    have h := ((tendsto_const_nhds (x := (u:ℂ) ^ ((s:ℂ) - 1))).mul hlim1).mul hlim2
    rw [show lapF (s:ℂ) w u = (u:ℂ) ^ ((s:ℂ) - 1) * 1 * cexp (-(w * u)) by simp [lapF]]
    exact h

lemma partB {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖1 - w‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℂ) ^ (s:ℂ) * ∫ t in (1/2:ℝ)..1, Fi s n w t) atTop (𝓝 0) := by
  set c := w.re with hc
  set K := 2 * ((2 / c) ^ (s + 1) * Real.Gamma (s + 1)) with hK
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖(n:ℂ) ^ (s:ℂ) * ∫ t in (1/2:ℝ)..1, Fi s n w t‖ ≤ K / n := by
    intro n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    set a := (n:ℝ) * c / 2 with ha
    have hapos : 0 < a := by positivity
    have h1 : ‖∫ t in (1/2:ℝ)..1, Fi s n w t‖
        ≤ ∫ t in (1/2:ℝ)..1, 2 * ((1 - t) ^ s * Real.exp (-(a * (1 - t)))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ ?_
      · refine ae_of_all _ (fun t ht => ?_)
        obtain ⟨ht1, ht2⟩ := ht
        have ht0 : 0 < t := by linarith
        rw [norm_Fi hs n w ht0 ht2]
        have hA : t ^ (s - 1) ≤ 2 := by
          rw [Real.rpow_sub_one ht0.ne']
          have : t ^ s ≤ 1 := Real.rpow_le_one ht0.le ht2 hs.le
          rw [div_le_iff₀ ht0]; linarith
        have hB : ‖(1 - (t:ℂ) * w) ^ n‖ ≤ Real.exp (-(a * (1 - t))) := by
          refine (norm_pow_le hw1 n).trans (Real.exp_le_exp.mpr ?_)
          have h1t : 0 ≤ 1 - t := by linarith
          have hnc : 0 ≤ (n:ℝ) * c := by positivity
          rw [ha]
          nlinarith [mul_nonneg hnc h1t]
        calc t ^ (s - 1) * (1 - t) ^ s * ‖(1 - (t:ℂ) * w) ^ n‖
            ≤ 2 * (1 - t) ^ s * Real.exp (-(a * (1 - t))) := by
              gcongr
          _ = 2 * ((1 - t) ^ s * Real.exp (-(a * (1 - t)))) := by ring
      · apply Continuous.intervalIntegrable
        have : Continuous (fun t : ℝ => (1 - t) ^ s) :=
          (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hs.le)
        fun_prop
    have h2 : ∫ t in (1/2:ℝ)..1, 2 * ((1 - t) ^ s * Real.exp (-(a * (1 - t))))
        = ∫ x in (0:ℝ)..(1/2), 2 * (x ^ s * Real.exp (-(a * x))) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun x => 2 * (x ^ s * Real.exp (-(a * x)))) (1:ℝ) (a := (1/2:ℝ)) (b := 1)
      rw [show (1:ℝ) - 1 = 0 by norm_num, show (1:ℝ) - 1/2 = 1/2 by norm_num] at h
      exact h
    have h3 : ∫ x in (0:ℝ)..(1/2), 2 * (x ^ s * Real.exp (-(a * x)))
        ≤ 2 * ((1 / a) ^ (s + 1) * Real.Gamma (s + 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := a) (by linarith) hapos
      rw [add_sub_cancel_right] at hG
      rw [← hG]
      refine setIntegral_mono_set (integrableOn_bound (by linarith) hapos) ?_
        Ioc_subset_Ioi_self.eventuallyLE
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ (fun x hx => mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
        (Real.exp_pos _).le)
    have h4 : ‖∫ t in (1/2:ℝ)..1, Fi s n w t‖ ≤ 2 * ((1 / a) ^ (s + 1) * Real.Gamma (s + 1)) :=
      h1.trans (h2 ▸ h3)
    rw [norm_mul, norm_natCast_cpow_of_pos hn, ofReal_re]
    calc (n:ℝ) ^ s * ‖∫ t in (1/2:ℝ)..1, Fi s n w t‖
        ≤ (n:ℝ) ^ s * (2 * ((1 / a) ^ (s + 1) * Real.Gamma (s + 1))) := by gcongr
      _ = K / n := by
          have e1 : (1 / a) ^ (s + 1) = (2 / c) ^ (s + 1) / (n:ℝ) ^ (s + 1) := by
            rw [ha, show 1 / ((n:ℝ) * c / 2) = (2 / c) / n by field_simp,
              Real.div_rpow (by positivity) (by positivity)]
          rw [e1, hK, Real.rpow_add_one hnpos.ne']
          have : (n:ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hnpos s).ne'
          field_simp
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

lemma asymp {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖1 - w‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℂ) ^ (s:ℂ) * J s n w) atTop (𝓝 (w ^ (-(s:ℂ)) * Gamma s)) := by
  have hsplit : ∀ n : ℕ, J s n w
      = (∫ t in (0:ℝ)..(1/2), Fi s n w t) + ∫ t in (1/2:ℝ)..1, Fi s n w t := by
    intro n
    have hI := intInt_Fi hs n w
    have hm : (1/2:ℝ) ∈ uIcc (0:ℝ) 1 := mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
    unfold J
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc hm))
      (hI.mono_set (uIcc_subset_uIcc hm right_mem_uIcc))).symm
  simp_rw [hsplit, mul_add]
  simpa using (partA hs hw hw1).add (partB hs hw hw1)

end OMA.P_mo_159719

open OMA.P_mo_159719 in
theorem OMA.solution : type_of% @OMA.S_mo_159719.main := by
  intro s hs θ hθ
  set z := Complex.exp (Complex.I * (θ:ℂ)) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hwre : 0 < (1 - z).re := by
    rw [sub_re, one_re, sub_pos]
    by_contra hcon
    have hcon' := not_lt.mp hcon
    have hsq : z.re * z.re + z.im * z.im = 1 := by
      have h := congrArg (· ^ 2) hz1
      simp only [one_pow] at h
      rw [Complex.sq_norm, normSq_apply] at h
      exact h
    have hre1 : z.re = 1 := by nlinarith [mul_self_nonneg z.im]
    have him0 : z.im = 0 := by
      have : z.im * z.im = 0 := by rw [hre1] at hsq; linarith
      exact mul_self_eq_zero.mp this
    exact hθ (Complex.ext (by simp [hre1]) (by simp [him0]))
  have hw1 : ‖1 - (1 - z)‖ ≤ 1 := by rw [sub_sub_cancel]; exact hz1.le
  have hlim : Tendsto (fun n => OMA.S_mo_159719.hypF s n z) atTop (𝓝 ((1 - z) ^ (-(s:ℂ)))) := by
    have hA := asymp hs hwre hw1
    have hB := asymp hs (w := 1) (by simp) (by simp)
    rw [one_cpow, one_mul] at hB
    have hG : Gamma (s:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hs)
    have hdiv := hA.div hB hG
    rw [mul_div_assoc, div_self hG, mul_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hB.eventually_ne hG, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    have hn0 : (n:ℂ) ^ (s:ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or]
      left; exact_mod_cast hnpos.ne'
    have hJ1 : J s n 1 ≠ 0 := by intro h; apply hn; rw [h, mul_zero]
    have h1 := hypF_mul hs n z
    show (n:ℂ) ^ (s:ℂ) * J s n (1 - z) / ((n:ℂ) ^ (s:ℂ) * J s n 1) = OMA.S_mo_159719.hypF s n z
    rw [mul_div_mul_left _ _ hn0, div_eq_iff hJ1, h1]
  refine ⟨hlim, ?_⟩
  have hnorm : ‖(1 - z) ^ (-(s:ℂ))‖ = (2 * |Real.sin (θ / 2)|) ^ (-s) := by
    rw [show -(s:ℂ) = ((-s:ℝ):ℂ) by push_cast; ring, Complex.norm_cpow_real, norm_sub_rev, hz,
      norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  rw [← hnorm]
  exact hlim.norm
