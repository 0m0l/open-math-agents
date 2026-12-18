import OMAStatements.S_mo_297172

open MeasureTheory Set Filter Topology OMA.S_mo_297172
open scoped FourierTransform Pointwise
namespace OMA.Volterra

noncomputable abbrev mulC := ContinuousLinearMap.mul ℂ ℂ
noncomputable def cv (f g : ℝ → ℂ) : ℝ → ℂ := convolution f g mulC volume
noncomputable def weight (b : ℝ) (z : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ := f t * Complex.exp (z * ((b : ℂ) - (t : ℂ)))
noncomputable def lap (b : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ t, weight b z f t

def Good (f : ℝ → ℂ) := Continuous f ∧ HasCompactSupport f ∧ ∀ x ≤ 0, f x = 0

lemma Good.int {f : ℝ → ℂ} (hf : Good f) : Integrable f := hf.1.integrable_of_hasCompactSupport hf.2.1

lemma norm_weight {f : ℝ → ℂ} {b R : ℝ} (hs : ∀ t, f t ≠ 0 → |b - t| ≤ R)
    (z : ℂ) (t : ℝ) : ‖weight b z f t‖ ≤ ‖f t‖ * Real.exp (‖z‖ * R) := by
  by_cases ht : f t = 0
  · simp [weight, ht]
  rw [weight, norm_mul, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hs t ht)

lemma int_weight {f : ℝ → ℂ} (hi : Integrable f) (hm : Measurable f)
    {b R : ℝ} (hs : ∀ t, f t ≠ 0 → |b - t| ≤ R) (z : ℂ) : Integrable (weight b z f) := by
  apply Integrable.mono (hi.norm.mul_const (Real.exp (‖z‖ * R)))
  · exact (by unfold weight; fun_prop : Measurable (weight b z f)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by simpa [abs_of_nonneg (by positivity : 0 ≤ ‖f t‖ * Real.exp (‖z‖ * R))] using norm_weight hs z t

lemma diff_lap {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    {b R : ℝ} (hR : 0 ≤ R) (hs : ∀ t, f t ≠ 0 → |b - t| ≤ R) : Differentiable ℂ (lap b f) := by
  intro z
  let G := fun w t => weight b w f t * ((b : ℂ) - (t : ℂ))
  have hnorm (t : ℝ) : ‖(b : ℂ) - (t : ℂ)‖ = |b - t| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hG (t : ℝ) (w : ℂ) : HasDerivAt (fun v => weight b v f t) (G w t) w := by
    simpa [G, weight, mul_assoc] using (((hasDerivAt_id w).mul_const ((b : ℂ) - (t : ℂ))).cexp.const_mul (f t))
  have hB : ∀ᵐ t ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball z 1,
      ‖G w t‖ ≤ ‖f t‖ * (Real.exp ((‖z‖ + 1) * R) * R) := by
    filter_upwards with t w hw
    by_cases ht : f t = 0
    · simp [G, weight, ht]
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h := norm_add_le (w - z) z
      rw [sub_add_cancel] at h
      linarith
    change ‖weight b w f t * ((b : ℂ) - (t : ℂ))‖ ≤ _
    rw [norm_mul, hnorm, ← mul_assoc]
    gcongr
    · exact (norm_weight hs w t).trans (by gcongr)
    · exact hs t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (int_weight hf hm hs w).aestronglyMeasurable) (int_weight hf hm hs z)
    (by dsimp [G, weight]; fun_prop) hB
    (hf.norm.mul_const _) (Eventually.of_forall fun t w _ => hG t w)).2.differentiableAt

lemma weight_cv (b c : ℝ) (z : ℂ) (f g : ℝ → ℂ) :
    cv (weight b z f) (weight c z g) = weight (b+c) z (cv f g) := by
  ext x
  simp only [cv, convolution_mul, weight]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma lap_bound {b : ℝ} {z : ℂ} {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ t, f t ≠ 0 → z.re * (b - t) ≤ 0) : ‖lap b f z‖ ≤ ∫ t, ‖f t‖ := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hf.norm ?_)
  filter_upwards with t
  by_cases ht : f t = 0
  · simp [weight, ht]
  rw [weight, norm_mul, Complex.norm_exp]
  conv_rhs => rw [← mul_one ‖f t‖]
  gcongr
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  simpa [Complex.mul_re] using h t ht

lemma lap_fourier (b : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    lap b f ((2 * Real.pi * ξ : ℝ) * Complex.I) =
      (𝓕 f) ξ * Complex.exp ((2 * Real.pi * ξ : ℝ) * Complex.I * b) := by
  rw [Real.fourier_eq', ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  simp only [weight, smul_eq_mul, Real.inner_apply]
  rw [mul_comm _ (f t), mul_assoc (f t), ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma zero_fourier_of_bdd_lap {b R : ℝ} {f : ℝ → ℂ} (hi : Integrable f) (hm : Measurable f)
    (hR : 0 ≤ R) (hS : ∀ t, f t ≠ 0 → |b-t| ≤ R)
    (hB : ∃ C, ∀ z, ‖lap b f z‖ ≤ C) : 𝓕 f = 0 := by
  obtain ⟨C,hC⟩ := hB
  obtain ⟨c,hc⟩ := (diff_lap hi hm hR hS).exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨z,rfl⟩; exact hC z⟩)
  have hnorm (ξ : ℝ) : ‖(𝓕 f) ξ‖ = ‖c‖ := by
    have he := congrArg norm ((lap_fourier b f ξ).symm.trans (hc _))
    simpa [Complex.norm_exp, norm_mul, Complex.mul_re] using he
  have hlim : Tendsto (fun ξ : ℝ => ‖(𝓕 f) ξ‖) (cocompact ℝ) (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp (Real.zero_at_infty_fourier f)
  have hc0 : ‖c‖ = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := ‖c‖)) (by simpa only [hnorm] using hlim)
  funext ξ
  exact norm_eq_zero.mp ((hnorm ξ).trans hc0)

lemma norm_lap_square {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    {b R : ℝ} (hS : ∀ t, f t ≠ 0 → |b - t| ≤ R)
    (hcv : ∀ t ≤ b+b, cv f f t = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖lap b f z‖ ^ 2 ≤ ∫ t, ‖cv f f t‖ := by
  have hi := int_weight hf hm hS z
  have h := integral_convolution (μ := volume) (ν := volume) mulC hi hi
  change (∫ t, cv (weight b z f) (weight b z f) t) = _ at h
  rw [weight_cv] at h
  change lap (b+b) (cv f f) z = lap b f z * lap b f z at h
  rw [pow_two, ← norm_mul, ← h]
  apply lap_bound (hf.integrable_convolution mulC hf)
  intro t ht
  exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (lt_of_not_ge fun hh => ht (hcv t hh)).le)

lemma half {f : ℝ → ℂ} (hf : Good f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ≤ b+b, cv f f t = 0) : ∀ t ≤ b, f t = 0 := by
  classical
  let g := (Iic b).indicator f
  let k := (Ioi b).indicator f
  have he : f = g + k := by
    funext t
    by_cases ht : t ≤ b <;> simp [g,k,ht,not_lt.mpr, Pi.add_apply, not_le.mp]
  have hi := hf.int
  have hg : Integrable g := hi.indicator measurableSet_Iic
  have hk : Integrable k := hi.indicator measurableSet_Ioi
  have hgm : Measurable g := hf.1.measurable.indicator measurableSet_Iic
  have hkm : Measurable k := hf.1.measurable.indicator measurableSet_Ioi
  have hgs (t : ℝ) (ht : g t ≠ 0) : 0 ≤ t ∧ t ≤ b := by
    constructor
    · by_contra! hh
      exact ht (by simp [g, hf.2.2 t hh.le])
    · by_contra! hh
      exact ht (by simp [g, not_le.mpr hh])
  have hks (t : ℝ) (ht : k t ≠ 0) : b < t := by
    by_contra! hh
    exact ht (by simp [k, not_lt.mpr hh])
  have hgR (t : ℝ) (ht : g t ≠ 0) : |b-t| ≤ b := by
    obtain ⟨h0,h1⟩ := hgs t ht
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  obtain ⟨R,_,hR⟩ := hf.2.1.exists_pos_le_norm
  have hfR (t : ℝ) (ht : f t ≠ 0) : |b-t| ≤ |b| + R := by
    have ht' := lt_of_not_ge fun hR' => ht (hR t hR')
    exact (abs_sub _ _).trans (by rw [Real.norm_eq_abs] at ht'; linarith)
  have hkR (t : ℝ) (ht : k t ≠ 0) : |b-t| ≤ |b| + R := by
    apply hfR t
    intro hh
    exact ht (by simp [k, hh])
  have H := zero_fourier_of_bdd_lap hg hgm hb hgR
    ⟨max (∫ t, ‖g t‖) (max 1 (∫ t, ‖cv f f t‖) + ∫ t, ‖k t‖), fun z => by
      by_cases hz : 0 ≤ z.re
      · have hsquare := norm_lap_square hi hf.1.measurable hfR h hz
        have hh : ‖lap b f z‖ ≤ max 1 (∫ t, ‖cv f f t‖) := by
          by_contra! hh
          have h1 := (le_max_left (1 : ℝ) (∫ t, ‖cv f f t‖)).trans_lt hh
          have h2 := (le_max_right (1 : ℝ) (∫ t, ‖cv f f t‖)).trans_lt hh
          nlinarith
        have hsum : lap b f z = lap b g z + lap b k z := by
          rw [lap, lap, lap, ← integral_add (int_weight hg hgm hgR z) (int_weight hk hkm hkR z)]
          apply integral_congr_ae
          filter_upwards with t
          have ht := congrFun he t
          simp only [Pi.add_apply] at ht
          simp [weight, ht, add_mul]
        have hkb := lap_bound hk fun t ht => mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (hks t ht).le)
        have htri := (norm_sub_le (lap b f z) (lap b k z)).trans (add_le_add hh hkb)
        rw [hsum, add_sub_cancel_right] at htri
        exact htri.trans (le_max_right _ _)
      · exact (lap_bound hg fun t ht => mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (sub_nonneg.mpr (hgs t ht).2)).trans (le_max_left _ _)⟩
  have hz (t : ℝ) (ht : t ∈ Iio b) : f t = 0 := by
    have he : ContinuousAt g t := hf.1.continuousAt.congr (by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact (indicator_of_mem (show x ∈ Iic b from (show x < b from hx).le) f).symm)
    have hfou : Integrable (𝓕 g) := H.symm ▸ integrable_zero _ _ _
    simpa [H, g, (show t < b from ht).le, Real.fourierInv_eq'] using (hg.fourierInv_fourier_eq hfou he).symm
  intro t ht
  have hm : t ∈ closure (Iio b) := by rwa [closure_Iio]
  exact (isClosed_eq hf.1 continuous_const).closure_subset_iff.mpr hz hm

noncomputable def D (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * f x

lemma Good.dmul {f : ℝ → ℂ} (hf : Good f) : Good (D f) := by
  have hfc := hf.1
  refine ⟨by unfold D; fun_prop, hf.2.1.mono ?_, fun x hx => by simp [D, hf.2.2 x hx]⟩
  intro t ht he
  exact ht (by simp [D, he])

lemma cv_zero {f g : ℝ → ℂ} {a b x : ℝ} (hf : ∀ t ≤ a, f t = 0)
    (hg : ∀ t ≤ b, g t = 0) (hx : x ≤ a+b) : cv f g x = 0 := by
  rw [cv, convolution_mul]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_cases ht : t ≤ a
  · simp [hf t ht]
  · simp [hg (x-t) (by linarith)]

lemma hc_cv {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ → 𝕜} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (convolution f g (ContinuousLinearMap.mul 𝕜 𝕜) volume) := by
  have h : IsCompact (tsupport g + tsupport f) := IsCompact.add hg hf
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  exact (support_convolution_subset_swap _).trans (add_subset_add subset_closure subset_closure)

lemma Good.conv {f g : ℝ → ℂ} (hf : Good f) (hg : Good g) : Good (cv f g) :=
  ⟨hf.2.1.continuous_convolution_left mulC hf.1 hg.int.locallyIntegrable,
    hc_cv hf.2.1 hg.2.1, fun x hx => cv_zero hf.2.2 hg.2.2 (by linarith)⟩

lemma cv_exists' {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ → 𝕜} (hf : Integrable f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : ℝ) :
    ConvolutionExistsAt f g x (ContinuousLinearMap.mul 𝕜 𝕜) volume := by
  obtain ⟨C,hC⟩ := hgc.exists_bound_of_continuous hg
  change Integrable (fun t => f t * g (x-t))
  apply Integrable.mono (hf.norm.mul_const C)
  · exact hf.aestronglyMeasurable.mul (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hC (x-t)) (norm_nonneg _)).trans (le_abs_self _)

lemma cv_exists {f g : ℝ → ℂ} (hf : Good f) (hg : Good g) (x : ℝ) :
    ConvolutionExistsAt f g x mulC volume := cv_exists' hf.int hg.1 hg.2.1 x

lemma cv_add {f g k : ℝ → ℂ} (hf : Good f) (hg : Good g) (hk : Good k) :
    cv f (g+k) = cv f g + cv f k := by
  ext x
  exact (cv_exists hf hg x).distrib_add (cv_exists hf hk x)

lemma cv_comm (f g : ℝ → ℂ) : cv f g = cv g f := by
  ext x
  rw [cv, convolution_mul, cv, convolution_mul_swap]
  simp only [mul_comm]

lemma cv_assoc {f g k : ℝ → ℂ} (hf : Good f) (hg : Good g) (hk : Good k) :
    cv (cv f g) k = cv f (cv g k) := by
  ext x
  have hgn : HasCompactSupport (fun x => ‖g x‖) := hg.2.1.mono (by intro t ht h; exact ht (by simp [h]))
  have hkn : HasCompactSupport (fun x => ‖k x‖) := hk.2.1.mono (by intro t ht h; exact ht (by simp [h]))
  apply convolution_assoc (μ := volume) (ν := volume) mulC mulC mulC mulC (fun a b c => by simp [mul_assoc])
  · exact hf.1.aestronglyMeasurable
  · exact hg.1.aestronglyMeasurable
  · exact hk.1.aestronglyMeasurable
  · exact Eventually.of_forall (cv_exists hf hg)
  · exact Eventually.of_forall (cv_exists' hg.int.norm hk.1.norm hkn)
  · exact cv_exists' hf.int.norm (hgn.continuous_convolution_left _ hg.1.norm hk.int.norm.locallyIntegrable) (hc_cv hgn hkn) x

lemma D_cv {f g : ℝ → ℂ} (hf : Good f) (hg : Good g) :
    D (cv f g) = cv (D f) g + cv f (D g) := by
  ext x
  have h1 : Integrable (fun t => D f t * g (x-t)) := (cv_exists hf.dmul hg x).integrable
  have h2 : Integrable (fun t => f t * D g (x-t)) := (cv_exists hf hg.dmul x).integrable
  simp only [D, cv, Pi.add_apply, convolution_mul] at *
  rw [← integral_const_mul, ← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with t
  push_cast
  ring

lemma mul_deriv {f g : ℝ → ℂ} (hf : Good f) (hg : Good g) {T : ℝ} (hT : 0 ≤ T)
    (hz : ∀ x ≤ T, cv f g x = 0) : ∀ x ≤ T, cv f (D g) x = 0 := by
  let A : Set ℝ := Icc 0 1 ∩ {r | ∀ {f g}, Good f → Good g → ∀ {t : ℝ}, 0 ≤ t →
    (∀ x ≤ t, cv f g x = 0) → ∀ x ≤ r*t, cv f (D g) x = 0}
  have hA0 : 0 ∈ A := by
    refine ⟨by norm_num, ?_⟩
    intro f g hf hg t ht hz x hx
    exact (hf.conv hg.dmul).2.2 x (by simpa using hx)
  have hAb : BddAbove A := ⟨1, fun r hr => hr.1.2⟩
  let a := sSup A
  have ha0 : 0 ≤ a := le_csSup hAb hA0
  have ha1 : a ≤ 1 := csSup_le ⟨0,hA0⟩ (fun r hr => hr.1.2)
  have ha : a ∈ A := by
    refine ⟨⟨ha0,ha1⟩, ?_⟩
    intro F G hF hG t ht hFG x hx
    have hh (y : ℝ) (hy : y ∈ Iio (a*t)) : cv F (D G) y = 0 := by
      by_cases ht' : t = 0
      · exact (hF.conv hG.dmul).2.2 y (by simpa [ht'] using (show y < a*t from hy).le)
      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht')
      have hy' : y / t < a := (div_lt_iff₀ htp).2 hy
      obtain ⟨r,hr,hyr⟩ := exists_lt_of_lt_csSup ⟨0,hA0⟩ hy'
      exact hr.2 hF hG ht hFG y ((div_lt_iff₀ htp).1 hyr).le
    exact (isClosed_eq (hF.conv hG.dmul).1 continuous_const).closure_subset_iff.mpr hh (by rwa [closure_Iio])
  have he : (1+a*a)/2 ∈ A := by
    refine ⟨⟨by positivity, by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]⟩, ?_⟩
    intro F G hF hG t ht hFG
    let H := cv F (D G)
    have hH : Good H := hF.conv hG.dmul
    have hD : ∀ x ≤ t, D (cv F G) x = 0 := fun x hx => by simp [D, hFG x hx]
    have h1 : ∀ x ≤ t + a*t, cv H (D (cv F G)) x = 0 :=
      fun x hx => cv_zero (ha.2 hF hG ht hFG) hD (by linarith)
    have h2 : ∀ x ≤ t + a*(a*t), cv (cv F G) (cv (D F) (D G)) x = 0 :=
      fun x hx => cv_zero hFG (ha.2 hF.dmul hG (mul_nonneg ha0 ht) (by
        rw [cv_comm (D F) G]
        exact ha.2 hG hF ht (by simpa only [cv_comm G F] using hFG))) hx
    have hh : cv H (cv (D F) G) = cv (cv F G) (cv (D F) (D G)) := by
      dsimp [H]
      rw [cv_assoc hF hG.dmul (hF.dmul.conv hG), cv_comm (D G) (cv (D F) G),
        cv_assoc hF.dmul hG hG.dmul, cv_comm (D F) (cv G (D G)),
        cv_assoc hG hG.dmul hF.dmul, cv_comm (D G) (D F), ← cv_assoc hF hG (hF.dmul.conv hG.dmul)]
    have hsq : ∀ x ≤ t + a*(a*t), cv H H x = 0 := by
      intro x hx
      have hle : a*(a*t) ≤ a*t := mul_le_of_le_one_left (mul_nonneg ha0 ht) ha1
      have hv := h1 x (by linarith)
      rw [D_cv hF hG, cv_add hH (hF.dmul.conv hG) hH, hh, Pi.add_apply, h2 x hx, zero_add] at hv
      exact hv
    apply half hH (by positivity : 0 ≤ (1+a*a)/2*t)
    intro x hx
    apply hsq
    nlinarith only [hx]
  have hal := le_csSup hAb he
  have ha_eq : a = 1 := by nlinarith [sq_nonneg (a-1)]
  simpa only [ha_eq, one_mul] using ha.2 hf hg hT hz

lemma moments_unique {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 < b)
    (hm : ∀ n : ℕ, (∫ t in 0..b, t^n * f t) = 0) : ∀ t ∈ Icc 0 b, f t = 0 := by
  have hp (p : Polynomial ℝ) : (∫ t in 0..b, p.eval t * f t) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, add_mul]
      rw [intervalIntegral.integral_add (f := fun t => p.eval t * f t) (g := fun t => q.eval t * f t)
        ((p.continuous.mul hf).intervalIntegrable 0 b) ((q.continuous.mul hf).intervalIntegrable 0 b), hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_assoc]
      rw [intervalIntegral.integral_const_mul, hm, mul_zero]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 b) hf.continuousOn
  have H : (∫ t in 0..b, f t * f t) = 0 := by
    apply eq_of_abs_sub_lt_all
    intro ε hε
    let K := max 1 M
    have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 b f hf.continuousOn (ε / 2 / b / K) (by positivity)
    have he : (∫ t in 0..b, f t * f t) = ∫ t in 0..b, (f t - p.eval t) * f t := by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (f := fun t => f t*f t) (g := fun t => p.eval t*f t)
        ((hf.mul hf).intervalIntegrable 0 b) ((p.continuous.mul hf).intervalIntegrable 0 b), hp, sub_zero]
    rw [sub_zero, ← Real.norm_eq_abs, he]
    apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2 / b) ?_) ?_
    · intro t ht
      rw [uIoc_of_le hb.le] at ht
      have hx : t ∈ Icc (0:ℝ) b := ⟨ht.1.le,ht.2⟩
      rw [norm_mul, Real.norm_eq_abs (f t - p.eval t), abs_sub_comm]
      exact (mul_le_mul (hp' t hx).le ((hM t hx).trans (le_max_right _ _)) (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hK.ne')
    · rw [sub_zero, abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
      linarith
  intro t ht
  by_contra hn
  have hp0 : 0 < ∫ t in 0..b, f t*f t :=
    intervalIntegral.integral_pos hb (hf.mul hf).continuousOn (fun t _ => mul_self_nonneg (f t)) ⟨t,ht,mul_self_pos.mpr hn⟩
  linarith

lemma int_cv {f g : ℝ → ℂ} (hf : ∀ t ≤ 0, f t = 0) (hg : ∀ t ≤ 0, g t = 0) {x : ℝ} (hx : 0 ≤ x) :
    cv f g x = ∫ t in 0..x, f t * g (x-t) := by
  rw [cv, convolution_mul, intervalIntegral.integral_of_le hx]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_cases ht' : 0 < t
  · have htx : x < t := lt_of_not_ge (fun h => ht ⟨ht',h⟩)
    simp [hg (x-t) (by linarith)]
  · simp [hf t (le_of_not_gt ht')]

noncomputable def cut (f : ℝ → ℝ) (t : ℝ) : ℂ := (max 0 (min 1 (2-t)) * f t : ℝ)

lemma cut_good {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x ≤ 0, f x = 0) : Good (cut f) := by
  refine ⟨by unfold cut; fun_prop, ?_, fun t ht => by simp [cut, hf0 t ht]⟩
  apply (isCompact_Icc (a := (0:ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra! hc
  rw [mem_Icc, not_and_or] at hc
  rcases hc with h|h
  · exact ht (by simp [cut, hf0 _ (le_of_not_ge h)])
  · have he : min (1:ℝ) (2-t) ≤ 0 := (min_le_right _ _).trans (by linarith [lt_of_not_ge h])
    exact ht (by simp [cut, max_eq_left he])

lemma cut_eq {f : ℝ → ℝ} {t : ℝ} (ht : t ≤ 1) : cut f t = (f t : ℂ) := by
  simp [cut, min_eq_left (by linarith : (1:ℝ) ≤ 2-t)]

lemma titch {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x ≤ 0, f x = 0) (hg0 : ∀ x ≤ 0, g x = 0)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, (∫ t in 0..x, f t * g (x-t)) = 0) :
    ∀ s u : ℝ, 0 ≤ s → 0 ≤ u → s+u ≤ 1 → f s * g u = 0 := by
  let F := cut f
  let G := cut g
  have hF : Good F := cut_good hf hf0
  have hG : Good G := cut_good hg hg0
  have hbase : ∀ x ≤ (1:ℝ), cv G F x = 0 := by
    rw [cv_comm G F]
    intro x hx
    by_cases hx' : 0 ≤ x
    · rw [int_cv hF.2.2 hG.2.2 hx']
      have he : (∫ t in 0..x, F t * G (x-t)) = ∫ t in 0..x, ((f t * g (x-t) : ℝ) : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx'] at ht
        change cut f t * cut g (x-t) = ((f t * g (x-t) : ℝ) : ℂ)
        rw [cut_eq (ht.2.trans hx), cut_eq (show x-t ≤ 1 by linarith [ht.1]), Complex.ofReal_mul]
      rw [he, intervalIntegral.integral_ofReal, hz x ⟨hx',hx⟩, Complex.ofReal_zero]
    · exact cv_zero hF.2.2 hG.2.2 (by linarith [lt_of_not_ge hx'])
  have hp (n : ℕ) : Good (fun t : ℝ => (t : ℂ)^n * F t) ∧
      ∀ x ≤ (1:ℝ), cv G (fun t : ℝ => (t : ℂ)^n * F t) x = 0 := by
    induction n with
    | zero => simpa using And.intro hF hbase
    | succ n ih =>
      have he : (fun t : ℝ => (t : ℂ)^(n+1) * F t) = D (fun t : ℝ => (t : ℂ)^n * F t) := by
        funext t
        change (t : ℂ)^(n+1) * F t = (t : ℂ) * ((t : ℂ)^n * F t)
        rw [pow_succ', mul_assoc]
      rw [he]
      exact ⟨ih.1.dmul, mul_deriv hG ih.1 zero_le_one ih.2⟩
  intro s u hs hub hx
  let x := s+u
  by_cases hx' : 0 < x
  · have hmom (n : ℕ) : (∫ t in 0..x, t^n * (f t * g (x-t))) = 0 := by
      have h := (hp n).2 x hx
      rw [cv_comm G, int_cv (hp n).1.2.2 hG.2.2 hx'.le] at h
      have h2 : (∫ t in 0..x, (↑t : ℂ)^n * F t * G (x-t)) =
          ∫ t in 0..x, ((t^n * (f t * g (x-t)) : ℝ) : ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx'.le] at ht
        change (↑t : ℂ)^n * cut f t * cut g (x-t) = ((t^n * (f t * g (x-t)) : ℝ) : ℂ)
        rw [cut_eq (ht.2.trans hx), cut_eq (show x-t ≤ 1 by linarith [ht.1]), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
      rw [h2, intervalIntegral.integral_ofReal] at h
      exact Complex.ofReal_eq_zero.mp h
    have he := moments_unique (hf.mul (hg.comp (continuous_const.sub continuous_id))) hx' hmom s ⟨hs,le_add_of_nonneg_right hub⟩
    simpa [x, add_sub_cancel_left] using he
  · have hss : s ≤ 0 := by dsimp [x] at hx'; linarith [le_of_not_gt hx']
    simp [hf0 _ hss]

noncomputable def extI (f : IntervalMap) : ContinuousMap ℝ ℝ :=
  letI : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  ContinuousMap.IccExtendCM (a := (0 : ℝ)) (b := 1) f

@[simp] lemma extI_val (f : IntervalMap) (x : unitInterval) : extI f x = f x := by
  simp [extI, ContinuousMap.IccExtendCM, ContinuousMap.projIccCM]

lemma extI_low (f : IntervalMap) {t : ℝ} (ht : t ≤ 0) : extI f t = f 0 := by
  simp [extI, ContinuousMap.IccExtendCM, ContinuousMap.projIccCM, Set.projIcc_of_le_left, ht]

lemma T_val (f : IntervalMap) (x : unitInterval) : T f x = ∫ t in 0..(x : ℝ), extI f t := rfl

lemma T_zero (f : IntervalMap) : T f 0 = 0 := by
  rw [T_val]
  exact intervalIntegral.integral_same

lemma T_cont : Continuous T := by
  apply (show LipschitzWith 1 T from ?_).continuous
  intro f g
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg (f-g))).mpr
  intro x
  change ‖T f x - T g x‖ ≤ ‖f-g‖
  rw [T_val, T_val, ← intervalIntegral.integral_sub ((extI f).continuous.intervalIntegrable 0 x)
    ((extI g).continuous.intervalIntegrable 0 x)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f-g‖) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le x.2.1] at ht
    let y : unitInterval := ⟨t,ht.1.le,ht.2.trans x.2.2⟩
    change ‖extI f (y:ℝ) - extI g (y:ℝ)‖ ≤ ‖f-g‖
    simp only [extI_val]
    exact ContinuousMap.norm_coe_le_norm (f-g) y
  · rw [sub_zero, abs_of_nonneg x.2.1]
    exact mul_le_of_le_one_right (norm_nonneg _) x.2.2

noncomputable def sh (f : IntervalMap) (s : ℝ) : IntervalMap :=
  ⟨fun x => extI f ((x:ℝ)-s), (extI f).continuous.comp (continuous_subtype_val.sub continuous_const)⟩

lemma sh_cont (f : IntervalMap) : Continuous (sh f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : ℝ × unitInterval => ((p.2 : unitInterval) : ℝ) - p.1) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_fst
  exact (extI f).continuous.comp h

lemma interval_zero {f : ℝ → ℝ} {a b : ℝ} (h : ∀ t ∈ uIcc a b, f t = 0) : (∫ t in a..b, f t) = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

lemma prim_deriv (f : IntervalMap) (u : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in 0..u, extI f t) (extI f u) u :=
  intervalIntegral.integral_hasDerivAt_right ((extI f).continuous.intervalIntegrable (μ := volume) 0 u)
    (extI f).continuous.stronglyMeasurable.stronglyMeasurableAtFilter (extI f).continuous.continuousAt

lemma Tglob (f : IntervalMap) (hf : f 0 = 0) {u : ℝ} (hu : u ≤ 1) :
    extI (T f) u = ∫ t in 0..u, extI f t := by
  by_cases h : 0 ≤ u
  · exact extI_val (T f) (⟨u,h,hu⟩ : unitInterval)
  rw [extI_low _ (le_of_not_ge h), T_zero]
  symm
  apply interval_zero
  intro t ht
  rw [uIcc_of_ge (le_of_not_ge h)] at ht
  rw [extI_low f ht.2, hf]

lemma Tglob_deriv (f : IntervalMap) (hf : f 0 = 0) {u : ℝ} (hu : u < 1) :
    HasDerivAt (extI (T f) : ℝ → ℝ) (extI f u) u := by
  apply (prim_deriv f u).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hu] with t ht
  exact Tglob f hf (show t < 1 from ht).le

lemma mom_base (f : IntervalMap) (hf : f 0 = 0) (x : unitInterval) :
    (∫ t in (0 : ℝ)..1, extI f ((x:ℝ)-t)) = T f x := by
  rw [intervalIntegral.integral_comp_sub_left, T_val]
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((extI f).continuous.intervalIntegrable (μ := volume) ((x:ℝ)-1) 0) ((extI f).continuous.intervalIntegrable 0 x)
  have h0 : (∫ t in ((x:ℝ)-1)..0, extI f t) = 0 := by
    apply interval_zero
    intro t ht
    rw [uIcc_of_le (sub_nonpos.mpr x.2.2)] at ht
    rw [extI_low f ht.2, hf]
  rw [h0, zero_add] at h
  simpa using h.symm

lemma mom_rec (f : IntervalMap) (hf : f 0 = 0) (n : ℕ) (x : unitInterval) :
    (∫ t in (0 : ℝ)..1, t^(n+1) * extI f ((x:ℝ)-t)) =
      (n+1 : ℝ) * (∫ t in (0 : ℝ)..1, t^n * extI (T f) ((x:ℝ)-t)) := by
  have h (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t^(n+1) * extI (T f) ((x:ℝ)-t))
        ((n+1 : ℝ)*t^n * extI (T f) ((x:ℝ)-t) - t^(n+1) * extI f ((x:ℝ)-t)) t := by
    have hd := (Tglob_deriv f hf (show (x:ℝ)-t < 1 from by linarith [x.2.2, ht.1])).comp t ((hasDerivAt_id t).const_sub (x:ℝ))
    convert ((hasDerivAt_id t).pow (n+1)).mul hd using 1 <;> first | rfl |
      (simp only [Nat.cast_add, Nat.cast_one, show n+1-1=n by omega, Function.comp_apply, Pi.pow_apply, id_eq, mul_one] <;> ring)
  have hc₁ : Continuous (fun t : ℝ => (n+1 : ℝ)*t^n * extI (T f) ((x:ℝ)-t)) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => t^(n+1) * extI f ((x:ℝ)-t)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0:ℝ)) (b := 1)
    zero_le_one (by fun_prop) h ((hc₁.sub hc₂).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)] at hh
  simp only [one_pow, one_mul, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero] at hh
  rw [extI_low _ (sub_nonpos.mpr x.2.2), T_zero] at hh
  simp_rw [mul_assoc (↑n + (1:ℝ))] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  linarith

noncomputable def mkMom (f : IntervalMap) (n : ℕ) : IntervalMap := ∫ t in (0 : ℝ)..1, t^n • sh f t

lemma mkMom_val (f : IntervalMap) (n : ℕ) (x : unitInterval) :
    mkMom f n x = ∫ t in (0 : ℝ)..1, t^n * extI f ((x:ℝ)-t) := by
  have hc : Continuous (fun t : ℝ => t^n • sh f t) := (continuous_id.pow n).smul (sh_cont f)
  exact ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)).symm

lemma mkMom_mem {S : Submodule ℝ IntervalMap} (hS : ∀ g ∈ S, T g ∈ S)
    (n : ℕ) (f : IntervalMap) (hf : f ∈ S) (hf0 : f 0 = 0) : mkMom f n ∈ S := by
  induction n generalizing f with
  | zero =>
    have he : mkMom f 0 = T f := by ext x; rw [mkMom_val]; simp only [pow_zero, one_mul]; exact mom_base f hf0 x
    exact he.symm ▸ hS _ hf
  | succ n ih =>
    have he : mkMom f (n+1) = (n+1 : ℝ) • mkMom (T f) n := by
      ext x
      simp only [mkMom_val, ContinuousMap.smul_apply, smul_eq_mul]
      exact mom_rec f hf0 n x
    rw [he]
    exact S.smul_mem _ (ih (T f) (hS _ hf) (T_zero f))

lemma annih_shift {S : Submodule ℝ IntervalMap} (hS : ∀ g ∈ S, T g ∈ S)
    (L : IntervalMap →L[ℝ] ℝ) (hL : ∀ g ∈ S, L g = 0)
    (f : IntervalMap) (hf : f ∈ S) (hf0 : f 0 = 0) :
    ∀ s ∈ Icc (0:ℝ) 1, L (sh f s) = 0 := by
  apply moments_unique (L.continuous.comp (sh_cont f)) zero_lt_one
  intro n
  have hc : Continuous (fun t : ℝ => t^n • sh f t) := (continuous_id.pow n).smul (sh_cont f)
  have h := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
  change (∫ t in (0:ℝ)..1, L (t^n • sh f t)) = L (mkMom f n) at h
  simpa [map_smul, smul_eq_mul, hL _ (mkMom_mem hS n f hf hf0)] using h

noncomputable def hinge (s : ℝ) : IntervalMap :=
  ⟨fun x => max 0 ((x:ℝ)-s), continuous_const.max (continuous_subtype_val.sub continuous_const)⟩

lemma hinge_cont : Continuous hinge := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.max ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)

lemma hinge_zero {s : ℝ} (hs : 1 ≤ s) : hinge s = 0 := by
  ext x
  exact max_eq_left (sub_nonpos.mpr (x.2.2.trans hs))

lemma hinge_primitive (f : IntervalMap) (u : ℝ) (hu : u ≤ 1) :
    (∫ t in (0 : ℝ)..1, extI f t * max 0 (u-t)) = extI (T (T f)) u := by
  by_cases h : 0 ≤ u
  · let x : unitInterval := ⟨u,h,hu⟩
    have hc : Continuous (fun t : ℝ => extI f t * max 0 (u-t)) := by fun_prop
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable u 1)
    have hz : (∫ t in u..1, extI f t * max 0 (u-t)) = 0 := by
      apply interval_zero
      intro t ht
      rw [uIcc_of_le hu] at ht
      simp [max_eq_left (sub_nonpos.mpr ht.1)]
    have he : (∫ t in 0..u, extI f t * max 0 (u-t)) = ∫ t in 0..u, extI f t * (u-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h] at ht
      simp [max_eq_right (sub_nonneg.mpr ht.2)]
    rw [hz, add_zero, he] at hh
    rw [← hh]
    change _ = extI (T (T f)) (x : ℝ)
    rw [extI_val, T_val]
    let F := fun s : ℝ => ∫ t in 0..s, extI f t
    have hd (s : ℝ) : HasDerivAt F (extI f s) s := prim_deriv f s
    have hF : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    have hder (t : ℝ) : HasDerivAt (fun t => (u-t)*F t) (extI f t*(u-t) - F t) t := by
      convert ((hasDerivAt_id t).const_sub u).mul (hd t) using 1 <;> first | rfl | (simp only [id_eq] <;> ring)
    have hsub : Continuous (fun t : ℝ => extI f t * (u-t)) := by fun_prop
    have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      ((hsub.sub hF).intervalIntegrable (μ := volume) 0 u)
    change (∫ t in 0..u, extI f t*(u-t)-F t) = (u-u)*F u - (u-0)*F 0 at hr
    rw [intervalIntegral.integral_sub (hsub.intervalIntegrable 0 u) (hF.intervalIntegrable 0 u)] at hr
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    simp [hF0] at hr
    apply (sub_eq_zero.mp hr).trans
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h] at ht
    exact (extI_val (T f) (⟨t,ht.1,ht.2.trans hu⟩ : unitInterval)).symm
  · rw [extI_low _ (le_of_not_ge h), T_zero]
    apply interval_zero
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [max_eq_left (show u-t ≤ 0 by linarith [ht.1,lt_of_not_ge h])]

lemma hinge_int (f : IntervalMap) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in (0:ℝ)..1, extI f t • hinge (s+t)) = sh (T (T f)) s := by
  have hc : Continuous (fun t : ℝ => extI f t • hinge (s+t)) :=
    (extI f).continuous.smul (hinge_cont.comp (continuous_const.add continuous_id))
  ext x
  change (ContinuousMap.evalCLM ℝ x) (∫ t in (0:ℝ)..1, extI f t • hinge (s+t)) = _
  rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)]
  change _ = extI (T (T f)) ((x:ℝ)-s)
  rw [← hinge_primitive f ((x:ℝ)-s) (by linarith [x.2.2])]
  apply intervalIntegral.integral_congr
  intro t ht
  change extI f t * max 0 ((x:ℝ) - (s+t)) = extI f t * max 0 ((x:ℝ)-s-t)
  congr 2
  ring

lemma annih_hinge {S : Submodule ℝ IntervalMap} (hS : ∀ g ∈ S, T g ∈ S)
    (L : IntervalMap →L[ℝ] ℝ) (hL : ∀ g ∈ S, L g = 0)
    (f : IntervalMap) (hf : f ∈ S) (r s : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hrs : r ≤ s) : extI (T f) r * L (hinge s) = 0 := by
  let F : ℝ → ℝ := extI (T f)
  let G := fun t : ℝ => L (hinge (1-t))
  have hF : Continuous F := (extI (T f)).continuous
  have hG : Continuous G := L.continuous.comp (hinge_cont.comp (continuous_const.sub continuous_id))
  have hF0 (t : ℝ) (ht : t ≤ 0) : F t = 0 := (extI_low _ ht).trans (T_zero f)
  have hG0 (t : ℝ) (ht : t ≤ 0) : G t = 0 := by
    simp [G, hinge_zero (show 1 ≤ 1-t by linarith)]
  have hconv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (∫ t in 0..x, F t * G (x-t)) = 0 := by
    let v := 1-x
    have hv : v ∈ Icc (0:ℝ) 1 := ⟨by dsimp [v]; linarith [hx.2], by dsimp [v]; linarith [hx.1]⟩
    have h := annih_shift hS L hL (T (T (T f))) (hS _ (hS _ (hS _ hf))) (T_zero _) v hv
    rw [← hinge_int (T f) v hv.1] at h
    have hc : Continuous (fun t : ℝ => F t • hinge (v+t)) :=
      hF.smul (hinge_cont.comp (continuous_const.add continuous_id))
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)] at h
    simp only [map_smul, smul_eq_mul] at h
    have hc' : Continuous (fun t : ℝ => F t * G (x-t)) := by fun_prop
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc'.intervalIntegrable (μ := volume) 0 x) (hc'.intervalIntegrable x 1)
    have hz : (∫ t in x..1, F t * G (x-t)) = 0 := by
      apply interval_zero
      intro t ht
      rw [uIcc_of_le hx.2] at ht
      simp [hG0 _ (sub_nonpos.mpr ht.1)]
    rw [hz, add_zero] at hh
    calc
      _ = ∫ t in (0:ℝ)..1, F t * L (hinge (v+t)) := by
        rw [hh]
        apply intervalIntegral.integral_congr
        intro t ht
        change F t * L (hinge (1-(x-t))) = F t * L (hinge (v+t))
        congr 3
        dsimp [v]
        ring
      _ = 0 := h
  have h := titch hF hG hF0 hG0 hconv r (1-s) hr.1 (by linarith [hs.2]) (by linarith)
  simpa [F,G] using h

lemma sep {S : Submodule ℝ IntervalMap} (h : IsClosed (S : Set IntervalMap)) {f : IntervalMap}
    (hf : f ∉ S) : ∃ L : IntervalMap →L[ℝ] ℝ, (∀ g ∈ S, L g = 0) ∧ L f ≠ 0 := by
  obtain ⟨L,c,hc,hf'⟩ := geometric_hahn_banach_closed_point S.convex h hf
  have hpos : 0 < c := by simpa using hc 0 S.zero_mem
  refine ⟨L, ?_, (hpos.trans hf').ne'⟩
  intro g hg
  by_contra hn
  have hh := hc ((c / L g) • g) (S.smul_mem _ hg)
  simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh

lemma T_hpow {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (n+2 : ℝ) • T ((hinge a)^(n+1)) = (hinge a)^(n+2) := by
  ext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul, T_val, ContinuousMap.pow_apply]
  change (n+2 : ℝ) * (∫ t in 0..(x:ℝ), extI ((hinge a)^(n+1)) t) = (max 0 ((x:ℝ)-a))^(n+2)
  have hval (t : ℝ) (ht : t ∈ Icc (0:ℝ) (x:ℝ)) :
      extI ((hinge a)^(n+1)) t = (max 0 (t-a))^(n+1) := by
    let y : unitInterval := ⟨t,ht.1,ht.2.trans x.2.2⟩
    change extI ((hinge a)^(n+1)) (y:ℝ) = _
    rw [extI_val, ContinuousMap.pow_apply]
    rfl
  by_cases hx : (x:ℝ) ≤ a
  · rw [max_eq_left (sub_nonpos.mpr hx), zero_pow (by omega : n+2 ≠ 0)]
    have hz : (∫ t in 0..(x:ℝ), extI ((hinge a)^(n+1)) t) = 0 := by
      apply interval_zero
      intro t ht
      rw [uIcc_of_le x.2.1] at ht
      rw [hval t ht, max_eq_left (sub_nonpos.mpr (ht.2.trans hx)), zero_pow (by omega : n+1 ≠ 0)]
    simp [hz]
  have hax := le_of_not_ge hx
  have hh := intervalIntegral.integral_add_adjacent_intervals
    ((extI ((hinge a)^(n+1))).continuous.intervalIntegrable (μ := volume) 0 a)
    ((extI ((hinge a)^(n+1))).continuous.intervalIntegrable a x)
  have hz : (∫ t in 0..a, extI ((hinge a)^(n+1)) t) = 0 := by
    apply interval_zero
    intro t ht
    rw [uIcc_of_le ha.1] at ht
    rw [hval t ⟨ht.1,ht.2.trans hax⟩, max_eq_left (sub_nonpos.mpr ht.2), zero_pow (by omega : n+1 ≠ 0)]
  rw [hz, zero_add] at hh
  rw [← hh, ← intervalIntegral.integral_const_mul, max_eq_right (sub_nonneg.mpr hax)]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t-a)^(n+2)) ((n+2 : ℝ)*(t-a)^(n+1)) t := by
    have hd' : HasDerivAt (fun t : ℝ => t-a) 1 t := (hasDerivAt_id t).sub_const a
    convert hd'.pow (n+2) using 1 <;> first | rfl |
      simp only [Nat.cast_add, Nat.cast_ofNat, show n+2-1=n+1 by omega, mul_one]
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun t : ℝ => (n+2 : ℝ)*(t-a)^(n+1)) volume a x)
  rw [sub_self, zero_pow (by omega : n+2 ≠ 0), sub_zero] at hF
  refine (intervalIntegral.integral_congr ?_).trans hF
  intro t ht
  rw [uIcc_of_le hax] at ht
  change (n+2 : ℝ)*extI ((hinge a)^(n+1)) t = (n+2 : ℝ)*(t-a)^(n+1)
  rw [hval t ⟨ha.1.trans ht.1, ht.2⟩, max_eq_right (sub_nonneg.mpr ht.1)]

lemma pe (k : IntervalMap) (p : Polynomial ℝ) (x : unitInterval) : Polynomial.aeval k p x = p.eval (k x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def]

lemma density {M : Submodule ℝ IntervalMap} (hM : IsClosed (M : Set IntervalMap))
    (a : unitInterval) (hp : ∀ n : ℕ, (hinge (a:ℝ))^(n+1) ∈ M)
    {f : IntervalMap} (hf : ∀ x ≤ a, f x = 0) : f ∈ M := by
  have hpol (p : Polynomial ℝ) : Polynomial.aeval (hinge (a:ℝ)) p - algebraMap ℝ IntervalMap (p.eval 0) ∈ M := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa [map_add, Polynomial.eval_add, add_sub_add_comm] using M.add_mem hp hq
    | monomial n r =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero _), mul_zero,
          map_zero, sub_zero]
        simpa only [Algebra.smul_def] using M.smul_mem r (hp n)
  let F := fun t : ℝ => extI f (t+(a:ℝ))
  have hF : Continuous F := (extI f).continuous.comp (continuous_id.add continuous_const)
  have hFa : F 0 = 0 := by simpa [F] using hf a le_rfl
  show f ∈ (M : Set IntervalMap)
  rw [← hM.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 F hF.continuousOn (ε/3) (by positivity)
  refine ⟨_, hpol p, ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/3+ε/3)).mpr ?_) (by linarith)
  intro x
  have hh : hinge (a:ℝ) x ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [x.2.2,a.2.1])⟩
  have hval : F (hinge (a:ℝ) x) = f x := by
    change extI f (max 0 ((x:ℝ)-(a:ℝ))+(a:ℝ)) = f x
    by_cases h : x ≤ a
    · have he : (x:ℝ) ≤ (a:ℝ) := h
      rw [max_eq_left (sub_nonpos.mpr he), zero_add, extI_val, hf a le_rfl, hf x h]
    · have he : (a:ℝ) ≤ (x:ℝ) := le_of_not_ge h
      rw [max_eq_right (sub_nonneg.mpr he), sub_add_cancel, extI_val]
  have hpx := hp' _ hh
  have hp0 := hp' 0 ⟨le_rfl,zero_le_one⟩
  rw [hval] at hpx
  rw [hFa, sub_zero] at hp0
  change |f x - ((Polynomial.aeval (hinge (a:ℝ)) p) x - p.eval 0)| ≤ _
  rw [pe]
  have hh' : f x - (p.eval (hinge (a:ℝ) x) - p.eval 0) = -(p.eval (hinge (a:ℝ) x)-f x) + p.eval 0 := by ring
  rw [hh']
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

set_option maxHeartbeats 1000000 in
lemma classify {S : Submodule ℝ IntervalMap} (hS : ∀ g ∈ S, T g ∈ S) :
    ∃ (a : unitInterval) (I : Set unitInterval), (I = Set.Iio a ∨ I = Set.Iic a) ∧
        closure (S : Set IntervalMap) = {f | ∀ x ∈ I, f x = 0} := by
  let M := S.topologicalClosure
  have hM : IsClosed (M : Set IntervalMap) := isClosed_closure
  have hT : ∀ g ∈ M, T g ∈ M := fun g hg =>
    (hM.preimage T_cont).closure_subset_iff.mpr (fun f hf => subset_closure (hS f hf)) hg
  let E : Set ℝ := insert 1 {r | r ∈ Icc (0:ℝ) 1 ∧ ∃ f ∈ S, extI (T f) r ≠ 0}
  have hE0 : ∀ r ∈ E, 0 ≤ r := by
    intro r hr
    rcases hr with he|he
    · simp [he]
    · exact he.1.1
  have hE : BddBelow E := ⟨0,hE0⟩
  have hEn : E.Nonempty := ⟨1,Or.inl rfl⟩
  let b := sInf E
  have hb0 : 0 ≤ b := le_csInf hEn hE0
  have hb1 : b ≤ 1 := csInf_le hE (Or.inl rfl)
  let a : unitInterval := ⟨b,hb0,hb1⟩
  have hhinge : hinge b ∈ M := by
    by_cases hb : b = 1
    · rw [hb,hinge_zero le_rfl]; exact M.zero_mem
    have hij : ∀ r ∈ Ioo b 1, hinge r ∈ M := by
      intro r hr
      obtain ⟨t,ht,htr⟩ := exists_lt_of_csInf_lt hEn hr.1
      have hrr : r ∈ Icc (0:ℝ) 1 := ⟨hb0.trans hr.1.le,hr.2.le⟩
      rcases ht with he|he
      · change t = 1 at he
        linarith [hr.2]
      · obtain ⟨ht01,⟨f,hf,hf'⟩⟩ := he
        by_contra hn
        obtain ⟨L,hL,hL'⟩ := sep hM hn
        exact (mul_ne_zero hf' hL') (annih_hinge hS L (fun g hg => hL _ (subset_closure hg)) f hf t r ht01 hrr htr.le)
    apply (hM.preimage hinge_cont).closure_subset_iff.mpr hij
    rw [closure_Ioo hb]
    exact ⟨le_rfl,hb1⟩
  have hsub (f : IntervalMap) (hf : ∀ x ≤ a, f x = 0) : f ∈ M := by
    refine density hM a ?_ hf
    intro n
    induction n with
    | zero => simpa using hhinge
    | succ n ih => rw [← T_hpow a.2 n]; exact M.smul_mem _ (hT _ ih)
  have hz (hb : 0 < b) (f : IntervalMap) (hf : f ∈ S) (x : unitInterval) (hx : x ≤ a) : f x = 0 := by
    have h0 : ∀ t ∈ Ioo (0:ℝ) b, extI f t = 0 := by
      intro t ht
      have hEq : (fun u : ℝ => ∫ y in 0..u, extI f y) =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        let y : unitInterval := ⟨u,hu.1.le,hu.2.le.trans hb1⟩
        change (∫ t in 0..(y:ℝ), extI f t) = 0
        rw [← T_val f y, ← extI_val (T f) y]
        by_contra hh
        exact hu.2.not_ge (csInf_le hE (Or.inr ⟨y.2, f,hf,hh⟩))
      exact (prim_deriv f t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hEq)
    rw [← extI_val]
    exact (isClosed_eq (extI f).continuous continuous_const).closure_subset_iff.mpr h0
      (by rw [closure_Ioo hb.ne]; exact ⟨x.2.1,hx⟩)
  by_cases hZ : ∀ f ∈ S, ∀ x ≤ a, (f : IntervalMap) x = 0
  · refine ⟨a,Iic a,Or.inr rfl,?_⟩
    apply Set.Subset.antisymm _ hsub
    intro f hf x hx
    exact (isClosed_eq (ContinuousMap.evalCLM ℝ x).continuous continuous_const).closure_subset_iff.mpr
      (fun g hg => hZ g hg x hx) hf
  · have hb : b = 0 := by
      by_contra hne
      exact hZ (hz (lt_of_le_of_ne hb0 (Ne.symm hne)))
    push Not at hZ
    obtain ⟨g,hg,x,hx,hgx⟩ := hZ
    have eql (y : unitInterval) (hy : y ≤ a) : y = 0 := by
      apply Subtype.ext
      change (y:ℝ) = 0
      exact le_antisymm (by simpa only [hb] using (show (y:ℝ) ≤ b from hy)) y.2.1
    have hga : g 0 ≠ 0 := eql x hx ▸ hgx
    refine ⟨0,Iio 0,Or.inl rfl,?_⟩
    have huniv : (M : Set IntervalMap) = univ := by
      apply eq_univ_of_forall
      intro f
      have he : f - (f 0 / g 0) • g ∈ M := hsub _ (fun y hy => by
        simp [eql y hy, div_mul_cancel₀ _ hga])
      simpa using M.add_mem he (M.smul_mem (f 0 / g 0) (subset_closure hg))
    change (M : Set IntervalMap) = _
    rw [huniv]
    ext f
    simp [show Iio (0:unitInterval) = ∅ from Iio_bot]

end OMA.Volterra

theorem OMA.solution : type_of% @OMA.S_mo_297172.main := by
  intro S hS
  exact OMA.Volterra.classify hS
