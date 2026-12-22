import OMAStatements.S_mo_311581

/-!
The distributional bound controls translations of each smoothed pairing.
Comparing consecutive scales to their common double convolution makes the
pairing errors summable. Testing against the sign of `u` on a ball then gives
the Morrey estimate. The preliminary convolution lemmas build on the Slot 3 draft.
-/

namespace OMA.S_mo_311581

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology

noncomputable section

variable {n : ℕ}
private abbrev scalarMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

private def mass (f : Space n → ℝ) : ℝ := ∫ x, ‖f x‖

private lemma mass_nonneg (f : Space n → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => norm_nonneg _

private lemma conv_comm (f g : Space n → ℝ) : f ⋆ g = g ⋆ f := by
  funext x
  rw [convolution_lsmul, convolution_lsmul_swap]
  simp only [smul_eq_mul, mul_comm]

private lemma conv_bound {f g : Space n → ℝ} (hf : Integrable f) {A : ℝ}
    (_hA : 0 ≤ A) (hg : ∀ x, ‖g x‖ ≤ A) (x : Space n) :
    ‖(f ⋆ g) x‖ ≤ A * mass f := by
  rw [convolution_lsmul]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mass, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hf.norm.const_mul A) (ae_of_all _ fun y => by
      change ‖f y • g (x - y)‖ ≤ A * ‖f y‖
      rw [norm_smul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (hg (x - y)) (norm_nonneg _))

private lemma conv_assoc {f g k : Space n → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hk : Integrable k) {A : ℝ} (hA : 0 ≤ A) (hbk : ∀ x, ‖k x‖ ≤ A) :
    (f ⋆ g) ⋆ k = f ⋆ (g ⋆ k) := by
  ext x
  refine convolution_assoc scalarMul scalarMul scalarMul scalarMul (fun a b c => mul_assoc a b c) hf.aestronglyMeasurable
    hg.aestronglyMeasurable hk.aestronglyMeasurable
    (hf.ae_convolution_exists scalarMul hg) (hg.norm.ae_convolution_exists (mul ℝ ℝ) hk.norm) ?_
  let H : Space n → ℝ := (fun y => ‖g y‖) ⋆[mul ℝ ℝ] (fun y => ‖k y‖)
  change Integrable (fun y => ‖f y‖ * H (x - y))
  have hHi : Integrable H := hg.norm.integrable_convolution _ hk.norm
  refine (hf.norm.mul_const (A * mass g)).mono'
    (hf.norm.aestronglyMeasurable.mul (hHi.comp_sub_left x).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, norm_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [H, convolution_mul]
  simpa only [convolution_lsmul, smul_eq_mul, mass, norm_norm] using
    conv_bound (g := fun z => ‖k z‖) hg.norm hA
      (fun z => by simpa only [norm_norm] using hbk z) (x - y)

private def bump (t : ℝ) (ht : 0 < t) : ContDiffBump (0 : Space n) :=
  ⟨t / 2, t, by linarith, by linarith⟩

private def kernel (t : ℝ) (ht : 0 < t) : Space n → ℝ := (bump t ht).normed volume

private lemma kernel_smooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (kernel t ht : Space n → ℝ) :=
  (bump t ht).contDiff_normed

private lemma kernel_compact (t : ℝ) (ht : 0 < t) :
    HasCompactSupport (kernel t ht : Space n → ℝ) :=
  (bump t ht).hasCompactSupport_normed

private lemma kernel_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (kernel t ht : Space n → ℝ) :=
  (bump t ht).integrable_normed

private lemma kernel_mass (t : ℝ) (ht : 0 < t) : mass (kernel t ht : Space n → ℝ) = 1 := by
  unfold mass
  simp_rw [kernel, Real.norm_of_nonneg ((bump t ht).nonneg_normed _)]
  exact (bump t ht).integral_normed

private lemma kernel_scale (t : ℝ) (ht : 0 < t) :
    (kernel t ht : Space n → ℝ) = fun x =>
      (t ^ Module.finrank ℝ (Space n))⁻¹ * kernel 1 one_pos (t⁻¹ • x) := by
  have h : (bump t ht : Space n → ℝ) = fun x => bump 1 one_pos (t⁻¹ • x) := by
    funext x
    have h1 : t / (t / 2) = (1 : ℝ) / (1 / 2) := by field_simp
    have h2 : (t / 2)⁻¹ = ((1 : ℝ) / 2)⁻¹ * t⁻¹ := by field_simp
    simp only [ContDiffBump.apply, bump, sub_zero, smul_smul]
    rw [h1, h2]
  have hi : (∫ x : Space n, bump t ht x) =
      t ^ Module.finrank ℝ (Space n) * ∫ x : Space n, bump 1 one_pos x := by
    rw [h, Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le, smul_eq_mul]
  ext x
  simp only [kernel, ContDiffBump.normed_def, hi, congrFun h x]
  ring

private lemma deriv_kernel_mass (t : ℝ) (ht : 0 < t) :
    (∫ x : Space n, ‖fderiv ℝ (kernel t ht) x‖) =
      (∫ x : Space n, ‖fderiv ℝ (kernel 1 one_pos) x‖) / t := by
  let N := Module.finrank ℝ (Space n)
  let k : Space n → ℝ := kernel 1 one_pos
  rw [kernel_scale t ht]
  change (∫ x : Space n, ‖fderiv ℝ (fun y => (t ^ N)⁻¹ * k (t⁻¹ • y)) x‖) = _
  have he (x : Space n) :
      fderiv ℝ (fun y => (t ^ N)⁻¹ * k (t⁻¹ • y)) x =
        (t ^ N)⁻¹ • (t⁻¹ • fderiv ℝ k (t⁻¹ • x)) := by
    have hd : Differentiable ℝ k := (kernel_smooth 1 one_pos).differentiable (by simp)
    rw [fderiv_const_mul, fderiv_comp_smul]
    exact (hd _).comp x (by fun_prop)
  simp_rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le N)),
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖fderiv ℝ k x‖) ht.le, smul_eq_mul]
  field_simp
  rfl

private lemma kernel_point_bound (t : ℝ) (ht : 0 < t) (x : Space n) :
    ‖kernel t ht x‖ ≤ (t ^ Module.finrank ℝ (Space n))⁻¹ * (∫ y : Space n, bump 1 one_pos y)⁻¹ := by
  have hp : 0 < ∫ y : Space n, bump 1 one_pos y :=
    (bump (n := n) 1 one_pos).integral_pos (μ := volume)
  rw [congrFun (kernel_scale t ht) x, kernel, ContDiffBump.normed_def, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)),
    Real.norm_of_nonneg (div_nonneg (bump 1 one_pos).nonneg (bump 1 one_pos).integral_pos.le)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_div] using
      div_le_div_of_nonneg_right ((bump 1 one_pos).le_one (x := t⁻¹ • x)) hp.le)
    (by positivity)

private lemma deriv_conv_apply {f g : Space n → ℝ} (hf : Integrable f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x e : Space n) :
    fderiv ℝ (f ⋆ g) x e = ∫ y, f y * fderiv ℝ g (x - y) e := by
  rw [(hgc.hasFDerivAt_convolution_right scalarMul hf.locallyIntegrable
    (hg.of_le (by simp)) x).fderiv,
    convolution_precompR_apply scalarMul hf.locallyIntegrable (hgc.fderiv (𝕜 := ℝ))
      (hg.continuous_fderiv (by simp)) x e]
  rfl

private lemma smooth_conv {f g : Space n → ℝ} (hf : Integrable f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) : ContDiff ℝ ∞ (f ⋆ g) :=
  hgc.contDiff_convolution_right scalarMul hf.locallyIntegrable hg

private lemma smooth_lip_bound {f : Space n → ℝ} (hf : Integrable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (t : ℝ) (ht : 0 < t) (x y : Space n) :
    dist ((f ⋆ kernel t ht) x) ((f ⋆ kernel t ht) y) ≤
      ((∫ x : Space n, ‖fderiv ℝ (kernel 1 one_pos) x‖) / t) * dist x y := by
  let k : Space n → ℝ := kernel t ht
  change dist ((f ⋆ k) x) ((f ⋆ k) y) ≤ _
  rw [← deriv_kernel_mass t ht, dist_eq_norm, dist_eq_norm]
  apply (convex_univ : Convex ℝ (univ : Set (Space n))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (smooth_conv hf (kernel_smooth t ht) (kernel_compact t ht)).differentiable
      (by simp) _) _ (mem_univ y) (mem_univ x)
  intro z _
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) (fun e => ?_)
  rw [deriv_conv_apply hf (kernel_smooth t ht) (kernel_compact t ht),
    ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun a : Space n => ‖fderiv ℝ k a‖) :=
    ((kernel_smooth t ht).continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
      ((kernel_compact t ht).fderiv (𝕜 := ℝ)).norm
  rw [← integral_sub_left_eq_self (fun a : Space n => ‖fderiv ℝ k a‖ * ‖e‖) volume z]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.mul_const ‖e‖).comp_sub_left z) (ae_of_all _ fun a => ?_)
  simp only [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb a)).trans
    ((fderiv ℝ k (z - a)).le_opNorm e)

private lemma smooth_sup {f : Space n → ℝ} (_hf : Integrable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (t : ℝ) (ht : 0 < t) (x : Space n) : ‖(f ⋆ kernel t ht) x‖ ≤ 1 := by
  rw [conv_comm f, ← kernel_mass t ht]
  simpa using conv_bound (kernel_integrable t ht) zero_le_one hb x

private def base : ℝ := 2 + ∫ x : Space n, ‖fderiv ℝ (kernel 1 one_pos) x‖

private lemma two_le_base : 2 ≤ base (n := n) := by
  unfold base
  exact le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)

private lemma smooth_holder {f : Space n → ℝ} (hf : Integrable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {α t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    let B := base (n := n) * t ^ (-α)
    0 ≤ B ∧ (∀ x, ‖(f ⋆ kernel t ht) x‖ ≤ B) ∧
      ∀ x y, dist ((f ⋆ kernel t ht) x) ((f ⋆ kernel t ht) y) ≤ B * dist x y ^ α := by
  dsimp only
  have hbase : 2 ≤ base (n := n) := two_le_base
  have hbp : 0 ≤ base (n := n) := by linarith
  have htp : 1 ≤ t ^ (-α) := by
    rw [Real.rpow_neg ht.le, one_le_inv₀ (Real.rpow_pos_of_pos ht _)]
    exact Real.rpow_le_one ht.le ht' ha
  have hB : 1 ≤ base (n := n) * t ^ (-α) :=
    calc
      1 ≤ base (n := n) := by linarith
      _ ≤ _ := le_mul_of_one_le_right hbp htp
  refine ⟨by linarith, fun x => (smooth_sup hf hb t ht x).trans hB, fun x y => ?_⟩
  have hpow : t ^ (-α) * dist x y ^ α = (dist x y / t) ^ α := by
    rw [Real.div_rpow dist_nonneg ht.le, Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm]
  rw [mul_assoc, hpow]
  by_cases h : dist x y / t ≤ 1
  · have hd := smooth_lip_bound hf hb t ht x y
    rw [div_mul_eq_mul_div, mul_div_assoc] at hd
    refine hd.trans ((mul_le_mul_of_nonneg_right
      (show (∫ x : Space n, ‖fderiv ℝ (kernel 1 one_pos) x‖) ≤ base (n := n) by
        unfold base; linarith) (by positivity)).trans ?_)
    simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (div_nonneg dist_nonneg ht.le) h ha ha') hbp
  · calc
      _ ≤ ‖(f ⋆ kernel t ht) x‖ + ‖(f ⋆ kernel t ht) y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 := by linarith [smooth_sup hf hb t ht x, smooth_sup hf hb t ht y]
      _ ≤ base (n := n) := hbase
      _ ≤ _ := le_mul_of_one_le_right hbp (Real.one_le_rpow (by linarith) ha)

private lemma pairing_lip {u v : Space n → ℝ} {α C B : ℝ} (hu : Integrable u)
    (hD : DerivBound u α C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hsup : ∀ x, ‖v x‖ ≤ B) (hhold : ∀ x y, dist (v x) (v y) ≤ B * dist x y ^ α)
    (x y : Space n) : dist ((u ⋆ v) x) ((u ⋆ v) y) ≤ (C * B) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_univ : Convex ℝ (univ : Set (Space n))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (smooth_conv hu hv hvc).differentiable (by simp) _) _ (mem_univ y) (mem_univ x)
  intro z _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hB) (fun e => ?_)
  let w : Space n → ℝ := fun a => v (z - a)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_const.sub contDiff_id)
  have hwc : HasCompactSupport w := by
    simpa [w, Function.comp_def, sub_eq_add_neg] using
      hvc.comp_homeomorph ((Homeomorph.neg (Space n)).trans (Homeomorph.addLeft z))
  have hd (a : Space n) : fderiv ℝ w a (-e) = fderiv ℝ v (z - a) e := by
    rw [show w = v ∘ (fun a => z - a) from rfl,
      fderiv_comp a (hv.differentiable (by simp) _) (by fun_prop),
      ContinuousLinearMap.comp_apply]
    have hsub : HasFDerivAt (fun a : Space n => z - a) (-(ContinuousLinearMap.id ℝ (Space n))) a :=
      (hasFDerivAt_const z a).sub (hasFDerivAt_id a) |>.congr_fderiv (zero_sub _)
    simp [hsub.fderiv]
  have h := hD w (-e) B hB hw hwc (fun a => hsup (z - a)) (fun a b => by
    have heq : dist (z - a) (z - b) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, show z - a - (z - b) = -(a - b) by abel, norm_neg]
    simpa only [w, heq] using hhold (z - a) (z - b))
  simpa only [deriv_conv_apply hu hv hvc, hd, norm_neg] using h

private lemma average_shift {g : Space n → ℝ} (hg : Continuous g)
    {D t : ℝ} (hD : 0 ≤ D) (ht : 0 < t)
    (hlip : ∀ x y, dist (g x) (g y) ≤ D * dist x y) :
    ‖(kernel t ht ⋆ g) 0 - g 0‖ ≤ D * t := by
  have hi := kernel_integrable (n := n) t ht
  have hk : ∫ x : Space n, kernel t ht x = 1 := (bump t ht).integral_normed
  have hpos (x : Space n) : 0 ≤ kernel t ht x := (bump t ht).nonneg_normed x
  have hbd (x : Space n) :
      ‖kernel t ht x * (g (0 - x) - g 0)‖ ≤ (D * t) * kernel t ht x := by
    by_cases hx : x ∈ ball (0 : Space n) t
    · rw [norm_mul, Real.norm_of_nonneg (hpos x), mul_comm (D * t)]
      apply mul_le_mul_of_nonneg_left _ (hpos x)
      have hh := hlip (0 - x) 0
      rw [dist_eq_norm] at hh
      refine (by simpa using hh : ‖g (0 - x) - g 0‖ ≤ D * ‖x‖).trans ?_
      exact mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hx).le) hD
    · have hz : kernel t ht x = 0 := Function.notMem_support.mp
        (by simpa only [kernel, ContDiffBump.support_normed_eq, bump] using hx)
      simp [hz]
  have hm : AEStronglyMeasurable (fun x => kernel t ht x * (g (0 - x) - g 0)) volume :=
    (((kernel_smooth t ht).continuous).mul
      ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const)).aestronglyMeasurable
  have hd := (hi.const_mul (D * t)).mono' hm (ae_of_all _ hbd)
  have hc := hi.mul_const (g 0)
  have hp : Integrable (fun x => kernel t ht x * g (0 - x)) := by
    apply (hd.add hc).congr
    exact ae_of_all _ fun x => by simp only [Pi.add_apply, mul_sub, sub_add_cancel]
  rw [convolution_lsmul]
  change ‖(∫ x, kernel t ht x * g (0 - x)) - g 0‖ ≤ _
  rw [← one_mul (g 0), ← hk, ← integral_mul_const, ← integral_sub hp hc]
  simp only [← mul_sub]
  exact (norm_integral_le_of_norm_le (hi.const_mul (D * t)) (ae_of_all _ hbd)).trans_eq
    (by rw [integral_const_mul, hk, mul_one])

private lemma across_scales {u f : Space n → ℝ} {C α : ℝ} (hu : Integrable u)
    (hC : 0 ≤ C) (hD : DerivBound u α C) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hf : Integrable f) (hfc : HasCompactSupport f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1) (ht' : t ≤ 1) :
    ‖(u ⋆ (f ⋆ kernel s hs)) 0 - (u ⋆ (f ⋆ kernel t ht)) 0‖ ≤
      C * (base (n := n) * s ^ (-α)) * t + C * (base (n := n) * t ^ (-α)) * s := by
  let k : Space n → ℝ := kernel s hs
  let j : Space n → ℝ := kernel t ht
  let g := u ⋆ (f ⋆ k)
  let h := u ⋆ (f ⋆ j)
  have hfk : HasCompactSupport (f ⋆ k) := hfc.convolution scalarMul (kernel_compact s hs)
  have hfj : HasCompactSupport (f ⋆ j) := hfc.convolution scalarMul (kernel_compact t ht)
  have hgc := smooth_conv hu (smooth_conv hf (kernel_smooth s hs) (kernel_compact s hs))
    hfk
  have hhc := smooth_conv hu (smooth_conv hf (kernel_smooth t ht) (kernel_compact t ht))
    hfj
  have hk := smooth_holder hf hb ha ha' hs hs'
  have hj := smooth_holder hf hb ha ha' ht ht'
  let A (r : ℝ) := (r ^ Module.finrank ℝ (Space n))⁻¹ * (∫ y : Space n, bump 1 one_pos y)⁻¹
  have hA {r : ℝ} (hr : 0 < r) : 0 ≤ A r := by
    dsimp only [A]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))
      (inv_nonneg.mpr ((bump (n := n) 1 one_pos).integral_pos (μ := volume)).le)
  have hkbd := kernel_point_bound (n := n) s hs
  have hjbd := kernel_point_bound (n := n) t ht
  have ki := kernel_integrable (n := n) s hs
  have ji := kernel_integrable (n := n) t ht
  have he : j ⋆ g = k ⋆ h := by
    dsimp only [g, h]
    rw [conv_comm j, conv_comm k,
      conv_assoc hu (hf.integrable_convolution scalarMul ki) ji (hA ht) hjbd,
      conv_assoc hu (hf.integrable_convolution scalarMul ji) ki (hA hs) hkbd,
      conv_assoc hf ki ji (hA ht) hjbd, conv_assoc hf ji ki (hA hs) hkbd, conv_comm k j]
  have K := average_shift hgc.continuous (mul_nonneg hC hk.1) ht
    (pairing_lip hu hD hC hk.1 (smooth_conv hf (kernel_smooth s hs) (kernel_compact s hs))
      hfk hk.2.1 hk.2.2)
  have J := average_shift hhc.continuous (mul_nonneg hC hj.1) hs
    (pairing_lip hu hD hC hj.1 (smooth_conv hf (kernel_smooth t ht) (kernel_compact t ht))
      hfj hj.2.1 hj.2.2)
  change ‖g 0 - h 0‖ ≤ _
  calc
    _ ≤ ‖g 0 - (j ⋆ g) 0‖ + ‖(j ⋆ g) 0 - h 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (by simpa only [norm_sub_rev] using K) (he ▸ J)

private lemma pairing_limit {u f : Space n → ℝ} (hu : Integrable u) (hf : Integrable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (hr₀ : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun m => (u ⋆ (f ⋆ kernel (r m) (hr m))) 0) atTop
      (𝓝 (∫ x, u x * f (0 - x))) := by
  have hd : ∀ᵐ x : Space n ∂volume,
      Tendsto (fun m => (f ⋆ kernel (r m) (hr m)) x) atTop (𝓝 (f x)) := by
    simpa only [kernel, conv_comm f] using
      (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        (μ := (volume : Measure (Space n))) (φ := fun m => bump (r m) (hr m)) (K := 2) hr₀
        (Eventually.of_forall fun m => by change r m ≤ 2 * (r m / 2); linarith)
        hf.locallyIntegrable)
  have huv := hu.comp_sub_left (0 : Space n)
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F := fun m x => u (0 - x) * (f ⋆ kernel (r m) (hr m)) x)
    (f := fun x => u (0 - x) * f x) (fun x => ‖u (0 - x)‖)
    (Eventually.of_forall fun m => huv.aestronglyMeasurable.mul
      (smooth_conv hf (kernel_smooth (r m) (hr m)) (kernel_compact (r m) (hr m))).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun m => ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (smooth_sup hf hb (r m) (hr m) x))
    huv.norm (hd.mono fun x hx => tendsto_const_nhds.mul hx)
  have changeVars (v : Space n → ℝ) :
      (∫ x, u (0 - x) * v x) = ∫ x, u x * v (0 - x) := by
    rw [← integral_sub_left_eq_self (fun x => u (0 - x) * v x) volume (0 : Space n)]
    simp
  rw [changeVars f] at hh
  refine hh.congr (fun m => ?_)
  rw [changeVars, convolution_lsmul]
  rfl

private lemma pairing_error {u : Space n → ℝ} {C α : ℝ} (hu : Integrable u)
    (hC : 0 ≤ C) (hD : DerivBound u α C) (ha : 0 ≤ α) (ha' : α < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Space n → ℝ), Integrable f → HasCompactSupport f →
      (∀ x, ‖f x‖ ≤ 1) → ∀ t (ht : 0 < t), t ≤ 1 →
      ‖(∫ x, u x * f (0 - x)) - (u ⋆ (f ⋆ kernel t ht)) 0‖ ≤ M * t ^ (1 - α) := by
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let Q := q ^ (1 - α)
  have hQ : Q < 1 := Real.rpow_lt_one hq.le hq' (by linarith)
  let H := C * base (n := n) * (q + q ^ (-α))
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg hC (by linarith [two_le_base (n := n)]))
    (add_nonneg hq.le (Real.rpow_nonneg hq.le _))
  let M := H / (1 - Q)
  have hM : 0 ≤ M := div_nonneg hH (by linarith)
  refine ⟨M, hM, fun f hf hfc hb t ht ht' => ?_⟩
  let r (m : ℕ) := t * q ^ m
  have hr (m : ℕ) : 0 < r m := mul_pos ht (pow_pos hq _)
  have hr' (m : ℕ) : r m ≤ 1 :=
    (mul_le_of_le_one_right ht.le (pow_le_one₀ hq.le hq'.le)).trans ht'
  have hsucc (m : ℕ) : r (m + 1) = r m * q := by simp [r, pow_succ, mul_assoc]
  have hpow (m : ℕ) : r (m + 1) ^ (1 - α) = r m ^ (1 - α) * Q := by
    rw [hsucc, Real.mul_rpow (hr m).le hq.le]
  have hM_eq : M * (1 - Q) = H := div_mul_cancel₀ H (by linarith)
  let a (m : ℕ) := (u ⋆ (f ⋆ kernel (r m) (hr m))) 0
  have hdiff (m : ℕ) : ‖a (m + 1) - a m‖ ≤ H * r m ^ (1 - α) := by
    rw [norm_sub_rev]
    refine (across_scales hu hC hD ha ha'.le hf hfc hb (hr m) (hr (m + 1))
      (hr' m) (hr' (m + 1))).trans_eq ?_
    rw [hsucc, Real.mul_rpow (hr m).le hq.le,
      show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add (hr m), Real.rpow_one]
    dsimp only [H]
    ring
  have hind (m : ℕ) : ‖a m - a 0‖ ≤ M * (t ^ (1 - α) - r m ^ (1 - α)) := by
    induction m with
    | zero => simp [r]
    | succ m ih =>
      calc
        _ ≤ ‖a (m + 1) - a m‖ + ‖a m - a 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ H * r m ^ (1 - α) + M * (t ^ (1 - α) - r m ^ (1 - α)) :=
          add_le_add (hdiff m) ih
        _ = _ := by rw [hpow, ← hM_eq]; ring
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_const_nhds (x := t)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq')
  have hlim' := ((pairing_limit hu hf hb hr hlim).sub
    (tendsto_const_nhds (x := a 0))).norm
  have hle := le_of_tendsto hlim' (Eventually.of_forall fun m => (hind m).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (hr m).le _)) hM))
  have hcongr (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      (kernel s hs : Space n → ℝ) = kernel t ht := by subst t; rfl
  have hzero := hcongr (r 0) t (hr 0) ht (by simp [r])
  simpa only [a, hzero] using hle

private lemma localized_sign {u : Space n → ℝ} (hu : Integrable u) (x : Space n) (r : ℝ) :
    ∃ f : Space n → ℝ, Integrable f ∧ HasCompactSupport f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      mass f = volume.real (closedBall (0 - x) r) ∧
      (∫ y, u y * f (0 - y)) = ∫ y in closedBall x r, ‖u y‖ := by
  let s := closedBall (0 - x) r
  let σ : ℝ → ℝ := fun z => if 0 ≤ z then 1 else -1
  let f := s.indicator (fun y => σ (u (0 - y)))
  have hσ : Measurable σ := Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const
  have hσn (z : ℝ) : ‖σ z‖ = 1 := by simp [σ, apply_ite]
  have hσmul (z : ℝ) : z * σ z = ‖z‖ := by
    by_cases hz : 0 ≤ z
    · simp [σ, hz, Real.norm_of_nonneg hz]
    · simp [σ, hz, Real.norm_of_nonpos (le_of_not_ge hz)]
  have hs : MeasurableSet s := measurableSet_closedBall
  have hnorm (y : Space n) : ‖f y‖ = s.indicator (1 : Space n → ℝ) y := by
    dsimp only [f]
    by_cases hy : y ∈ s
    · simp only [indicator_of_mem hy, hσn, Pi.one_apply]
    · simp only [indicator_of_notMem hy, norm_zero]
  have him : IntegrableOn (fun _ : Space n => (1 : ℝ)) s :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hi : Integrable f := by
    apply ((integrable_indicator_iff hs).mpr him).mono'
    · exact (hσ.comp_aemeasurable (hu.comp_sub_left (0 : Space n)).aemeasurable).aestronglyMeasurable.indicator hs
    · exact ae_of_all _ fun y => (hnorm y).le
  refine ⟨f, hi, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal support_indicator_subset isClosed_closedBall),
    fun y => ?_, ?_, ?_⟩
  · rw [hnorm y]
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]; exact le_rfl
    · rw [indicator_of_notMem hy]; exact zero_le_one
  · unfold mass
    simp_rw [hnorm]
    exact integral_indicator_one hs
  · rw [← integral_indicator measurableSet_closedBall]
    congr 1
    funext y
    have hy : 0 - y ∈ s ↔ y ∈ closedBall x r := by
      simp [s, zero_sub, dist_neg_neg]
    dsimp only [f]
    by_cases hh : y ∈ closedBall x r
    · rw [indicator_of_mem (hy.mpr hh), indicator_of_mem hh, sub_sub_cancel, hσmul]
    · rw [indicator_of_notMem (fun h => hh (hy.mp h)), indicator_of_notMem hh, mul_zero]

private lemma volume_closed_bound (x : Space n) (t : ℝ) :
    volume.real (closedBall x (t ^ 2)) =
      volume.real (closedBall (0 : Space n) 1) * (t ^ Module.finrank ℝ (Space n)) ^ 2 := by
  rw [Measure.addHaar_real_closedBall' volume x (sq_nonneg t)]
  rw [pow_right_comm]
  ring

end

end OMA.S_mo_311581

open OMA.S_mo_311581 MeasureTheory Metric
open scoped Convolution

theorem OMA.solution : type_of% @OMA.S_mo_311581.main := by
  intro n hn α hα hα' u hu hD
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨M, hM, herr⟩ := pairing_error hu hC hD hα.le hα'
  let E := Space n
  let N := Module.finrank ℝ E
  let V := volume.real (closedBall (0 : E) 1)
  let B := (∫ y : E, bump 1 one_pos y)⁻¹
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := inv_nonneg.mpr ((bump (n := n) 1 one_pos).integral_pos (μ := volume)).le
  have hU := mass_nonneg u
  refine ⟨M + (B * V + 1) * mass u, by positivity, fun x r hr => ?_⟩
  by_cases hr' : r ≤ 1
  · let t := Real.sqrt r
    have ht : 0 < t := Real.sqrt_pos.2 hr
    have ht' : t ≤ 1 := Real.sqrt_le_one.mpr hr'
    have htsq : t ^ 2 = r := Real.sq_sqrt hr.le
    obtain ⟨f, hf, hfc, hb, hmass, hpair⟩ := localized_sign hu x r
    have hv : ∀ y, ‖(f ⋆ kernel t ht) y‖ ≤ B * V * t ^ N := by
      intro y
      have h := conv_bound hf (A := (t ^ N)⁻¹ * B) (by positivity)
        (kernel_point_bound t ht) y
      rw [hmass, ← htsq, volume_closed_bound _ t] at h
      refine h.trans_eq ?_
      dsimp only [V, N]
      field_simp
      ring
    have hk := conv_bound hu (A := B * V * t ^ N) (by positivity) hv 0
    have hδ : t ^ (1 - α) = r ^ ((1 - α) / 2) := by
      rw [← htsq, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    have htn : t ^ N ≤ t ^ (1 - α) := by
      rw [← Real.rpow_natCast]
      have hn' : 1 ≤ (N : ℝ) := by
        have hnN : 0 < N := by simpa [N, E] using hn
        exact_mod_cast hnN
      exact Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)
    have hball : (∫ y in ball x r, ‖u y‖) ≤ ∫ y in closedBall x r, ‖u y‖ :=
      setIntegral_mono_set hu.norm.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun _ hy => ball_subset_closedBall hy)
    refine hball.trans ?_
    rw [← hpair, ← hδ]
    have he := herr f hf hfc hb t ht ht'
    have h1 : (∫ y, u y * f (0 - y)) ≤
        ‖(∫ y, u y * f (0 - y)) - (u ⋆ (f ⋆ kernel t ht)) 0‖ +
          ‖(u ⋆ (f ⋆ kernel t ht)) 0‖ := by
      have h₁ := le_abs_self ((∫ y, u y * f (0 - y)) - (u ⋆ (f ⋆ kernel t ht)) 0)
      have h₂ := le_abs_self ((u ⋆ (f ⋆ kernel t ht)) 0)
      simp only [Real.norm_eq_abs]
      linarith
    refine h1.trans ((add_le_add he hk).trans ?_)
    calc
      _ ≤ M * t ^ (1 - α) + (B * V * t ^ (1 - α)) * mass u := by
        gcongr
      _ ≤ _ := by
        have hh := mul_nonneg hU (Real.rpow_nonneg ht.le (1 - α))
        nlinarith
  · have hR : 1 ≤ r ^ ((1 - α) / 2) := Real.one_le_rpow (by linarith) (by linarith)
    calc
      _ ≤ mass u := setIntegral_le_integral hu.norm (ae_of_all _ fun _ => norm_nonneg _)
      _ ≤ M + (B * V + 1) * mass u := by
        nlinarith [mul_nonneg (mul_nonneg hB hV) hU]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
