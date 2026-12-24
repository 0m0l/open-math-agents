import OMAStatements.S_mo_200790

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Interval

noncomputable section

namespace OMA.Mo200790

open OMA.S_mo_200790

private def gap (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2
private def scale (z : ℂ) : ℝ := (gap z)⁻¹
private def potential (z : ℂ) : ℝ := scale z + Real.sin (scale z)
private def weight (z : ℂ) : ℝ :=
  2 * scale z ^ 2 * (1 + Real.cos (scale z)) + gap z

private theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, Metric.mem_ball, dist_zero_right]

private theorem gap_pos {z : ℂ} (hz : z ∈ disk) : 0 < gap z := by
  have h := mem_disk.mp hz
  have hn := norm_nonneg z
  unfold gap
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖z‖ by positivity)]

private theorem weight_pos {z : ℂ} (hz : z ∈ disk) : 0 < weight z := by
  unfold weight
  have hc : 0 ≤ 1 + Real.cos (scale z) := by linarith [Real.neg_one_le_cos (scale z)]
  exact add_pos_of_nonneg_of_pos (by positivity) (gap_pos hz)

private theorem gap_smooth : ContDiff ℝ ∞ gap :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private theorem scale_smooth : ContDiffOn ℝ ∞ scale disk :=
  gap_smooth.contDiffOn.inv fun _ hz => (gap_pos hz).ne'

private theorem potential_smooth : ContDiffOn ℝ ∞ potential disk :=
  scale_smooth.add (Real.contDiff_sin.comp_contDiffOn scale_smooth)

private theorem weight_smooth : ContDiffOn ℝ ∞ weight disk :=
  ((contDiffOn_const.mul (scale_smooth.pow 2)).mul
    (contDiffOn_const.add (Real.contDiff_cos.comp_contDiffOn scale_smooth))).add
      gap_smooth.contDiffOn

private theorem length_eq {x y : Disk} (c : SmoothPath x y) :
    pathLength weight c = ∫ t in (0 : ℝ)..1, weight (c.curve t) *
      ‖derivWithin c.curve (Icc 0 1) t‖ := by
  unfold pathLength
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change Real.sqrt (weight (c.curve t) ^ 2 *
    ⟪derivWithin c.curve (Icc 0 1) t, derivWithin c.curve (Icc 0 1) t⟫_ℝ) = _
  rw [real_inner_self_eq_norm_sq, ← mul_pow, Real.sqrt_sq]
  exact mul_nonneg (weight_pos (c.inside ht)).le (norm_nonneg _)

private theorem unique_interval : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc zero_lt_one

private theorem speed_integrable {x y : Disk} (c : SmoothPath x y) :
    IntervalIntegrable (fun t => weight (c.curve t) *
      ‖derivWithin c.curve (Icc 0 1) t‖) volume 0 1 :=
  ((weight_smooth.continuousOn.comp c.smooth.continuousOn c.inside).mul
    (c.smooth.continuousOn_derivWithin unique_interval le_rfl).norm).intervalIntegrable_of_Icc
      zero_le_one

private theorem convex_disk : Convex ℝ disk := convex_ball _ _

private def center : Disk := ⟨0, mem_disk.mpr (by simp)⟩

private def straight (x y : Disk) : SmoothPath x y where
  curve t := (1 - t) • (x : ℂ) + t • (y : ℂ)
  smooth := by fun_prop
  inside := by
    intro t ht
    exact convex_disk x.property y.property (sub_nonneg.mpr ht.2) ht.1 (by ring)
  start := by simp
  finish := by simp

private theorem dist_finite (x y : Disk) : gdist weight x y < ⊤ :=
  (iInf_le _ (straight x y)).trans_lt ENNReal.ofReal_lt_top

private theorem path_bound {x y : Disk} (c : SmoothPath x y) :
    potential y - potential x ≤ pathLength weight c := by
  let f : ℝ → ℝ := potential ∘ c.curve
  have hf : ContDiffOn ℝ 1 f (Icc 0 1) :=
    (potential_smooth.of_le (by simp)).comp c.smooth c.inside
  rw [length_eq, ← c.start, ← c.finish]
  change f 1 - f 0 ≤ _
  rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hf zero_le_one]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hf.continuousOn_derivWithin unique_interval le_rfl).intervalIntegrable_of_Icc zero_le_one)
    (speed_integrable c)
  intro t ht
  let v := derivWithin c.curve (Icc 0 1) t
  have hv : HasDerivWithinAt c.curve v (Icc 0 1) t :=
    (c.smooth.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hg := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ)).sub hv.norm_sq
  change HasDerivWithinAt (gap ∘ c.curve) (0 - 2 * ⟪c.curve t, v⟫_ℝ) (Icc 0 1) t at hg
  have hs := hg.inv (gap_pos (c.inside ht)).ne'
  change HasDerivWithinAt (scale ∘ c.curve)
    (- (0 - 2 * ⟪c.curve t, v⟫_ℝ) / gap (c.curve t) ^ 2) (Icc 0 1) t at hs
  have hd := (hs.add hs.sin).derivWithin (unique_interval t ht)
  change derivWithin f (Icc 0 1) t = _ at hd
  rw [hd]
  let z := c.curve t
  have hcos : 0 ≤ 1 + Real.cos (scale z) := by linarith [Real.neg_one_le_cos (scale z)]
  have hi : ⟪z, v⟫_ℝ ≤ ‖v‖ := calc
    _ ≤ |⟪z, v⟫_ℝ| := le_abs_self _
    _ ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (mem_disk.mp (c.inside ht)).le (norm_nonneg _)
    _ = _ := one_mul _
  calc
    _ = (2 * scale z ^ 2 * (1 + Real.cos (scale z))) * ⟪z, v⟫_ℝ := by
      simp only [scale, Function.comp_apply, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ (2 * scale z ^ 2 * (1 + Real.cos (scale z))) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ weight z * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_add_of_nonneg_right (gap_pos (c.inside ht)).le

private theorem lower_bound (x y : Disk) :
    potential y - potential x ≤ (gdist weight x y).toReal := by
  by_cases h : 0 ≤ potential y - potential x
  · have h' : ENNReal.ofReal (potential y - potential x) ≤ gdist weight x y :=
      le_iInf fun c => ENNReal.ofReal_le_ofReal (path_bound c)
    simpa [ENNReal.toReal_ofReal h] using ENNReal.toReal_mono (dist_finite x y).ne h'
  · exact (le_of_not_ge h).trans ENNReal.toReal_nonneg

private theorem circle_bound (r k : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) (hk : 0 ≤ k)
    (hw : ∀ z : ℂ, ‖z‖ = r → weight z = k)
    (x y : Disk) (hx : ‖(x : ℂ)‖ = r) (hy : ‖(y : ℂ)‖ = r) :
    (gdist weight x y).toReal ≤ k * (2 * Real.pi) := by
  let a := Complex.arg (x : ℂ)
  let b := Complex.arg (y : ℂ)
  let θ : ℝ → ℝ := fun t => a + (b - a) * t
  have hn (t : ℝ) : ‖circleMap 0 r (θ t)‖ = r := by
    rw [norm_circleMap_zero, abs_of_nonneg hr]
  let c : SmoothPath x y :=
    { curve := circleMap 0 r ∘ θ
      smooth := ((contDiff_circleMap 0 r).comp (by dsimp [θ]; fun_prop)).contDiffOn
      inside := fun t _ => mem_disk.mpr ((hn t).trans_lt hr₁)
      start := by
        simp [θ, circleMap_zero, ← hx, a, Complex.norm_mul_exp_arg_mul_I]
      finish := by
        have he : θ 1 = b := by dsimp [θ]; ring
        simp [he, circleMap_zero, ← hy, b, Complex.norm_mul_exp_arg_mul_I] }
  have hlen : pathLength weight c = k * (r * |b - a|) := by
    rw [length_eq, ← show (∫ _t in (0 : ℝ)..1, k * (r * |b - a|)) =
      k * (r * |b - a|) by simp]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hθ : HasDerivAt θ (b - a) t := by
      simpa [θ] using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    have hd : HasDerivWithinAt c.curve
        ((b - a) • (circleMap 0 r (θ t) * Complex.I)) (Icc 0 1) t :=
      ((hasDerivAt_circleMap 0 r (θ t)).scomp t hθ).hasDerivWithinAt
    change weight (c.curve t) * ‖derivWithin c.curve (Icc 0 1) t‖ = _
    rw [hd.derivWithin (unique_interval t ht)]
    change weight (circleMap 0 r (θ t)) *
      ‖(b - a) • (circleMap 0 r (θ t) * Complex.I)‖ = _
    rw [hw _ (hn t), norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, hn, mul_comm |b - a|]
  have hb : |b - a| ≤ 2 * Real.pi := by
    have h₁ := Complex.arg_le_pi (x : ℂ)
    have h₂ := Complex.neg_pi_lt_arg (x : ℂ)
    have h₃ := Complex.arg_le_pi (y : ℂ)
    have h₄ := Complex.neg_pi_lt_arg (y : ℂ)
    dsimp [a, b]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hl : 0 ≤ pathLength weight c := by rw [hlen]; positivity
  calc
    _ ≤ pathLength weight c := by
      rw [← ENNReal.toReal_ofReal hl]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      unfold gdist
      exact iInf_le _ c
    _ = k * (r * |b - a|) := hlen
    _ ≤ k * (2 * Real.pi) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hr₁.le (abs_nonneg _)).trans (by simpa using hb)) hk

private def ray (v : ℂ) (t : ℝ) : ℂ := (t : ℂ) * v

private theorem ray_norm {v : ℂ} (hv : ‖v‖ = 1) (t : ℝ) :
    ‖ray v t‖ = |t| := by simp [ray, hv, Real.norm_eq_abs]

private def rayPoint (v : ℂ) (hv : ‖v‖ = 1) (t : ℝ) (ht : |t| < 1) : Disk :=
  ⟨ray v t, mem_disk.mpr ((ray_norm hv t).trans_lt ht)⟩

private theorem circle_ray (e : Disk ≃ₜ Disk) (v : ℂ) (hv : ‖v‖ = 1) (r : ℝ)
    (hr : r < 1) (hstart : ‖(e.symm (rayPoint v hv (1/2) (by norm_num)) : ℂ)‖ ≤ r) :
    ∃ x : Disk, ‖(x : ℂ)‖ = r ∧ ∃ t : ℝ, 1/2 ≤ t ∧ (e x : ℂ) = ray v t := by
  let K : Set Disk := Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) r
  have hk : IsCompact K := by
    apply Topology.IsInducing.isCompact_preimage' (f := (Subtype.val : Disk → ℂ)) Topology.IsInducing.subtypeVal
      (isCompact_closedBall _ _)
    intro z hz
    refine ⟨⟨z, mem_disk.mpr (?_ : ‖z‖ < 1)⟩, rfl⟩
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ r).trans_lt hr
  have hkn : K.Nonempty := ⟨e.symm (rayPoint v hv (1/2) (by norm_num)),
    by simpa [K, Metric.mem_closedBall, dist_zero_right] using hstart⟩
  let N : Disk → ℝ := fun x => ‖(e x : ℂ)‖
  have hN : Continuous N := (continuous_subtype_val.comp e.continuous).norm
  obtain ⟨m, hm, hmax⟩ := hk.exists_isMaxOn hkn hN.continuousOn
  have hm₁ : N m < 1 := mem_disk.mp (e m).property
  have hm₂ : 0 ≤ N m := norm_nonneg _
  let u := (1 + N m) / 2
  have hu₀ : (1/2 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu₁ : u < 1 := by dsimp [u]; linarith
  have hu₂ : N m < u := by dsimp [u]; linarith
  have habs : ∀ t ∈ Icc (1/2 : ℝ) u, |t| < 1 := by
    intro t ht
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.2.trans_lt hu₁
  let F : ℝ → ℝ := fun t => if ht : |t| < 1 then
    ‖(e.symm (rayPoint v hv t ht) : ℂ)‖ else 0
  have hF : ContinuousOn F (Icc (1/2 : ℝ) u) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : Icc (1/2 : ℝ) u → Disk := fun t => rayPoint v hv t (habs t t.property)
    have hq : Continuous q := by
      apply Continuous.subtype_mk
      change Continuous (fun t : Icc (1/2 : ℝ) u => ray v (t : ℝ))
      unfold ray
      fun_prop
    have hc : Continuous (fun t => ‖(e.symm (q t) : ℂ)‖) :=
      (continuous_subtype_val.comp (e.symm.continuous.comp hq)).norm
    convert hc using 1
    funext t
    exact dif_pos (habs t t.property)
  have hlo : F (1/2) ≤ r := by simpa only [F, dif_pos (by norm_num : |(1/2 : ℝ)| < 1)] using hstart
  have huabs : |u| < 1 := habs u ⟨hu₀, le_rfl⟩
  have hhi : r ≤ F u := by
    rw [show F u = ‖(e.symm (rayPoint v hv u huabs) : ℂ)‖ from dif_pos huabs]
    by_contra! h
    let x := e.symm (rayPoint v hv u huabs)
    have hx : x ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using h.le
    have hb := hmax hx
    have he : N x = u := by
      simp only [N, x, Homeomorph.apply_symm_apply]
      exact (ray_norm hv u).trans (abs_of_nonneg (by linarith))
    exact (not_le_of_gt hu₂) (he ▸ hb)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hu₀ hF (show r ∈ Icc (F (1/2)) (F u) from ⟨hlo, hhi⟩)
  refine ⟨e.symm (rayPoint v hv t (habs t ht)), ?_, t, ht.1, ?_⟩
  · simpa only [F, dif_pos (habs t ht)] using he
  · rw [e.apply_symm_apply]
    rfl

private theorem large_scale (M : ℝ) :
    ∃ s : ℝ, M < s ∧ Real.cos s = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (2 * Real.pi))
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨n * (2 * Real.pi) + Real.pi,
    lt_trans ((div_lt_iff₀ hp).mp hn) (lt_add_of_pos_right _ Real.pi_pos),
    Real.cos_nat_mul_two_pi_add_pi n⟩

private theorem both_bounds (e : Disk ≃ₜ Disk) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    (∃ x y : Disk, (gdist weight x y).toReal < C * dist (e x) (e y) ^ p) ∧
    (∃ x y : Disk, C * dist (e x) (e y) ^ p < (gdist weight x y).toReal) := by
  have hpv : ‖(1 : ℂ)‖ = 1 := norm_one
  have hnv : ‖(-1 : ℂ)‖ = 1 := by simp
  let xp := e.symm (rayPoint 1 hpv (1/2) (by norm_num))
  let xn := e.symm (rayPoint (-1) hnv (1/2) (by norm_num))
  let A := max ‖(xp : ℂ)‖ ‖(xn : ℂ)‖
  have hA₁ : A < 1 := max_lt (mem_disk.mp xp.property) (mem_disk.mp xn.property)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (le_max_left _ _)
  have hA : 0 < 1 - A ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hA₁) (show 0 < 1 + A by positivity)]
  let B := C * (2 : ℝ) ^ p
  obtain ⟨s, hs, hcos⟩ := large_scale (max 1 (max (1 - A ^ 2)⁻¹ (max (2 * Real.pi / C) (B + 3))))
  have hs₁ : 1 < s := (le_max_left _ _).trans_lt hs
  have hs₀ : 0 < s := by linarith
  have hsA : (1 - A ^ 2)⁻¹ < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have hsC : 2 * Real.pi / C < s :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  have hsB : B + 3 < s :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  have hinv := (inv_lt_inv₀ hs₀ (inv_pos.mpr hA)).2 hsA
  rw [inv_inv] at hinv
  let r := Real.sqrt (1 - s⁻¹)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - s⁻¹ := by
    exact Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs₁.le))
  have hr₁ : r < 1 := by
    nlinarith [inv_pos.mpr hs₀]
  have hrA : A ≤ r := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < A + r by linarith)]
  obtain ⟨x, hx, t, ht, hxt⟩ := circle_ray e 1 hpv r hr₁ ((le_max_left _ _).trans hrA : ‖(xp : ℂ)‖ ≤ r)
  obtain ⟨y, hy, u, hu, hyu⟩ := circle_ray e (-1) hnv r hr₁ ((le_max_right _ _).trans hrA : ‖(xn : ℂ)‖ ≤ r)
  have hgap (z : ℂ) (hz : ‖z‖ = r) : gap z = s⁻¹ := by
    simp [gap, hz, hr_sq]
  have hscale (z : ℂ) (hz : ‖z‖ = r) : scale z = s := by
    simp [scale, hgap z hz]
  have hw (z : ℂ) (hz : ‖z‖ = r) : weight z = s⁻¹ := by
    simp [weight, hgap z hz, hscale z hz, hcos]
  constructor
  · have hd : 1 ≤ dist (e x) (e y) := by
      change 1 ≤ dist (e x : ℂ) (e y : ℂ)
      rw [dist_eq_norm, hxt, hyu]
      have h := Complex.abs_re_le_norm (ray 1 t - ray (-1) u)
      have hre : (ray 1 t - ray (-1) u).re = t + u := by simp [ray]
      rw [hre, abs_of_nonneg (by linarith)] at h
      linarith
    have hc : s⁻¹ * (2 * Real.pi) < C := by
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hs₀]
      simpa only [mul_comm C s] using (div_lt_iff₀ hC).mp hsC
    refine ⟨x, y, (circle_bound r _ hr₀ hr₁ (inv_nonneg.mpr hs₀.le) hw x y hx hy).trans_lt
      (hc.trans_le ?_)⟩
    simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow zero_le_one hd hp.le) hC.le
  · have hd : dist (e center) (e x) ≤ 2 := by
      change dist (e center : ℂ) (e x : ℂ) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [mem_disk.mp (e center).property, mem_disk.mp (e x).property])
    have hcen : potential center ≤ 2 := by
      change scale 0 + Real.sin (scale 0) ≤ 2
      simp only [scale, gap, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, inv_one]
      linarith [Real.sin_le_one 1]
    have hpot : B < potential x - potential center := by
      unfold potential
      rw [hscale (x : ℂ) hx]
      change B < s + Real.sin s - potential center
      linarith [Real.neg_one_le_sin s]
    exact ⟨center, x, (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd hp.le) hC.le).trans_lt
        (hpot.trans_le (lower_bound center x))⟩

end OMA.Mo200790

open OMA.S_mo_200790 OMA.Mo200790 in
theorem OMA.solution : type_of% @OMA.S_mo_200790.main := by
  refine ⟨?_, weight, weight_smooth, fun _ => weight_pos, ?_,
    fun _ _ => length_eq, dist_finite, both_bounds⟩
  · let _ : ContractibleSpace Disk := convex_disk.contractibleSpace ⟨0, center.property⟩
    infer_instance
  · refine ⟨fun z => Real.log (weight z), weight_smooth.log
      (fun _ hz => (weight_pos hz).ne'), ?_⟩
    intro z hz v₁ v₂
    rw [tensor, two_mul, Real.exp_add, Real.exp_log (weight_pos hz), pow_two]
