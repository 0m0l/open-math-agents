import OMAStatements.S_mo_200790

open Set MeasureTheory OMA.S_mo_200790
open scoped ContDiff ENNReal InnerProductSpace

namespace OMA.P_mo_200790

noncomputable def gap (z : ℂ) : ℝ := 1 - ⟪z, z⟫_ℝ
noncomputable def time (z : ℂ) : ℝ := (gap z)⁻¹
noncomputable def height (z : ℂ) : ℝ := time z - Real.sin (time z)
noncomputable def weight (z : ℂ) : ℝ := gap z + 2 * (1 - Real.cos (time z)) * time z ^ 2

theorem mem_disk (z : ℂ) : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk, Metric.mem_ball, dist_zero_right]

theorem gap_pos {z : ℂ} (hz : z ∈ disk) : 0 < gap z := by
  rw [gap, real_inner_self_eq_norm_sq]
  nlinarith [(mem_disk z).mp hz, norm_nonneg z]

theorem gap_diff : ContDiffOn ℝ ∞ gap disk :=
  contDiffOn_const.sub (contDiffOn_id.inner ℝ contDiffOn_id)

theorem time_diff : ContDiffOn ℝ ∞ time disk := gap_diff.inv fun _ hz => (gap_pos hz).ne'

theorem weight_diff : ContDiffOn ℝ ∞ weight disk :=
  gap_diff.add ((contDiffOn_const.mul (contDiffOn_const.sub time_diff.cos)).mul (time_diff.pow 2))

theorem weight_pos {z : ℂ} (hz : z ∈ disk) : 0 < weight z :=
  add_pos_of_pos_of_nonneg (gap_pos hz) (by positivity [Real.cos_le_one (time z)])

theorem length_eq {x y : Disk} (c : SmoothPath x y) :
    pathLength weight c = ∫ t in (0 : ℝ)..1, weight (c.curve t) * ‖derivWithin c.curve (Icc 0 1) t‖ := by
  unfold pathLength
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  let v := derivWithin c.curve (Icc 0 1) t
  change Real.sqrt (weight (c.curve t) ^ 2 * ⟪v, v⟫_ℝ) = weight (c.curve t) * ‖v‖
  rw [real_inner_self_eq_norm_sq, ← mul_pow, Real.sqrt_sq (by positivity [weight_pos (c.inside ht)])]

theorem fin_dist (x y : Disk) : gdist weight x y < ⊤ := by
  let c : SmoothPath x y :=
    ⟨fun t => (1 - t) • (x : ℂ) + t • (y : ℂ), by fun_prop,
      fun t ht => (convex_ball (0 : ℂ) 1) x.2 y.2 (by linarith [ht.2]) ht.1 (by ring),
      by simp, by simp⟩
  exact (iInf_le _ c).trans_lt ENNReal.ofReal_lt_top

theorem height_le_length {x y : Disk} (c : SmoothPath x y) :
    height y - height x ≤ pathLength weight c := by
  let s := Icc (0 : ℝ) 1
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hf : ContDiffOn ℝ 1 (height ∘ c.curve) s :=
    ((time_diff.sub time_diff.sin).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp c.smooth c.inside
  have hcont : ContinuousOn (fun t => weight (c.curve t) * ‖derivWithin c.curve s t‖) s :=
    (weight_diff.continuousOn.comp c.smooth.continuousOn c.inside).mul
      (c.smooth.derivWithin hu (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.norm
  rw [length_eq, ← c.finish, ← c.start]
  change (height ∘ c.curve) 1 - (height ∘ c.curve) 0 ≤ _
  rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hf zero_le_one]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hf.derivWithin hu (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.intervalIntegrable_of_Icc zero_le_one)
    (hcont.intervalIntegrable_of_Icc zero_le_one) ?_
  intro t ht
  let z := c.curve t
  let v := derivWithin c.curve s t
  have hc : HasDerivWithinAt c.curve v s t :=
    (c.smooth.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hg := HasDerivWithinAt.const_sub (1 : ℝ) (hc.inner ℝ hc)
  have hi := hg.inv (show gap z ≠ 0 from (gap_pos (c.inside ht)).ne')
  have hh : HasDerivWithinAt (height ∘ c.curve) _ s t := hi.sub hi.sin
  change derivWithin (height ∘ c.curve) s t ≤ weight z * ‖v‖
  rw [hh.derivWithin (hu t ht)]
  have hnorm := (mem_disk z).mp (c.inside ht)
  have hb (a b : ℂ) := abs_real_inner_le_norm a b
  have hB : ⟪z, v⟫_ℝ + ⟪v, z⟫_ℝ ≤ 2 * ‖v‖ := by
    nlinarith [le_abs_self ⟪z, v⟫_ℝ, le_abs_self ⟪v, z⟫_ℝ, hb z v, hb v z,
      mul_nonneg (sub_nonneg.mpr hnorm.le) (norm_nonneg v)]
  have hfactor : 0 ≤ (1 - Real.cos (time z)) * time z ^ 2 := by
    positivity [Real.cos_le_one (time z)]
  change - (-(⟪z, v⟫_ℝ + ⟪v, z⟫_ℝ)) / gap z ^ 2 -
    Real.cos (time z) * (- (-(⟪z, v⟫_ℝ + ⟪v, z⟫_ℝ)) / gap z ^ 2) ≤ weight z * ‖v‖
  simp only [neg_neg, div_eq_mul_inv, ← inv_pow]
  rw [show (gap z)⁻¹ = time z from rfl]
  unfold weight
  nlinarith [mul_le_mul_of_nonneg_right hB hfactor,
    mul_nonneg (gap_pos (c.inside ht)).le (norm_nonneg v)]

theorem short_circle {x y : Disk} {r : ℝ} (hr : 0 ≤ r)
    (hx : ‖(x : ℂ)‖ = r) (hy : ‖(y : ℂ)‖ = r) (hc : Real.cos (time x) = 1) :
    (gdist weight x y).toReal ≤ (1 - r ^ 2) * (2 * Real.pi) := by
  let a := Complex.arg x
  let b := Complex.arg y
  let c : SmoothPath x y :=
    ⟨fun t => circleMap 0 r (a + (b - a) * t),
      (contDiff_circleMap 0 r).comp (by fun_prop) |>.contDiffOn,
      fun t _ => (mem_disk _).mpr (by rw [norm_circleMap_zero, abs_of_nonneg hr, ← hx]; exact (mem_disk _).mp x.2),
      by simpa [circleMap, a, ← hx] using Complex.norm_mul_exp_arg_mul_I (x : ℂ),
      by simpa [circleMap, b, ← hy] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)⟩
  have hlen : pathLength weight c = (1 - r ^ 2) * (r * |b - a|) := by
    rw [length_eq]
    have he : ∀ t ∈ Icc (0 : ℝ) 1, weight (c.curve t) * ‖derivWithin c.curve (Icc 0 1) t‖ =
        (1 - r ^ 2) * (r * |b - a|) := by
      intro t ht
      have ha : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
        simpa only [mul_one, id_eq] using (((hasDerivAt_id t).const_mul (b - a)).const_add a)
      have hd := (hasDerivAt_circleMap 0 r (a + (b - a) * t)).scomp t ha
      have hdc : HasDerivAt c.curve _ t := hd
      rw [hdc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      have hg : gap (c.curve t) = gap x := by
        simp [gap, real_inner_self_eq_norm_sq, c, hx, norm_circleMap_zero, abs_of_nonneg hr]
      have hw : weight (c.curve t) = 1 - r ^ 2 := by
        unfold weight
        rw [show time (c.curve t) = time x from congrArg Inv.inv hg, hc]
        simp only [sub_self, mul_zero, zero_mul, add_zero]
        rw [hg, gap, real_inner_self_eq_norm_sq, hx]
      simp only [hw, norm_smul, norm_mul, norm_circleMap_zero, abs_of_nonneg hr, Complex.norm_I, mul_one, Real.norm_eq_abs]
      ring
    calc
      _ = ∫ _ in (0 : ℝ)..1, (1 - r ^ 2) * (r * |b - a|) :=
        intervalIntegral.integral_congr fun t ht => he t (by rwa [uIcc_of_le zero_le_one] at ht)
      _ = _ := by simp [intervalIntegral.integral_const]
  have hr₁ : r < 1 := hx ▸ (mem_disk _).mp x.2
  have hab : |b - a| ≤ 2 * Real.pi :=
    (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi (x : ℂ), Complex.abs_arg_le_pi (y : ℂ)])
  have hnonneg : 0 ≤ (1 - r ^ 2) * (r * |b - a|) := by positivity [show 0 ≤ 1 - r ^ 2 by nlinarith]
  apply (ENNReal.toReal_le_of_le_ofReal hnonneg (hlen ▸ iInf_le _ c)).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hr₁.le).trans hab) (by nlinarith)

noncomputable def halfPoint (u : ℂ) (hu : ‖u‖ = 1) : Disk :=
  ⟨(1 / 2 : ℝ) • u, (mem_disk _).mpr (by rw [norm_smul, hu, mul_one]; norm_num)⟩

theorem separated (e : Disk ≃ₜ Disk) {r : ℝ} (hr₁ : r < 1)
    (hr : ∀ u : ℂ, ∀ hu : ‖u‖ = 1, (u = 1 ∨ u = -1) →
      ‖(e.symm (halfPoint u hu) : ℂ)‖ ≤ r) :
    ∃ x y : Disk, ‖(x : ℂ)‖ = r ∧ ‖(y : ℂ)‖ = r ∧ 1 ≤ dist (e x) (e y) := by
  let K : Set Disk := {x | ‖(x : ℂ)‖ ≤ r}
  have hK : IsCompact K := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert isCompact_closedBall (0 : ℂ) r using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖(x : ℂ)‖ ≤ r at hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    · intro hz
      have h : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact ⟨⟨z, (mem_disk _).mpr (h.trans_lt hr₁)⟩, h, rfl⟩
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨e.symm (halfPoint 1 (by simp)), hr 1 (by simp) (Or.inl rfl)⟩
    (e.continuous.subtype_val.norm.continuousOn)
  let S := (max ‖(e m : ℂ)‖ (1 / 2) + 1) / 2
  have hmax₁ : max ‖(e m : ℂ)‖ (1 / 2) < 1 := max_lt ((mem_disk _).mp (e m).2) (by norm_num)
  have hS₁ : S < 1 := by dsimp [S]; linarith
  have hS₀ : 1 / 2 < S := by dsimp [S]; linarith [le_max_right ‖(e m : ℂ)‖ (1 / 2)]
  have hit (u : ℂ) (hu : ‖u‖ = 1) (hsign : u = 1 ∨ u = -1) :
      ∃ x : Disk, ‖(x : ℂ)‖ = r ∧ ∃ t ∈ Icc (1 / 2 : ℝ) S, (e x : ℂ) = t • u := by
    let clamp (t : ℝ) := min S (max 0 t)
    have hb (t : ℝ) : clamp t • u ∈ disk := by
      have hn : 0 ≤ clamp t := le_min (by linarith) (le_max_left _ _)
      rw [mem_disk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, hu, mul_one]
      exact (min_le_left _ _).trans_lt hS₁
    let q (t : ℝ) : Disk := ⟨clamp t • u, hb t⟩
    have hq : Continuous q := Continuous.subtype_mk (by dsimp [clamp]; fun_prop) _
    have h0 : q (1 / 2) = halfPoint u hu := Subtype.ext (by change clamp (1 / 2) • u = (1 / 2 : ℝ) • u; congr 1; unfold clamp; rw [max_eq_right (by norm_num), min_eq_right hS₀.le])
    have hS : (q S : ℂ) = S • u := by simp [q, clamp, max_eq_right (show 0 ≤ S by linarith)]
    have hf : r ≤ ‖(e.symm (q S) : ℂ)‖ := by
      by_contra! hn
      have hm' := hmax (show e.symm (q S) ∈ K from hn.le)
      simp [hS, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < S by linarith), hu] at hm'
      dsimp [S] at hm'
      linarith [le_max_left ‖(e m : ℂ)‖ (1 / 2)]
    obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hS₀.le
      (e.symm.continuous.comp hq |>.subtype_val.norm.continuousOn)
      (show r ∈ Icc ‖(e.symm (q (1 / 2)) : ℂ)‖ ‖(e.symm (q S) : ℂ)‖ from ⟨by rw [h0]; exact hr u hu hsign, hf⟩)
    exact ⟨e.symm (q t), hrt, t, ht, by simp [q, clamp, min_eq_right ht.2, max_eq_right (show 0 ≤ t by linarith [ht.1])]⟩
  obtain ⟨x, hx, t, ht, hxt⟩ := hit 1 (by simp) (Or.inl rfl)
  obtain ⟨y, hy, v, hv, hyv⟩ := hit (-1) (by simp) (Or.inr rfl)
  exact ⟨x, y, hx, hy, by
    rw [Subtype.dist_eq, dist_eq_norm, hxt, hyv]
    simpa [Complex.real_smul, ← Complex.ofReal_add, abs_of_nonneg (show 0 ≤ t + v by linarith [ht.1, hv.1])] using
      (show 1 ≤ t + v by linarith [ht.1, hv.1])⟩

end OMA.P_mo_200790

open OMA.P_mo_200790

theorem OMA.solution : type_of% @OMA.S_mo_200790.main := by
  let o : Disk := ⟨0, (mem_disk _).2 (by simp)⟩
  letI : ContractibleSpace Disk := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, o.2⟩
  refine ⟨inferInstance, weight, weight_diff, fun _ hz => weight_pos hz,
    ⟨fun z => Real.log (weight z), weight_diff.log (fun _ hz => (weight_pos hz).ne'), ?_⟩,
    fun _ _ c => length_eq c, fin_dist, ?_⟩
  · intro z hz v u
    rw [tensor, two_mul, Real.exp_add, Real.exp_log (weight_pos hz), pow_two]
  intro e C p hC hp
  let U := e.symm (halfPoint 1 (by simp))
  let V := e.symm (halfPoint (-1) (by simp))
  let B := max (max (time U) (time V)) (max (2 * Real.pi / C) (max 1 (height o + C * (2 : ℝ) ^ p)))
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * Real.pi))
  let A : ℝ := n * (2 * Real.pi)
  have hA : B < A := (div_lt_iff₀ Real.two_pi_pos).mp hn
  have hA₁ : 1 < A := by dsimp [B] at hA; grind only [lt_max_iff, le_max_left, le_max_right]
  have hA₀ : 0 < A := by linarith
  let r := Real.sqrt (1 - A⁻¹)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = 1 - A⁻¹ := Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ hA₁.le))
  have hr₁ : r < 1 := by nlinarith [inv_pos.mpr hA₀]
  have htime {z : Disk} (hz : ‖(z : ℂ)‖ = r) : time z = A := by
    simp [time, gap, real_inner_self_eq_norm_sq, hz, hr₂]
  have hinside {z : Disk} (hz : time z < A) : ‖(z : ℂ)‖ ≤ r := by
    have hh : A⁻¹ < gap z := by
      simpa [time] using (inv_lt_inv₀ hA₀ (inv_pos.mpr (gap_pos z.2))).2 hz
    rw [gap, real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (z : ℂ)]
  obtain ⟨x, y, hx, hy, hsep⟩ := separated e hr₁ (by
    rintro u hu (rfl | rfl)
    · exact hinside ((le_max_left _ _).trans (le_max_left _ _) |>.trans_lt hA)
    · exact hinside ((le_max_right _ _).trans (le_max_left _ _) |>.trans_lt hA))
  refine ⟨⟨x, y, ?_⟩, ⟨o, x, ?_⟩⟩
  · have hc : Real.cos (time x) = 1 := by rw [htime hx]; exact Real.cos_nat_mul_two_pi n
    have hsmall : (1 - r ^ 2) * (2 * Real.pi) < C := by
      have hh : 2 * Real.pi / C < A := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hA
      rw [hr₂, sub_sub_cancel, inv_mul_eq_div]
      exact (div_lt_iff₀ hA₀).mpr (by linarith [(div_lt_iff₀ hC).mp hh])
    calc
      _ ≤ _ := short_circle hr hx hy hc
      _ < C := hsmall
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_rpow zero_le_one hsep hp.le) hC.le
  · have hs : Real.sin (time x) = 0 := by
      rw [htime hx, show A = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    have hxA : height x = A := by rw [height, hs, sub_zero, htime hx]
    have hd : dist (e o) (e x) ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(mem_disk _).mp (e o).2, (mem_disk _).mp (e x).2])
    have hlower : height x - height o ≤ (gdist weight o x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (fin_dist o x).ne).mp
        (le_iInf fun c => ENNReal.ofReal_le_ofReal (height_le_length c))
    have hlarge : height o + C * (2 : ℝ) ^ p < A :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hA
    calc
      _ ≤ C * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hp.le) hC.le
      _ < height x - height o := by rw [hxA]; linarith
      _ ≤ _ := hlower
