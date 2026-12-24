import OMAStatements.S_mo_414836

namespace OMA.S_mo_414836

open MeasureTheory Metric Set Filter Topology

/-! Counterexample: two unit circles in the plane tangent at the origin. The overlap of their
tubes near the tangency point has area of order `t^(3/2)`, so the tube volume is not a
polynomial in `t`. -/

lemma dist_coord (q c : E 2) : dist q c = √((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The open tube around a circle is an annulus. -/
lemma thick_sphere (c : E 2) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    thickening t (sphere c 1) = ball c (1 + t) \ closedBall c (1 - t) := by
  ext q
  simp only [mem_thickening_iff, mem_sphere, mem_diff, mem_ball, mem_closedBall, not_le]
  constructor
  · rintro ⟨z, hz, hqz⟩
    have h1 := dist_triangle q z c
    have h2 := dist_triangle z q c
    rw [dist_comm z q] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hq : q ≠ c := by
      intro h
      rw [h, dist_self] at h2
      linarith
    have hpos : 0 < ‖q - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
    rw [dist_eq_norm] at h1 h2
    refine ⟨c + ‖q - c‖⁻¹ • (q - c), ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm]
      have e1 : q - (c + ‖q - c‖⁻¹ • (q - c)) = (1 - ‖q - c‖⁻¹) • (q - c) := by
        rw [sub_smul, one_smul]; abel
      have e2 : (1 - ‖q - c‖⁻¹) * ‖q - c‖ = ‖q - c‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      have e3 : |1 - ‖q - c‖⁻¹| * ‖q - c‖ = |‖q - c‖ - 1| := by
        rw [← e2, abs_mul, abs_of_pos hpos]
      rw [e1, norm_smul, Real.norm_eq_abs, e3, abs_lt]
      constructor <;> linarith

lemma thick_fin (c : E 2) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    volume (thickening t (sphere c 1)) ≠ ⊤ := by
  rw [thick_sphere c t ht0 ht1]
  exact ((measure_mono diff_subset).trans_lt measure_ball_lt_top).ne

lemma vol_annulus (c : E 2) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    volume.real (thickening t (sphere c 1)) = 4 * Real.pi * t := by
  rw [thick_sphere c t ht0 ht1, measureReal_sdiff (closedBall_subset_ball (by linarith))
    measurableSet_closedBall measure_ball_lt_top.ne]
  simp only [measureReal_def, EuclideanSpace.volume_ball_fin_two,
    EuclideanSpace.volume_closedBall_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 + t by linarith),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 - t by linarith),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma vol_rect (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {q : E 2 | |q 0| < a ∧ |q 1| < b} = ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 * b) := by
  have hS : {q : E 2 | |q 0| < a ∧ |q 1| < b} =
      (WithLp.ofLp : E 2 → (Fin 2 → ℝ)) ⁻¹'
        (Set.univ.pi fun i => Ioo (-(![a, b] i)) (![a, b] i)) := by
    ext q
    simp [Fin.forall_fin_two, abs_lt]
  rw [hS, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo]
  congr 1 <;> congr 1 <;> ring

lemma vol_rect_real (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real {q : E 2 | |q 0| < a ∧ |q 1| < b} = (2 * a) * (2 * b) := by
  rw [measureReal_def, vol_rect a b ha hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

lemma vol_rect_fin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {q : E 2 | |q 0| < a ∧ |q 1| < b} ≠ ⊤ := by
  rw [vol_rect a b ha hb]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma overlap_bounds (c1 c2 : E 2) (h10 : c1 0 = 0) (h11 : c1 1 = 1) (h20 : c2 0 = 0)
    (h21 : c2 1 = -1) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    t * √t ≤ volume.real (thickening t (sphere c1 1) ∩ thickening t (sphere c2 1)) ∧
    volume.real (thickening t (sphere c1 1) ∩ thickening t (sphere c2 1)) ≤ 8 * (t * √t) := by
  have hfin : volume (thickening t (sphere c1 1) ∩ thickening t (sphere c2 1)) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (thick_fin c1 t ht0 ht1).lt_top).ne
  rw [thick_sphere c1 t ht0 ht1, thick_sphere c2 t ht0 ht1] at hfin ⊢
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  constructor
  · have hsub : {q : E 2 | |q 0| < √t / 2 ∧ |q 1| < t / 2} ⊆
        (ball c1 (1 + t) \ closedBall c1 (1 - t)) ∩ (ball c2 (1 + t) \ closedBall c2 (1 - t)) := by
      rintro q ⟨hq0, hq1⟩
      have m0 : |q 0| * |q 0| < (√t / 2) * (√t / 2) := mul_self_lt_mul_self (abs_nonneg _) hq0
      have a0 : q 0 ^ 2 < t / 4 := by nlinarith [sq_abs (q 0)]
      rw [abs_lt] at hq1
      obtain ⟨hq1a, hq1b⟩ := hq1
      simp only [mem_inter_iff, mem_diff, mem_ball, mem_closedBall, not_le, dist_coord, h10, h11,
        h20, h21]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Real.sqrt_lt' (by linarith)]; nlinarith
      · rw [Real.lt_sqrt (by linarith)]; nlinarith
      · rw [Real.sqrt_lt' (by linarith)]; nlinarith
      · rw [Real.lt_sqrt (by linarith)]; nlinarith
    have h := measureReal_mono hsub hfin
    rw [vol_rect_real _ _ (by positivity) (by positivity)] at h
    nlinarith
  · have hsub : (ball c1 (1 + t) \ closedBall c1 (1 - t)) ∩ (ball c2 (1 + t) \ closedBall c2 (1 - t))
        ⊆ {q : E 2 | |q 0| < 2 * √t ∧ |q 1| < t} := by
      rintro q ⟨⟨hq1, -⟩, hq2, -⟩
      simp only [mem_ball, dist_coord, h10, h11, h20, h21] at hq1 hq2
      rw [Real.sqrt_lt' (by linarith)] at hq1 hq2
      have hlo : -t < q 1 := by
        by_contra hcon
        push_neg at hcon
        nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ 1 - q 1) 2,
          sq_nonneg (q 0)]
      have hhi : q 1 < t := by
        by_contra hcon
        push_neg at hcon
        nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 + t) (by linarith : 1 + t ≤ q 1 + 1) 2,
          sq_nonneg (q 0)]
      have a0 : q 0 ^ 2 < (2 * √t) ^ 2 := by nlinarith [sq_nonneg (q 1)]
      exact ⟨abs_lt_of_sq_lt_sq a0 (by positivity), abs_lt.mpr ⟨hlo, hhi⟩⟩
    have h := measureReal_mono hsub (vol_rect_fin _ _ (by positivity) (by positivity))
    rw [vol_rect_real _ _ (by positivity) (by positivity)] at h
    nlinarith

lemma tube_identity (c1 c2 : E 2) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    volume.real (thickening t (sphere c1 1 ∪ sphere c2 1)) +
      volume.real (thickening t (sphere c1 1) ∩ thickening t (sphere c2 1)) =
      8 * Real.pi * t := by
  rw [thickening_union, measureReal_union_add_inter isOpen_thickening.measurableSet
    (thick_fin c1 t ht0 ht1) (thick_fin c2 t ht0 ht1), vol_annulus c1 t ht0 ht1,
    vol_annulus c2 t ht0 ht1]
  ring

lemma eval_zero_eq_zero (g : Polynomial ℝ) (δ C : ℝ) (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo 0 δ, |g.eval t| ≤ C * √t) : g.eval 0 = 0 := by
  have h1 : Tendsto (fun t => |g.eval t|) (𝓝[>] (0:ℝ)) (𝓝 (|g.eval 0|)) :=
    ((continuous_abs.comp g.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => C * √t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => C) (𝓝 0) (𝓝 C)).mul
      (Real.continuous_sqrt.tendsto (0:ℝ)))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [Real.sqrt_zero, mul_zero] at this
    exact this
  have h3 : (fun t => |g.eval t|) ≤ᶠ[𝓝[>] (0:ℝ)] fun t => C * √t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using h t ht
  have := le_of_tendsto_of_tendsto h1 h2 h3
  exact abs_nonpos_iff.mp this

lemma no_poly (r : Polynomial ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ t ∈ Ioo 0 δ, t * √t ≤ r.eval t ∧ r.eval t ≤ 8 * (t * √t)) : False := by
  have hr0 : r.eval 0 = 0 := by
    apply eval_zero_eq_zero r δ 8 hδ
    intro t ht
    obtain ⟨h1, h2⟩ := h t ht
    have hs : 0 ≤ √t := Real.sqrt_nonneg t
    have hts : t * √t ≤ √t := mul_le_of_le_one_left hs (ht.2.trans_le hδ1).le
    have ht0 : 0 ≤ t * √t := mul_nonneg ht.1.le hs
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨q, hq⟩ : Polynomial.X ∣ r := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hr0
  have hq_eval : ∀ t, r.eval t = t * q.eval t := by
    intro t; rw [hq, Polynomial.eval_mul, Polynomial.eval_X]
  have hq0 : q.eval 0 = 0 := by
    apply eval_zero_eq_zero q δ 8 hδ
    intro t ht
    obtain ⟨h1, h2⟩ := h t ht
    rw [hq_eval] at h1 h2
    have ht0 : 0 < t := ht.1
    have a1 : √t ≤ q.eval t := le_of_mul_le_mul_left h1 ht0
    have a2 : q.eval t ≤ 8 * √t :=
      le_of_mul_le_mul_left (by linarith : t * q.eval t ≤ t * (8 * √t)) ht0
    have hs : 0 ≤ √t := Real.sqrt_nonneg t
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨q2, hq2⟩ : Polynomial.X ∣ q := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hq0
  have hq2_eval : ∀ t, q.eval t = t * q2.eval t := by
    intro t; rw [hq2, Polynomial.eval_mul, Polynomial.eval_X]
  have hlow : ∀ t ∈ Ioo 0 δ, 1 ≤ √t * q2.eval t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1 := (h t ht).1
    rw [hq_eval, hq2_eval] at h1
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hst : √t * √t = t := Real.mul_self_sqrt ht0.le
    have a : √t ≤ t * q2.eval t := le_of_mul_le_mul_left h1 ht0
    by_contra hcon
    push_neg at hcon
    have b := mul_lt_mul_of_pos_left hcon hs
    have e : √t * (√t * q2.eval t) = t * q2.eval t := by rw [← mul_assoc, hst]
    linarith
  have htend : Tendsto (fun t => √t * q2.eval t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto (0:ℝ)).mul (q2.continuous.tendsto (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [Real.sqrt_zero, zero_mul] at this
    exact this
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ √t * q2.eval t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using hlow t ht
  have := ge_of_tendsto htend hev
  linarith

/-! Stratification of the two tangent circles. -/

lemma tangent_mem (c x w : E 2) (hx : x ∈ sphere c 1) (hw : inner ℝ w (x - c) = 0) :
    w ∈ tangentConeAt ℝ (sphere c 1) x := by
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem_tangentConeAt (subset_closure hx)
  have ha0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu1 : ‖x - c‖ = 1 := by rw [← dist_eq_norm]; exact hx
  have hγ : HasDerivAt (fun s : ℝ => c + (Real.cos (s * ‖w‖) • (x - c) +
      (Real.sin (s * ‖w‖) / ‖w‖) • w))
      ((-Real.sin (0 * ‖w‖) * (1 * ‖w‖)) • (x - c) +
        (Real.cos (0 * ‖w‖) * (1 * ‖w‖) / ‖w‖) • w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * ‖w‖) (1 * ‖w‖) 0 := (hasDerivAt_id 0).mul_const ‖w‖
    exact ((h1.cos.smul_const (x - c)).add ((h1.sin.div_const ‖w‖).smul_const w)).const_add c
  have hder : (-Real.sin (0 * ‖w‖) * (1 * ‖w‖)) • (x - c) +
      (Real.cos (0 * ‖w‖) * (1 * ‖w‖) / ‖w‖) • w = w := by
    simp [ha0.ne']
  rw [hder] at hγ
  have hmaps := (hγ.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
  have h1mem : (1 : ℝ) ∈ tangentConeAt ℝ (univ : Set ℝ) 0 := by
    rw [tangentConeAt_univ]; trivial
  have hres := hmaps h1mem
  have hγ0 : c + (Real.cos (0 * ‖w‖) • (x - c) + (Real.sin (0 * ‖w‖) / ‖w‖) • w) = x := by simp
  have himg : (fun s : ℝ => c + (Real.cos (s * ‖w‖) • (x - c) +
      (Real.sin (s * ‖w‖) / ‖w‖) • w)) '' univ ⊆ sphere c 1 := by
    rintro _ ⟨s, -, rfl⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖Real.cos (s * ‖w‖) • (x - c) + (Real.sin (s * ‖w‖) / ‖w‖) • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm, hw, hu1, Real.norm_eq_abs, Real.norm_eq_abs]
      have e : (|Real.sin (s * ‖w‖) / ‖w‖| * ‖w‖) ^ 2 = Real.sin (s * ‖w‖) ^ 2 := by
        rw [mul_pow, sq_abs, div_pow]; field_simp
      rw [e, mul_one, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq (s * ‖w‖)]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  rw [hγ0] at hres
  have := tangentConeAt_mono himg hres
  simpa using this

lemma not_accPt_zero : ¬ AccPt (0 : E 2) (𝓟 {0}) := by
  intro h
  obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.mp h univ univ_mem
  exact hne hy

lemma zero_mem_closure (c w : E 2) (hc : ‖c‖ = 1) (hw0 : w ≠ 0) (hwc : inner ℝ w c = 0) :
    (0 : E 2) ∈ closure (sphere c 1 \ {0}) := by
  have h0 : (0 : E 2) ∈ sphere c 1 := by
    rw [mem_sphere, dist_eq_norm, zero_sub, norm_neg, hc]
  have hw : w ∈ tangentConeAt ℝ (sphere c 1) 0 :=
    tangent_mem c 0 w h0 (by rw [zero_sub, inner_neg_right, hwc, neg_zero])
  have hacc := AccPt.of_mem_tangentConeAt_ne_zero hw hw0
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨y, ⟨hyU, hys⟩, hy0⟩ := accPt_iff_nhds.mp hacc U hU
  exact ⟨y, hyU, hys, hy0⟩

lemma whitneyA_lemma (c : E 2) : WhitneyA (sphere c 1 \ {0}) ({0} : Set (E 2)) 0 := by
  intro v hv ε hε
  have hv0 : v = 0 := Set.mem_zero.mp (tangentConeAt_subset_zero not_accPt_zero hv)
  exact ⟨1, one_pos, fun x hx _ => ⟨0, zero_mem_tangentConeAt (subset_closure hx),
    by simp [hv0, hε]⟩⟩

lemma whitneyB_lemma (c : E 2) (hc : ‖c‖ = 1) :
    WhitneyB (sphere c 1 \ {0}) ({0} : Set (E 2)) 0 := by
  intro ε hε
  refine ⟨2 * ε, by linarith, ?_⟩
  rintro x ⟨hxs, hx0'⟩ z hz hxz hxd hzd
  rw [mem_singleton_iff] at hz
  subst hz
  have hx0 : x ≠ 0 := fun h => hx0' (mem_singleton_iff.mpr h)
  have hxs' : ‖x - c‖ = 1 := by rw [← dist_eq_norm]; exact hxs
  rw [dist_zero_right] at hxd
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hin : inner ℝ x (x - c) = ‖x‖ ^ 2 / 2 := by
    have h1 := norm_sub_sq_real x c
    rw [hxs', hc] at h1
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  refine ⟨x - inner ℝ x (x - c) • (x - c), ?_, ?_⟩
  · have hT : tangentConeAt ℝ (sphere c 1 \ {0}) x = tangentConeAt ℝ (sphere c 1) x := by
      rw [diff_eq]; exact tangentConeAt_inter_nhds (isOpen_compl_singleton.mem_nhds hx0')
    rw [hT]
    apply tangent_mem c x _ hxs
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxs']
    ring
  · rw [sub_zero, sub_sub_cancel, norm_smul, hxs', mul_one, Real.norm_eq_abs, hin,
      abs_of_nonneg (by positivity)]
    nlinarith

lemma smooth_point : IsSmoothSubmanifold 2 0 ({0} : Set (E 2)) := by
  intro x hx
  refine ⟨univ, isOpen_univ, mem_univ _, 2, fun q => q, rfl, contDiff_id.contDiffOn, ?_, ?_⟩
  · intro y _ z
    rw [fderiv_id']
    exact ⟨z, rfl⟩
  · ext y
    simp

lemma smooth_circle (c : E 2) : IsSmoothSubmanifold 2 1 (sphere c 1 \ {0}) := by
  intro x hx
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at this
  have hxc : x ≠ c := by
    intro h
    have := hx.1
    rw [h, mem_sphere, dist_self] at this
    norm_num at this
  refine ⟨{0}ᶜ ∩ {c}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton, ⟨hx.2, hxc⟩, 1,
    fun q => (‖q - c‖ ^ 2 - 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), rfl,
    ?_, ?_, ?_⟩
  · exact ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).smul
      contDiff_const).contDiffOn
  · intro y hy z
    have hyc : y ≠ c := hy.2
    have hn : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
    have hid : HasFDerivAt (fun q : E 2 => q) (ContinuousLinearMap.id ℝ (E 2)) y := hasFDerivAt_id y
    have hd := (((hid.sub_const c).norm_sq).sub_const 1).smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    rw [hd.fderiv]
    refine ⟨(z 0 / (2 * ‖y - c‖ ^ 2)) • (y - c), ?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp [ContinuousLinearMap.smulRight_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  · ext y
    simp only [mem_inter_iff, mem_diff, mem_sphere, dist_eq_norm, mem_setOf_eq, mem_compl_iff,
      smul_eq_zero, he0, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3, h4⟩, by rw [h1]; norm_num⟩
    · rintro ⟨⟨h3, h4⟩, h1⟩
      have h1' : ‖y - c‖ ^ 2 = 1 := by linarith
      have : ‖y - c‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), h1', Real.sqrt_one]
      exact ⟨⟨this, h3⟩, h3, h4⟩

lemma spheres_inter (c1 c2 q : E 2) (h10 : c1 0 = 0) (h11 : c1 1 = 1) (h20 : c2 0 = 0)
    (h21 : c2 1 = -1) (hq1 : q ∈ sphere c1 1) (hq2 : q ∈ sphere c2 1) : q = 0 := by
  rw [mem_sphere, dist_coord, h10, h11] at hq1
  rw [mem_sphere, dist_coord, h20, h21] at hq2
  have e1 : (q 0 - 0) ^ 2 + (q 1 - 1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) hq1
    simp only at this
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  have e2 : (q 0 - 0) ^ 2 + (q 1 - -1) ^ 2 = 1 := by
    have := congrArg (· ^ 2) hq2
    simp only at this
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  have hq1' : q 1 = 0 := by nlinarith
  have hq0' : q 0 = 0 := by
    have : q 0 ^ 2 = 0 := by rw [hq1'] at e1; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  ext i
  fin_cases i
  · simpa using hq0'
  · simpa using hq1'

set_option maxHeartbeats 1000000 in
lemma stratified (c1 c2 : E 2) (h10 : c1 0 = 0) (h11 : c1 1 = 1) (h20 : c2 0 = 0)
    (h21 : c2 1 = -1) : IsWhitneyStratified 2 (sphere c1 1 ∪ sphere c2 1) := by
  have hn1 : ‖c1‖ = 1 := by
    rw [← dist_zero_right, dist_coord]; simp [h10, h11]
  have hn2 : ‖c2‖ = 1 := by
    rw [← dist_zero_right, dist_coord]; simp [h20, h21]
  have w0 : (EuclideanSpace.single 0 1 : E 2) ≠ 0 := by
    intro h
    have := congrArg (fun v : E 2 => v 0) h
    simp at this
  have hw1 : inner ℝ (EuclideanSpace.single 0 1 : E 2) c1 = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [h10]
  have hw2 : inner ℝ (EuclideanSpace.single 0 1 : E 2) c2 = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [h20]
  have cl1 := zero_mem_closure c1 _ hn1 w0 hw1
  have cl2 := zero_mem_closure c2 _ hn2 w0 hw2
  have s1 : closure (sphere c1 1 \ {0}) ⊆ sphere c1 1 := closure_minimal diff_subset isClosed_sphere
  have s2 : closure (sphere c2 1 \ {0}) ⊆ sphere c2 1 := closure_minimal diff_subset isClosed_sphere
  have z1 : (0 : E 2) ∈ sphere c1 1 := by rw [mem_sphere, dist_eq_norm, zero_sub, norm_neg, hn1]
  have z2 : (0 : E 2) ∈ sphere c2 1 := by rw [mem_sphere, dist_eq_norm, zero_sub, norm_neg, hn2]
  have I : ∀ q, q ∈ sphere c1 1 → q ∈ sphere c2 1 → q = 0 :=
    fun q => spheres_inter c1 c2 q h10 h11 h20 h21
  refine ⟨3, ![{0}, sphere c1 1 \ {0}, sphere c2 1 \ {0}], ![0, 1, 1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · show Disjoint ({0} : Set (E 2)) (sphere c1 1 \ {0})
      exact Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)
    · show Disjoint ({0} : Set (E 2)) (sphere c2 1 \ {0})
      exact Set.disjoint_singleton_left.mpr (fun h => h.2 rfl)
    · show Disjoint (sphere c1 1 \ {0}) ({0} : Set (E 2))
      exact Set.disjoint_singleton_right.mpr (fun h => h.2 rfl)
    · exact (hij rfl).elim
    · show Disjoint (sphere c1 1 \ {0}) (sphere c2 1 \ {0})
      rw [Set.disjoint_left]
      rintro q ⟨hq1, hq0⟩ ⟨hq2, -⟩
      exact hq0 (I q hq1 hq2)
    · show Disjoint (sphere c2 1 \ {0}) ({0} : Set (E 2))
      exact Set.disjoint_singleton_right.mpr (fun h => h.2 rfl)
    · show Disjoint (sphere c2 1 \ {0}) (sphere c1 1 \ {0})
      rw [Set.disjoint_left]
      rintro q ⟨hq2, hq0⟩ ⟨hq1, -⟩
      exact hq0 (I q hq1 hq2)
    · exact (hij rfl).elim
  · ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · have hq : q = 0 := hi
        exact Or.inl (hq ▸ z1)
      · exact Or.inl (show q ∈ sphere c1 1 \ {0} from hi).1
      · exact Or.inr (show q ∈ sphere c2 1 \ {0} from hi).1
    · rintro (h | h)
      · by_cases hq : q = 0
        · exact ⟨0, show q ∈ ({0} : Set (E 2)) from hq⟩
        · exact ⟨1, show q ∈ sphere c1 1 \ {0} from ⟨h, hq⟩⟩
      · by_cases hq : q = 0
        · exact ⟨0, show q ∈ ({0} : Set (E 2)) from hq⟩
        · exact ⟨2, show q ∈ sphere c2 1 \ {0} from ⟨h, hq⟩⟩
  · intro i
    fin_cases i
    · exact smooth_point
    · exact smooth_circle c1
    · exact smooth_circle c2
  · intro i j hne
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, closure_singleton] at hne ⊢
    · exact subset_rfl
    · exfalso
      obtain ⟨q, hq0, -, hq⟩ := hne
      exact hq hq0
    · exfalso
      obtain ⟨q, hq0, -, hq⟩ := hne
      exact hq hq0
    · intro q hq
      rw [mem_singleton_iff] at hq
      exact hq ▸ cl1
    · exact subset_closure
    · exfalso
      obtain ⟨q, hq1, hq2, hq0⟩ := hne
      exact hq0 (I q (s1 hq1) hq2)
    · intro q hq
      rw [mem_singleton_iff] at hq
      exact hq ▸ cl2
    · exfalso
      obtain ⟨q, hq2, hq1, hq0⟩ := hne
      exact hq0 (I q hq1 (s2 hq2))
    · exact subset_closure
  · intro i j hij y hy hcl
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, closure_singleton] at hij hy hcl ⊢
    · exact (hij rfl).elim
    · exfalso
      exact hy.2 hcl
    · exfalso
      exact hy.2 hcl
    · rw [mem_singleton_iff] at hy
      subst hy
      exact ⟨whitneyA_lemma c1, whitneyB_lemma c1 hn1⟩
    · exact (hij rfl).elim
    · exfalso
      exact hy.2 (I y (s1 hcl) hy.1)
    · rw [mem_singleton_iff] at hy
      subst hy
      exact ⟨whitneyA_lemma c2, whitneyB_lemma c2 hn2⟩
    · exfalso
      exact hy.2 (I y hy.1 (s2 hcl))
    · exact (hij rfl).elim

/-- Part (1): the two tangent circles refute any polynomial tube formula. -/
lemma part1 : ¬ ∀ (n : ℕ) (X : Set (E n)), IsCompact X → IsWhitneyStratified n X →
      ∃ ε > (0 : ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) ε, (volume (Metric.thickening t X)).toReal = p.eval t := by
  intro hmain
  have key : ∀ c1 c2 : E 2, c1 0 = 0 → c1 1 = 1 → c2 0 = 0 → c2 1 = -1 → False := by
    intro c1 c2 h10 h11 h20 h21
    obtain ⟨ε, hε, p, -, hp⟩ := hmain 2 (Metric.sphere c1 1 ∪ Metric.sphere c2 1)
      ((isCompact_sphere _ _).union (isCompact_sphere _ _)) (stratified c1 c2 h10 h11 h20 h21)
    apply no_poly (Polynomial.C (8 * Real.pi) * Polynomial.X - p) (min ε (1 / 2))
      (lt_min hε (by norm_num)) ((min_le_right _ _).trans (by norm_num))
    intro t ht
    have ht0 : 0 < t := ht.1
    have htε : t < ε := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by norm_num))
    have hV : MeasureTheory.volume.real (Metric.thickening t (Metric.sphere c1 1 ∪ Metric.sphere c2 1))
        = p.eval t := hp t ⟨ht0, htε⟩
    have hk := tube_identity c1 c2 t ht0 ht1
    have hb := overlap_bounds c1 c2 h10 h11 h20 h21 t ht0 ht1
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    constructor <;> linarith [hb.1, hb.2]
  exact key (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![0, -1]) (by simp) (by simp) (by simp)
    (by simp)

/-- First-order condition: a nearest point `p ∈ S` to `y` sees `y - p` in the polar of the
positive tangent cone. -/
lemma inner_nonpos_of_nearest {n : ℕ} (S : Set (E n)) (y p : E n)
    (hmin : ∀ x ∈ S, dist y p ≤ dist y x) (v : E n) (hv : v ∈ posTangentConeAt S p) :
    inner ℝ (y - p) v ≤ 0 := by
  have hloc : IsLocalMinOn (fun x : E n => ‖x - y‖ ^ 2) S p := by
    apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro x hx
    have h := hmin x hx
    rw [dist_comm y p, dist_comm y x, dist_eq_norm, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h2 : HasFDerivAt (fun x : E n => x - y) (ContinuousLinearMap.id ℝ (E n)) p :=
    (hasFDerivAt_id p).sub_const y
  have hd := h2.norm_sq
  have h3 := hloc.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hv
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul] at h3
  have e : inner ℝ (y - p) v = - inner ℝ (p - y) v := by
    rw [← inner_neg_left, neg_sub]
  linarith

/-- Every point of the open tube around a compact set has a nearest point in the set. -/
lemma exists_nearest {n : ℕ} (X : Set (E n)) (hX : IsCompact X) (t : ℝ) (y : E n)
    (hy : y ∈ Metric.thickening t X) :
    ∃ p ∈ X, dist y p < t ∧ ∀ x ∈ X, dist y p ≤ dist y x := by
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
  have hc : Continuous fun x : E n => dist y x := continuous_const.dist continuous_id
  obtain ⟨p, hp, hmin⟩ := hX.exists_isMinOn ⟨z, hz⟩ hc.continuousOn
  have hm := isMinOn_iff.mp hmin
  exact ⟨p, hp, lt_of_le_of_lt (hm z hz) hyz, fun x hx => hm x hx⟩

/-- Tangent vectors of a level-set chart lie in the kernel of the differential. -/
lemma tc_sub_ker {n m : ℕ} {S U : Set (E n)} {p : E n}
    {f : E n → EuclideanSpace ℝ (Fin m)} (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hSU : S ∩ U = {y | y ∈ U ∧ f y = 0}) (v : E n) (hv : v ∈ tangentConeAt ℝ S p) :
    fderiv ℝ f p v = 0 := by
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f p := hf.contDiffAt (hU.mem_nhds hpU)
  have hd : HasFDerivAt f (fderiv ℝ f p) p := (hcd.differentiableAt (by simp)).hasFDerivAt
  rw [← tangentConeAt_inter_nhds (hU.mem_nhds hpU)] at hv
  have h1 := hd.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have hfp : f p = 0 := by
    have h0 : p ∈ S ∩ U := ⟨hp, hpU⟩
    rw [hSU] at h0
    exact h0.2
  have himg : f '' (S ∩ U) ⊆ {f p} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hSU] at hx
    rw [Set.mem_singleton_iff, hx.2, hfp]
  have h2 := tangentConeAt_mono himg h1
  have h3 : ¬ AccPt (f p) (Filter.principal {f p}) := by
    intro h
    obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.mp h Set.univ Filter.univ_mem
    exact hne hy
  exact tangentConeAt_subset_zero h3 h2

/-- Kernel vectors of the differential are positive tangent vectors (implicit function theorem). -/
lemma ker_sub_posTangentCone {n m : ℕ} {S U : Set (E n)} {p : E n}
    {f : E n → EuclideanSpace ℝ (Fin m)} (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hsurj : Function.Surjective (fderiv ℝ f p))
    (hSU : S ∩ U = {y | y ∈ U ∧ f y = 0}) (w : E n) (hw : fderiv ℝ f p w = 0) :
    w ∈ posTangentConeAt S p := by
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f p := hf.contDiffAt (hU.mem_nhds hpU)
  have hs : HasStrictFDerivAt f (fderiv ℝ f p) p := hcd.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfp : f p = 0 := by
    have h0 : p ∈ S ∩ U := ⟨hp, hpU⟩
    rw [hSU] at h0
    exact h0.2
  have hmap := hs.map_implicitFunction_eq hr
  set φ := hs.implicitFunction f (fderiv ℝ f p) hr (f p) with hφ
  have hφ0 : φ 0 = p := hs.implicitFunction_apply_image hr
  have hder : HasFDerivAt φ (fderiv ℝ f p).ker.subtypeL 0 :=
    (hs.to_implicitFunction hr).hasFDerivAt
  let w' : (fderiv ℝ f p).ker := ⟨w, hw⟩
  let e : ℕ → (fderiv ℝ f p).ker := fun k => ((k : ℝ) + 1)⁻¹ • w'
  have he : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h1.smul_const w'
  have hce : Tendsto (fun k : ℕ => ((k : ℝ) + 1) • e k) atTop (𝓝 w') := by
    apply tendsto_const_nhds.congr
    intro k
    simp only [e, smul_smul]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  have hlim := hder.hasFDerivWithinAt.lim (s := Set.univ) he
    (Eventually.of_forall fun _ => Set.mem_univ _) hce
  simp only [zero_add, hφ0, Submodule.subtypeL_apply] at hlim
  have hφc : Tendsto (fun k => φ (e k)) atTop (𝓝 p) := by
    rw [← hφ0]
    exact hder.continuousAt.tendsto.comp he
  have hev : ∀ᶠ k in atTop, f (φ (e k)) = f p := by
    have ht : Tendsto (fun k => (f p, e k)) atTop (𝓝 (f p, (0 : (fderiv ℝ f p).ker))) :=
      tendsto_const_nhds.prodMk_nhds he
    exact ht.eventually hmap
  have hU' : ∀ᶠ k in atTop, φ (e k) ∈ U := hφc.eventually (hU.mem_nhds hpU)
  apply mem_tangentConeAt_of_seq atTop (fun k : ℕ => ((k : NNReal) + 1)) (fun k => φ (e k) - p)
  · simpa using hφc.sub_const p
  · filter_upwards [hev, hU'] with k hk1 hk2
    have hmem : p + (φ (e k) - p) ∈ S ∩ U := by
      rw [hSU, add_sub_cancel]
      exact ⟨hk2, hk1.trans hfp⟩
    exact hmem.1
  · convert hlim using 2 with k
    simp [NNReal.smul_def]

/-- The displacement from a nearest point of a stratum is normal to the stratum. -/
lemma nearest_normal {n d : ℕ} {S : Set (E n)} (hS : IsSmoothSubmanifold n d S) {y p : E n}
    (hp : p ∈ S) (hmin : ∀ x ∈ S, dist y p ≤ dist y x) : y - p ∈ normalSpace S p := by
  obtain ⟨U, hU, hpU, m, f, -, hf, hsurj, hSU⟩ := hS p hp
  have key : ∀ v ∈ tangentConeAt ℝ S p, inner ℝ (y - p) v = 0 := by
    intro v hv
    have h0 := tc_sub_ker hU hpU hp hf hSU v hv
    have h1 := inner_nonpos_of_nearest S y p hmin v
      (ker_sub_posTangentCone hU hpU hp hf (hsurj p hpU) hSU v h0)
    have h2 := inner_nonpos_of_nearest S y p hmin (-v)
      (ker_sub_posTangentCone hU hpU hp hf (hsurj p hpU) hSU (-v) (by simp [h0]))
    rw [inner_neg_right] at h2
    linarith
  have hle : tangentSpace S p ≤ (ℝ ∙ (y - p))ᗮ := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (key v hv)
  rw [normalSpace, Submodule.mem_orthogonal]
  intro u hu
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)
  rw [real_inner_comm]
  exact h

/-- The tube is covered by the normal discs of the strata. -/
lemma tube_sub {n : ℕ} (X : Set (E n)) (k : ℕ) (S : Fin k → Set (E n)) (dim : Fin k → ℕ)
    (hX : IsCompact X) (hW : IsWhitneyStratification n X k S dim) (t : ℝ) :
    Metric.thickening t X ⊆ ⋃ i, {y | ∃ p ∈ S i, ∃ ν ∈ normalSpace (S i) p, ‖ν‖ < t ∧
      y = p + ν} := by
  obtain ⟨-, hU, hsm, -, -⟩ := hW
  intro y hy
  obtain ⟨p, hpX, hpt, hmin⟩ := exists_nearest X hX t y hy
  rw [← hU] at hpX
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpX
  have hmin' : ∀ x ∈ S i, dist y p ≤ dist y x := fun x hx =>
    hmin x (hU ▸ Set.mem_iUnion.mpr ⟨i, hx⟩)
  refine Set.mem_iUnion.mpr ⟨i, p, hi, y - p, nearest_normal (hsm i) hi hmin', ?_, ?_⟩
  · rw [← dist_eq_norm]; exact hpt
  · abel

/-- Points of a `0`-dimensional stratum are isolated. -/
lemma zero_dim_isolated {n : ℕ} {S : Set (E n)} (hS : IsSmoothSubmanifold n 0 S) {p : E n}
    (hp : p ∈ S) : ∀ᶠ z in 𝓝[≠] p, z ∉ S := by
  obtain ⟨U, hU, hpU, m, f, hdm, hf, hsurj, hSU⟩ := hS p hp
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f p := hf.contDiffAt (hU.mem_nhds hpU)
  have hd : HasFDerivAt f (fderiv ℝ f p) p := (hcd.differentiableAt (by simp)).hasFDerivAt
  have hfr : Module.finrank ℝ (E n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hinj : Function.Injective (fderiv ℝ f p : E n →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr (hsurj p hpU)
  obtain ⟨C, -, hC⟩ :=
    (fderiv ℝ f p : E n →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).injective_iff_antilipschitz.mp hinj
  have hne := hd.eventually_ne (c := (0 : EuclideanSpace ℝ (Fin m))) ⟨C, hC⟩
  filter_upwards [hne, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with z hz hzU hzS
  have hmem : z ∈ S ∩ U := ⟨hzS, hzU⟩
  rw [hSU] at hmem
  exact hz hmem.2

/-- The bound for a `0`-dimensional stratum: a countable discrete set of points, each
contributing the volume of a ball. -/
lemma stratum_bound_zero {n : ℕ} (S : Set (E n)) (hS : IsSmoothSubmanifold n 0 S)
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p) (t : ℝ) :
    volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ≤
      curvatureTubeIntegral 0 S A t := by
  have hiso := fun p (hp : p ∈ S) => zero_dim_isolated hS hp
  have hdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    exact Filter.inf_principal_eq_bot.mpr (hiso x hx)
  have hcount : S.Countable :=
    (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hdisc
  have hT : ∀ p ∈ S, tangentSpace S p = ⊥ := by
    intro p hp
    have hacc : ¬ AccPt p (Filter.principal S) := by
      rw [accPt_iff_frequently_nhdsNE, Filter.not_frequently]
      exact hiso p hp
    have h0 := tangentConeAt_subset_zero (𝕜 := ℝ) hacc
    rw [tangentSpace, Submodule.span_eq_bot]
    intro v hv
    exact h0 hv
  have hN : ∀ p ∈ S, normalSpace S p = ⊤ := by
    intro p hp
    rw [normalSpace, hT p hp, Submodule.bot_orthogonal_eq_top]
  have hD : {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ⊆
      ⋃ p ∈ S, Metric.ball p t := by
    rintro y ⟨p, hp, ν, -, hν, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball]
    exact ⟨p, hp, by rw [dist_eq_norm, add_sub_cancel_left]; exact hν⟩
  have hinner : ∀ p ∈ S, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
      ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - 0]) =
      volume (Metric.ball (0 : E n) t) := by
    intro p hp
    have hsub : Subsingleton (tangentSpace S p) := by
      constructor
      intro a b
      have hle : tangentSpace S p ≤ ⊥ := (hT p hp).le
      have ha := hle a.2
      have hb := hle b.2
      rw [Submodule.mem_bot] at ha hb
      ext1
      rw [ha, hb]
    have hdet : ∀ ν, LinearMap.det (LinearMap.id - A p ν) = 1 :=
      fun ν => LinearMap.det_eq_one_of_subsingleton _
    simp only [hdet, abs_one, ENNReal.ofReal_one, hN p hp, Submodule.top_coe, Set.univ_inter,
      Nat.sub_zero]
    rw [setLIntegral_one, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  unfold curvatureTubeIntegral
  have hmeas : MeasurableSet S := hcount.measurableSet
  rw [setLIntegral_congr_fun hmeas (fun p hp => hinner p hp), setLIntegral_const,
    MeasureTheory.Measure.euclideanHausdorffMeasure_zero]
  have hS1 : μH[0] S = ∑' _ : S, (1 : ENNReal) := by
    conv_lhs => rw [← Set.biUnion_of_singleton S]
    rw [measure_biUnion hcount (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
      (fun b _ => measurableSet_singleton b)]
    simp [Measure.hausdorffMeasure_zero_singleton]
  rw [hS1]
  calc volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν}
      ≤ volume (⋃ p ∈ S, Metric.ball p t) := measure_mono hD
    _ ≤ ∑' p : S, volume (Metric.ball (p : E n) t) := measure_biUnion_le _ hcount _
    _ = ∑' _ : S, volume (Metric.ball (0 : E n) t) := by
        congr 1
        ext p
        exact Measure.addHaar_ball_center volume (p : E n) t
    _ = volume (Metric.ball (0 : E n) t) * ∑' _ : S, (1 : ENNReal) := by
        rw [← ENNReal.tsum_mul_left]
        simp only [mul_one]

/-- A full-dimensional stratum is open. -/
lemma full_dim_open {n : ℕ} {S : Set (E n)} (hS : IsSmoothSubmanifold n n S) : IsOpen S := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨U, hU, hpU, m, f, hdm, -, -, hSU⟩ := hS p hp
  have hm : m = 0 := by omega
  subst hm
  refine ⟨U, ?_, hU, hpU⟩
  intro y hy
  have hmem : y ∈ {y | y ∈ U ∧ f y = 0} := ⟨hy, Subsingleton.elim _ _⟩
  rw [← hSU] at hmem
  exact hmem.1

/-- The shape operator of an open set in the zero normal direction vanishes. -/
lemma shape_zero_of_open {n : ℕ} {S : Set (E n)} (hO : IsOpen S) {p : E n} (hp : p ∈ S)
    (A : tangentSpace S p →ₗ[ℝ] tangentSpace S p) (hA : IsShapeOperator S p 0 A) : A = 0 := by
  obtain ⟨hsym, hq⟩ := hA
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO p hp
  have hquad : ∀ u : tangentSpace S p, inner ℝ (A u : E n) (u : E n) = 0 := by
    intro u
    set c : ℝ := r / (2 * (‖(u : E n)‖ + 1)) with hc
    have hcpos : 0 < c := by positivity
    let γ : ℝ → E n := fun s => p + (c * Real.sin s) • (u : E n)
    have hγd : HasDerivAt γ ((c * Real.cos 0) • (u : E n)) 0 :=
      (((Real.hasDerivAt_sin 0).const_mul c).smul_const (u : E n)).const_add p
    have hγ2 : ContDiff ℝ 2 γ :=
      contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
    have hγS : ∀ s, γ s ∈ S := by
      intro s
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |c * Real.sin s| ≤ c := by
        rw [abs_mul, abs_of_pos hcpos]
        exact mul_le_of_le_one_right hcpos.le (Real.abs_sin_le_one s)
      have h2 : c * ‖(u : E n)‖ < r := by
        rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (u : E n)]
      calc |c * Real.sin s| * ‖(u : E n)‖ ≤ c * ‖(u : E n)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < r := h2
    have hγ0 : γ 0 = p := by simp [γ]
    have hder : deriv γ 0 = ((c • u : tangentSpace S p) : E n) := by
      rw [hγd.deriv, Real.cos_zero, mul_one]
      rfl
    have h := hq (c • u) γ hγ2 hγS hγ0 hder
    rw [inner_zero_left, map_smul, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
      inner_smul_right] at h
    have hc2 : c * c ≠ 0 := by positivity
    simp only [conj_trivial] at h
    have : c * (c * inner ℝ (A u : E n) (u : E n)) = (c * c) * inner ℝ (A u : E n) (u : E n) := by
      ring
    rw [this] at h
    exact (mul_eq_zero.mp h).resolve_left hc2
  have hbil : ∀ u w : tangentSpace S p, inner ℝ (A u : E n) (w : E n) = 0 := by
    intro u w
    have h1 := hquad (u + w)
    rw [map_add, Submodule.coe_add, Submodule.coe_add, inner_add_left, inner_add_right,
      inner_add_right, hquad u, hquad w, hsym w u] at h1
    linarith [h1, real_inner_comm (A u : E n) (w : E n)]
  refine LinearMap.ext fun u => ?_
  have h := hbil u (A u)
  rw [real_inner_self_eq_norm_sq] at h
  have h' : ‖(A u : E n)‖ = 0 := by nlinarith [norm_nonneg (A u : E n)]
  rw [LinearMap.zero_apply]
  simpa using h'

/-- The bound for a full-dimensional (open) stratum: its contribution is its volume. -/
lemma stratum_bound_full {n : ℕ} (S : Set (E n)) (hS : IsSmoothSubmanifold n n S)
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p)
    (hA : ∀ p ∈ S, ∀ ν ∈ normalSpace S p, IsShapeOperator S p ν (A p ν)) (t : ℝ) :
    volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ≤
      curvatureTubeIntegral n S A t := by
  have hO := full_dim_open hS
  have hT : ∀ p ∈ S, normalSpace S p = ⊥ := by
    intro p hp
    rw [normalSpace, tangentSpace, tangentConeAt_of_mem_nhds (hO.mem_nhds hp),
      Submodule.span_univ, Submodule.top_orthogonal_eq_bot]
  have hD : {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ⊆ S := by
    rintro y ⟨p, hp, ν, hν, -, rfl⟩
    rw [hT p hp, Submodule.mem_bot] at hν
    rw [hν, add_zero]
    exact hp
  rcases le_or_gt t 0 with ht | ht
  · have hE : {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, -, ν, -, hν, -⟩
      linarith [norm_nonneg ν]
    rw [hE, measure_empty]
    exact zero_le
  have hinner : ∀ p ∈ S, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
      ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - n]) = 1 := by
    intro p hp
    have hset : ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t) = {0} := by
      rw [hT p hp, Submodule.bot_coe]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, by rw [h, norm_zero]; exact ht⟩
    have h0 : A p 0 = 0 := shape_zero_of_open hO hp (A p 0) (hA p hp 0 (Submodule.zero_mem _))
    rw [hset, lintegral_singleton, h0, sub_zero, LinearMap.det_id, abs_one, ENNReal.ofReal_one,
      one_mul, Nat.sub_self, MeasureTheory.Measure.euclideanHausdorffMeasure_zero,
      Measure.hausdorffMeasure_zero_singleton]
  unfold curvatureTubeIntegral
  rw [setLIntegral_congr_fun hO.measurableSet (fun p hp => hinner p hp), setLIntegral_one,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_mono hD

/-- Continuity of `LinearMap.normDet` on continuous linear maps between finite-dimensional real
inner product spaces. -/
lemma continuous_normDet {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Continuous (fun f : U →L[ℝ] V => (f : U →ₗ[ℝ] V).normDet) := by
  have heq : (fun f : U →L[ℝ] V => (f : U →ₗ[ℝ] V).normDet) =
      fun f : U →L[ℝ] V => Real.sqrt ((f.adjoint ∘L f).det) := by
    ext f
    have hsq : (f : U →ₗ[ℝ] V).normDet ^ 2 = (f.adjoint ∘L f).det := by
      simpa using ContinuousLinearMap.normDet_sq f
    have hnn : 0 ≤ (f : U →ₗ[ℝ] V).normDet := LinearMap.normDet_nonneg _
    rw [← hsq, Real.sqrt_sq hnn]
  rw [heq]
  refine Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp ?_)
  have hadj : Continuous (fun f : U →L[ℝ] V => f.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hcomp : Continuous (fun p : (V →L[ℝ] U) × (U →L[ℝ] V) => p.1 ∘L p.2) :=
    (ContinuousLinearMap.compL ℝ U V U).continuous₂
  exact hcomp.comp (hadj.prodMk continuous_id)

/-- On a submersion chart, the tangent space is the kernel of the differential. -/
lemma tangentSpace_eq_ker {n m : ℕ} {S U : Set (E n)} {p : E n}
    {f : E n → EuclideanSpace ℝ (Fin m)} (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hsurj : Function.Surjective (fderiv ℝ f p))
    (hSU : S ∩ U = {y | y ∈ U ∧ f y = 0}) :
    tangentSpace S p = (fderiv ℝ f p).ker := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun v hv => tc_sub_ker hU hpU hp hf hSU v hv
  · intro w hw
    have hpos := ker_sub_posTangentCone hU hpU hp hf hsurj hSU w hw
    exact Submodule.subset_span (tangentConeAt_mono_field hpos)

/-- On a submersion chart, the normal space is the orthogonal complement of the kernel. -/
lemma normalSpace_eq_ker_orth {n m : ℕ} {S U : Set (E n)} {p : E n}
    {f : E n → EuclideanSpace ℝ (Fin m)} (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ S)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hsurj : Function.Surjective (fderiv ℝ f p))
    (hSU : S ∩ U = {y | y ∈ U ∧ f y = 0}) :
    normalSpace S p = (fderiv ℝ f p).kerᗮ := by
  rw [normalSpace, tangentSpace_eq_ker hU hpU hp hf hsurj hSU]

/-- The adjoint of a surjective continuous linear map is injective and its range is the
orthogonal complement of the kernel. -/
lemma adjoint_injective_and_range {n d m : ℕ} (hdm : d + m = n) (L : E n →L[ℝ] E m)
    (hsurj : Function.Surjective L) :
    Function.Injective L.adjoint ∧
      LinearMap.range (L.adjoint : E m →ₗ[ℝ] E n) = L.kerᗮ ∧
      Module.finrank ℝ L.ker = d ∧
      Module.finrank ℝ L.kerᗮ = m := by
  have hinj : Function.Injective L.adjoint := by
    intro y₁ y₂ hy
    have h0 : L.adjoint (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
    obtain ⟨x, hx⟩ := hsurj (y₁ - y₂)
    have hsq : inner ℝ (y₁ - y₂) (y₁ - y₂) = 0 := by
      calc inner ℝ (y₁ - y₂) (y₁ - y₂)
          = inner ℝ (L x) (y₁ - y₂) := by rw [hx]
        _ = inner ℝ x (L.adjoint (y₁ - y₂)) := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ = 0 := by rw [h0, inner_zero_right]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
  have hran_top : LinearMap.range (L : E n →ₗ[ℝ] E m) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hkr := LinearMap.finrank_range_add_finrank_ker (L : E n →ₗ[ℝ] E m)
  rw [hran_top, finrank_top, finrank_euclideanSpace, finrank_euclideanSpace,
    Fintype.card_fin, Fintype.card_fin] at hkr
  have hker : Module.finrank ℝ L.ker = d := by omega
  have horth_sum := Submodule.finrank_add_finrank_orthogonal L.ker
  rw [finrank_euclideanSpace, Fintype.card_fin] at horth_sum
  have horth : Module.finrank ℝ L.kerᗮ = m := by omega
  have hle : LinearMap.range (L.adjoint : E m →ₗ[ℝ] E n) ≤ L.kerᗮ := by
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    change inner ℝ u (L.adjoint y) = 0
    rw [ContinuousLinearMap.adjoint_inner_right, show L u = 0 from hu, inner_zero_left]
  have hfr : Module.finrank ℝ (LinearMap.range (L.adjoint : E m →ₗ[ℝ] E n)) = m := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
  have hrange : LinearMap.range (L.adjoint : E m →ₗ[ℝ] E n) = L.kerᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, horth])
  exact ⟨hinj, hrange, hker, horth⟩

/-- The canonical continuous linear equivalence `E d × E m ≃L[ℝ] E n` for `d + m = n`,
combining coordinates via `finSumFinEquiv` and preserving the Euclidean norm squared. -/
noncomputable def appendCLE {d m n : ℕ} (hdm : d + m = n) : (E d × E m) ≃L[ℝ] E n :=
  let e : Fin d ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hdm)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (fun i =>
        match e.symm i with
        | Sum.inl j => p.1 j
        | Sum.inr k => p.2 k)
      invFun := fun x =>
        (WithLp.toLp 2 (fun j => x (e (Sum.inl j))),
         WithLp.toLp 2 (fun k => x (e (Sum.inr k))))
      map_add' := fun p q => by
        ext i
        simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add]
        cases e.symm i <;> rfl
      map_smul' := fun c p => by
        ext i
        simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        cases e.symm i <;> rfl
      left_inv := fun p => by
        ext j
        · simp
        · simp
      right_inv := fun x => by
        ext i
        simp only [PiLp.toLp_apply]
        generalize h : e.symm i = s
        have hi : e s = i := by rw [← h, Equiv.apply_symm_apply]
        cases s <;> simp [hi] }

lemma appendCLE_norm_sq {d m n : ℕ} (hdm : d + m = n) (u : E d) (w : E m) :
    ‖appendCLE hdm (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  let e : Fin d ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hdm)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [appendCLE, e]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [appendCLE, e]

lemma measurePreserving_appendCLE {d m n : ℕ} (hdm : d + m = n) :
    MeasurePreserving (appendCLE hdm) (volume.prod volume) volume := by
  have hmeas : Measurable (appendCLE hdm) := (appendCLE hdm).continuous.measurable
  refine ⟨hmeas, ?_⟩
  let μ : Measure (E n) := (volume.prod volume).map (appendCLE hdm)
  have hadd : μ.IsAddLeftInvariant := by
    constructor
    intro a
    rw [Measure.map_map (measurable_const_add a) hmeas]
    have hcomp : ((fun x => a + x) ∘ appendCLE hdm) =
        (appendCLE hdm) ∘ (fun x : E d × E m => (appendCLE hdm).symm a + x) := by
      ext x
      simp [map_add]
    rw [hcomp, ← Measure.map_map hmeas (measurable_const_add _)]
    have hinv : Measure.map (fun x : E d × E m => (appendCLE hdm).symm a + x)
        (volume.prod volume) = volume.prod volume :=
      (MeasureTheory.measurePreserving_add_left (volume.prod volume) ((appendCLE hdm).symm a)).map_eq
    rw [hinv]
  have hcube : ∀ k : ℕ, volume ((WithLp.ofLp : E k → (Fin k → ℝ)) ⁻¹'
      Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) = 1 := by
    intro k
    rw [(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    simp [Real.volume_Icc]
  let Q : ∀ k : ℕ, Set (E k) := fun k =>
    (WithLp.ofLp : E k → (Fin k → ℝ)) ⁻¹' Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hQmeas : ∀ k : ℕ, MeasurableSet (Q k) := fun k =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
  have hpre : appendCLE hdm ⁻¹' (Q n) = Q d ×ˢ Q m := by
    ext ⟨u, w⟩
    simp only [Q, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_Icc]
    let e : Fin d ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hdm)
    constructor
    · intro h
      refine ⟨fun j => ?_, fun k => ?_⟩
      · have hj := h (e (Sum.inl j))
        simpa [appendCLE, e] using hj
      · have hk := h (e (Sum.inr k))
        simpa [appendCLE, e] using hk
    · rintro ⟨hu, hw⟩ i
      change 0 ≤ (match e.symm i with | Sum.inl j => u j | Sum.inr k => w k) ∧
        (match e.symm i with | Sum.inl j => u j | Sum.inr k => w k) ≤ 1
      cases e.symm i with
      | inl j => exact hu j
      | inr k => exact hw k
  have hμQ : μ (Q n) = 1 := by
    rw [Measure.map_apply hmeas (hQmeas n), hpre, Measure.prod_prod, hcube d, hcube m, mul_one]
  have hfin_comp : IsFiniteMeasureOnCompacts μ := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply hmeas hK.measurableSet]
    exact ((appendCLE hdm).toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure (E n))
  have hval := congrArg (fun ν : Measure (E n) => ν (Q n)) hsmul
  have hvolQ : volume (Q n) = 1 := hcube n
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hμQ, hvolQ, mul_one] at hval
  have hfac : Measure.addHaarScalarFactor μ volume = 1 := ENNReal.coe_eq_one.mp hval.symm
  change μ = volume
  rw [hsmul, hfac, one_smul]

/-- Absolute determinant of a block lower-triangular linear endomorphism of `E n` with respect
to an orthogonal splitting `E n = T ⊕⊥ Tᗮ`. -/
lemma abs_det_block_lower {d m n : ℕ} (hdm : d + m = n) (T : Submodule ℝ (E n))
    (hT : Module.finrank ℝ T = d) (L : E n →ₗ[ℝ] E n)
    (B₁ : E d →ₗ[ℝ] T) (B₂ : E m →ₗ[ℝ] Tᗮ)
    (h1 : ∀ u w, T.orthogonalProjection (L (appendCLE hdm (u, w))) = B₁ u)
    (h2 : ∀ w, Tᗮ.orthogonalProjection (L (appendCLE hdm (0, w))) = B₂ w) :
    |L.det| = B₁.normDet * B₂.normDet := by
  have horth_sum := Submodule.finrank_add_finrank_orthogonal T
  rw [finrank_euclideanSpace, Fintype.card_fin, hT] at horth_sum
  have hN : Module.finrank ℝ Tᗮ = m := by omega
  let eT : E d ≃ₗᵢ[ℝ] T :=
    (EuclideanSpace.basisFun (Fin d) ℝ).equiv (stdOrthonormalBasis ℝ T) (finCongr hT.symm)
  let eN : E m ≃ₗᵢ[ℝ] Tᗮ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).equiv (stdOrthonormalBasis ℝ Tᗮ) (finCongr hN.symm)
  let Q_fun : E n → E n := fun x =>
    (eT ((appendCLE hdm).symm x).1 : E n) + (eN ((appendCLE hdm).symm x).2 : E n)
  let Q_inv : E n → E n := fun y =>
    appendCLE hdm (eT.symm (T.orthogonalProjection y), eN.symm (Tᗮ.orthogonalProjection y))
  have hQ_norm : ∀ x : E n, ‖Q_fun x‖ = ‖x‖ := by
    intro x
    set p := (appendCLE hdm).symm x
    have hx : x = appendCLE hdm (p.1, p.2) := by
      simp [p]
    have horth : inner ℝ (eT p.1 : E n) (eN p.2 : E n) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (eT p.1).2 (eN p.2).2
    have hsq : ‖Q_fun x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖(eT p.1 : E n) + (eN p.2 : E n)‖ ^ 2 = ‖x‖ ^ 2
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have h1 : ‖(eT p.1 : E n)‖ = ‖p.1‖ := eT.norm_map p.1
      have h2 : ‖(eN p.2 : E n)‖ = ‖p.2‖ := eN.norm_map p.2
      rw [h1, h2, hx, appendCLE_norm_sq]
    nlinarith [norm_nonneg (Q_fun x), norm_nonneg x]
  let Q : E n ≃ₗᵢ[ℝ] E n :=
    { toFun := Q_fun
      invFun := Q_inv
      map_add' := fun x y => by
        simp only [Q_fun, map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c x => by
        simp only [Q_fun, map_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
          RingHom.id_apply, smul_add]
      left_inv := fun x => by
        simp only [Q_inv, Q_fun]
        have h1' : T.orthogonalProjection ((eT ((appendCLE hdm).symm x).1 : E n) +
            (eN ((appendCLE hdm).symm x).2 : E n)) = eT ((appendCLE hdm).symm x).1 := by
          rw [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
            Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (eN _).2,
            add_zero]
        have h2' : Tᗮ.orthogonalProjection ((eT ((appendCLE hdm).symm x).1 : E n) +
            (eN ((appendCLE hdm).symm x).2 : E n)) = eN ((appendCLE hdm).symm x).2 := by
          rw [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self]
          have hmem : (eT ((appendCLE hdm).symm x).1 : E n) ∈ Tᗮᗮ :=
            Submodule.le_orthogonal_orthogonal T (eT _).2
          rw [Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hmem,
            zero_add]
        rw [h1', h2', LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
          Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun y => by
        simp only [Q_fun, Q_inv, ContinuousLinearEquiv.symm_apply_apply,
          LinearIsometryEquiv.apply_symm_apply]
        exact T.starProjection_add_starProjection_orthogonal y
      norm_map' := hQ_norm }
  let R : E n →ₗ[ℝ] E n := Q.symm.toLinearIsometry.toLinearMap ∘ₗ L
  have hdet_eq : |R.det| = |L.det| := by
    rw [← LinearMap.normDet_eq_abs_det, ← LinearMap.normDet_eq_abs_det,
      LinearMap.normDet_comp_of_finrank_eq L Q.symm.toLinearIsometry.toLinearMap rfl,
      Q.symm.toLinearIsometry.normDet_eq_one, one_mul]
  let bd := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let bm := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let bSum : Module.Basis (Fin d ⊕ Fin m) ℝ (E n) :=
    (bd.prod bm).map (appendCLE hdm).toLinearEquiv
  have hQ_symm : ∀ y : E n, Q.symm.toLinearIsometry.toLinearMap y = Q_inv y := fun _ => rfl
  have hR_mat : LinearMap.toMatrix bSum bSum R =
      Matrix.fromBlocks
        (LinearMap.toMatrix bd bd (eT.symm.toLinearIsometry.toLinearMap ∘ₗ B₁))
        0
        (Matrix.of fun k j => (eN.symm (Tᗮ.orthogonalProjection (L (appendCLE hdm (bd j, 0))))) k)
        (LinearMap.toMatrix bm bm (eN.symm.toLinearIsometry.toLinearMap ∘ₗ B₂)) := by
    have hrep1 : ∀ y : E n, ∀ j : Fin d,
        bSum.repr y (Sum.inl j) = (((appendCLE hdm).symm y).1) j := by
      intro y j
      simp [bSum, bd, EuclideanSpace.basisFun]
    have hrep2 : ∀ y : E n, ∀ k : Fin m,
        bSum.repr y (Sum.inr k) = (((appendCLE hdm).symm y).2) k := by
      intro y k
      simp [bSum, bm, EuclideanSpace.basisFun]
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, R, LinearMap.comp_apply,
          hrep1, hQ_symm, Q_inv]
        have hbj : bSum (Sum.inl j) = appendCLE hdm (bd j, 0) := by
          simp [bSum]
        rw [hbj, ContinuousLinearEquiv.symm_apply_apply, h1 (bd j) 0]
        simp [bd, EuclideanSpace.basisFun]
      | inr k =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, R,
          LinearMap.comp_apply, hrep1, hQ_symm, Q_inv]
        have hbk : bSum (Sum.inr k) = appendCLE hdm (0, bm k) := by
          simp [bSum]
        rw [hbk, ContinuousLinearEquiv.symm_apply_apply, h1 0 (bm k), map_zero, map_zero]
        rfl
    | inr i =>
      cases b with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, R,
          LinearMap.comp_apply, hrep2, hQ_symm, Q_inv]
        have hbj : bSum (Sum.inl j) = appendCLE hdm (bd j, 0) := by
          simp [bSum]
        rw [hbj, ContinuousLinearEquiv.symm_apply_apply]
      | inr k =>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, R, LinearMap.comp_apply,
          hrep2, hQ_symm, Q_inv]
        have hbk : bSum (Sum.inr k) = appendCLE hdm (0, bm k) := by
          simp [bSum]
        rw [hbk, ContinuousLinearEquiv.symm_apply_apply, h2 (bm k)]
        simp [bm, EuclideanSpace.basisFun]
  rw [← hdet_eq, ← LinearMap.det_toMatrix bSum, hR_mat, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix bd, LinearMap.det_toMatrix bm, abs_mul,
    ← LinearMap.normDet_eq_abs_det, ← LinearMap.normDet_eq_abs_det,
    LinearMap.normDet_comp_of_finrank_eq B₁ eT.symm.toLinearIsometry.toLinearMap
      (by rw [hT, finrank_euclideanSpace, Fintype.card_fin]),
    LinearMap.normDet_comp_of_finrank_eq B₂ eN.symm.toLinearIsometry.toLinearMap
      (by rw [hN, finrank_euclideanSpace, Fintype.card_fin]),
    eT.symm.toLinearIsometry.normDet_eq_one, eN.symm.toLinearIsometry.normDet_eq_one,
    one_mul, one_mul]

/-- Lower area inequality on a `C^1` embedded chart: the integral of `normDet (Dφ)` over a
measurable subset `s ⊆ V` is bounded above by the `d`-dimensional Euclidean Hausdorff measure
of `φ '' s`. -/
lemma chart_area_le {d n : ℕ} {V : Set (E d)} (hV : IsOpen V) {φ : E d → E n} {π : E n → E d}
    (hφ : ContDiffOn ℝ 2 φ V) (hπ : Continuous π) (hπφ : ∀ u, π (φ u) = u)
    (hVimg : MeasurableSet (φ '' V)) (hinj : ∀ u ∈ V, Function.Injective (fderiv ℝ φ u))
    {s : Set (E d)} (hsV : s ⊆ V) (hs : MeasurableSet s) :
    ∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume ≤
      μHE[d] (φ '' s) := by
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hπφ
  have himg_meas : ∀ t ⊆ V, MeasurableSet t → MeasurableSet (φ '' t) := by
    intro t htV ht
    have heq : φ '' t = (φ '' V) ∩ π ⁻¹' t := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, htV hu, rfl⟩, by rw [hπφ]; exact hu⟩
      · rintro ⟨⟨u, -, rfl⟩, hu⟩
        rw [hπφ] at hu
        exact ⟨u, hu, rfl⟩
    rw [heq]
    exact hVimg.inter (ht.preimage hπ.measurable)
  suffices hscale : ∀ c : ℝ, 0 < c → c < 1 →
      ENNReal.ofReal c *
        (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume) ≤
      μHE[d] (φ '' s) by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) *
        (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume))
        atTop (𝓝 (ENNReal.ofReal 1 *
        (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) + 1)) atTop (𝓝 0) :=
          h1.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun k => ?_
        push_cast
        rw [one_div]
        ring_nf
      simpa using tendsto_const_nhds.sub h0
    rw [ENNReal.ofReal_one, one_mul] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hk1 : ((k : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one₀ (by positivity)]; linarith
    exact hscale (1 - ((k : ℝ) + 2)⁻¹) (by linarith) (by linarith)
  intro c hc0 hc1
  -- Around each u₀ ∈ V, project onto the tangent space at u₀.
  have hlocal : ∀ u₀ ∈ V, ∃ W : Set (E d), IsOpen W ∧ u₀ ∈ W ∧ W ⊆ V ∧
      ∀ t ⊆ W, MeasurableSet t →
        ENNReal.ofReal c *
          (∫⁻ u in t, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume) ≤
        μHE[d] (φ '' t) := by
    intro u₀ hu₀
    let L₀ := fderiv ℝ φ u₀
    let T : Submodule ℝ (E n) := LinearMap.range (L₀ : E d →ₗ[ℝ] E n)
    have hT_rank : Module.finrank ℝ T = d := by
      rw [LinearMap.finrank_range_of_inj (hinj u₀ hu₀), finrank_euclideanSpace, Fintype.card_fin]
    let e : T ≃ₗᵢ[ℝ] E d :=
      (stdOrthonormalBasis ℝ T).equiv (EuclideanSpace.basisFun (Fin d) ℝ) (finCongr hT_rank)
    let Q : E n →L[ℝ] E d := e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T.orthogonalProjection
    let ψ : E d → E d := fun u => Q (φ u)
    have hφ_cd : ContDiffAt ℝ 2 φ u₀ := hφ.contDiffAt (hV.mem_nhds hu₀)
    have hφ_strict : HasStrictFDerivAt φ L₀ u₀ :=
      hφ_cd.hasStrictFDerivAt (by norm_num)
    have hψ_strict : HasStrictFDerivAt ψ (Q ∘L L₀) u₀ :=
      Q.hasStrictFDerivAt.comp u₀ hφ_strict
    have hQL_inj : Function.Injective (Q ∘L L₀) := by
      intro v₁ v₂ hv
      have h1 : ∀ v : E d, T.orthogonalProjection (L₀ v) =
          ⟨L₀ v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩ := fun v =>
        Submodule.orthogonalProjection_mem_subspace_eq_self
          ⟨L₀ v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩
      simp only [Q, ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1] at hv
      have h2 := e.injective hv
      exact hinj u₀ hu₀ (congrArg Subtype.val h2)
    let E_equiv : E d ≃L[ℝ] E d :=
      ContinuousLinearEquiv.ofBijective (Q ∘L L₀)
        (LinearMap.ker_eq_bot.mpr hQL_inj)
        (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hQL_inj))
    have hψ_strict' : HasStrictFDerivAt ψ (E_equiv : E d →L[ℝ] E d) u₀ := hψ_strict
    let Φ_homeo := hψ_strict'.toOpenPartialHomeomorph ψ
    have hW0_open : IsOpen (Φ_homeo.source ∩ V) := Φ_homeo.open_source.inter hV
    have hu₀_W0 : u₀ ∈ Φ_homeo.source ∩ V := ⟨hψ_strict'.mem_toOpenPartialHomeomorph_source, hu₀⟩
    have hψ_fderiv : ∀ u ∈ V, fderiv ℝ ψ u = Q ∘L fderiv ℝ φ u := by
      intro u hu
      have hd : HasFDerivAt φ (fderiv ℝ φ u) u :=
        ((hφ.contDiffAt (hV.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
      exact (Q.hasFDerivAt.comp u hd).fderiv
    have hnormDet_u₀ : (Q ∘L L₀ : E d →ₗ[ℝ] E d).normDet = (L₀ : E d →ₗ[ℝ] E n).normDet := by
      have hcomp : (Q ∘L L₀ : E d →ₗ[ℝ] E d) =
          e.toLinearIsometry.toLinearMap ∘ₗ (L₀ : E d →ₗ[ℝ] E n).rangeRestrict := by
        refine LinearMap.ext fun v => ?_
        change e (T.orthogonalProjection (L₀ v)) = e ⟨L₀ v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩
        congr 1
        exact Submodule.orthogonalProjection_mem_subspace_eq_self
          ⟨L₀ v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩
      rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _
          (by rw [hT_rank, finrank_euclideanSpace, Fintype.card_fin]),
        e.toLinearIsometry.normDet_eq_one, one_mul, LinearMap.normDet_codRestrict]
    have hpos : 0 < (L₀ : E d →ₗ[ℝ] E n).normDet :=
      lt_of_le_of_ne (LinearMap.normDet_nonneg _)
        (Ne.symm (((L₀ : E d →ₗ[ℝ] E n).normDet_ne_zero_tfae.out 0 4).mpr (hinj u₀ hu₀)))
    have hcont_φ' : ContinuousAt (fun u => fderiv ℝ φ u) u₀ :=
      (hφ_cd.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hcont_1 : ContinuousAt (fun u => (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet) u₀ :=
      continuous_normDet.continuousAt.comp hcont_φ'
    have hcont_2 : ContinuousAt (fun u => ((Q ∘L fderiv ℝ φ u) : E d →ₗ[ℝ] E d).normDet) u₀ := by
      have hQcomp : Continuous (fun L : E d →L[ℝ] E n => Q ∘L L) :=
        ((ContinuousLinearMap.compL ℝ (E d) (E n) (E d)) Q).continuous
      exact continuous_normDet.continuousAt.comp (hQcomp.continuousAt.comp hcont_φ')
    have hlt : c * (L₀ : E d →ₗ[ℝ] E n).normDet < ((Q ∘L L₀) : E d →ₗ[ℝ] E d).normDet := by
      rw [hnormDet_u₀]
      nlinarith
    have hev : ∀ᶠ u in 𝓝 u₀,
        c * (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet <
          ((Q ∘L fderiv ℝ φ u) : E d →ₗ[ℝ] E d).normDet :=
      (continuousAt_const.mul hcont_1).eventually_lt hcont_2 hlt
    obtain ⟨W₁, hW₁_sub, hW₁_open, hu₀_W₁⟩ := _root_.mem_nhds_iff.mp hev
    refine ⟨(Φ_homeo.source ∩ V) ∩ W₁, hW0_open.inter hW₁_open, ⟨hu₀_W0, hu₀_W₁⟩,
      fun u hu => hu.1.2, ?_⟩
    intro t htW ht_meas
    have htV : t ⊆ V := fun u hu => (htW hu).1.2
    have hψ_inj : Set.InjOn ψ t := Φ_homeo.injOn.mono (fun u hu => (htW hu).1.1)
    have hψ_diff : ∀ u ∈ t, HasFDerivWithinAt ψ (Q ∘L fderiv ℝ φ u) t u := by
      intro u hu
      have hd : HasFDerivAt φ (fderiv ℝ φ u) u :=
        ((hφ.contDiffAt (hV.mem_nhds (htV hu))).differentiableAt (by norm_num)).hasFDerivAt
      exact (Q.hasFDerivAt.comp u hd).hasFDerivWithinAt
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume ht_meas hψ_diff hψ_inj (fun _ => 1)
    simp only [mul_one, setLIntegral_one] at hjac
    have hQ_lip : LipschitzWith 1 (Q : E n → E d) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simp only [NNReal.coe_one, one_mul, Q, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.isometry.dist_eq]
        simpa using T.lipschitzWith_orthogonalProjection.dist_le_mul x y
    have hQ_meas : μHE[d] (ψ '' t) ≤ μHE[d] (φ '' t) := by
      have heq : ψ '' t = Q '' (φ '' t) := by simp [ψ, Set.image_image]
      rw [heq]
      simp_rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
      gcongr
      simpa using hQ_lip.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ (d : ℝ)) (φ '' t)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hQ_meas
    calc ENNReal.ofReal c *
            (∫⁻ u in t, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume)
        = ∫⁻ u in t, ENNReal.ofReal c *
            ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ u in t, ENNReal.ofReal |(Q ∘L fderiv ℝ φ u).det| ∂volume := by
          refine setLIntegral_mono' ht_meas fun u hu => ?_
          rw [← ENNReal.ofReal_mul hc0.le, ← LinearMap.normDet_eq_abs_det]
          exact ENNReal.ofReal_le_ofReal (hW₁_sub (htW hu).2).le
      _ = volume (ψ '' t) := hjac.symm
      _ ≤ μHE[d] (φ '' t) := hQ_meas
  -- Cover V by countably many local open sets and disjointify.
  choose W hW_open hW_mem hW_sub hW_le using hlocal
  obtain ⟨K, hK_count, hK_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : V => W p.1 p.2) (fun p => hW_open p.1 p.2)
  have hV_cov : V = ⋃ p ∈ K, W p.1 p.2 := by
    rw [hK_cov]
    apply subset_antisymm
    · intro u hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hW_mem u hu⟩
    · exact Set.iUnion_subset fun p => hW_sub p.1 p.2
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨u_ne, hu_ne⟩
  · simp
  have hK_ne : K.Nonempty := by
    have huV : u_ne ∈ V := hsV hu_ne
    rw [hV_cov] at huV
    obtain ⟨p, hpK, -⟩ := Set.mem_iUnion₂.mp huV
    exact ⟨p, hpK⟩
  obtain ⟨seq, hseq⟩ := hK_count.exists_eq_range hK_ne
  let U_seq : ℕ → Set (E d) := fun k => W (seq k).1 (seq k).2
  let D : ℕ → Set (E d) := disjointed U_seq
  have hD_meas : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k => (hW_open (seq k).1 (seq k).2).measurableSet
  have hD_sub : ∀ k, D k ⊆ U_seq k := disjointed_subset U_seq
  have hs_eq : s = ⋃ k, s ∩ D k := by
    rw [← Set.inter_iUnion, iUnion_disjointed]
    have hU_eq : (⋃ k, U_seq k) = V := by
      rw [hV_cov, hseq]
      ext x
      simp [U_seq]
    rw [hU_eq, Set.inter_eq_left.mpr hsV]
  have hdisj : Pairwise fun i j => Disjoint (s ∩ D i) (s ∩ D j) :=
    (disjoint_disjointed U_seq).mono fun _ _ h =>
      h.mono Set.inter_subset_right Set.inter_subset_right
  have hdisj_img : Pairwise fun i j => Disjoint (φ '' (s ∩ D i)) (φ '' (s ∩ D j)) :=
    fun _ _ hij => Set.disjoint_image_of_injective hφ_inj (hdisj hij)
  calc ENNReal.ofReal c *
          (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume)
      = ENNReal.ofReal c *
          (∑' k, ∫⁻ u in s ∩ D k,
            ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume) := by
        conv_lhs => rw [hs_eq]
        rw [lintegral_iUnion (fun k => hs.inter (hD_meas k)) hdisj]
    _ = ∑' k, ENNReal.ofReal c *
          (∫⁻ u in s ∩ D k,
            ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' k, μHE[d] (φ '' (s ∩ D k)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        exact hW_le (seq k).1 (seq k).2 (s ∩ D k)
          (Set.inter_subset_right.trans (hD_sub k)) (hs.inter (hD_meas k))
    _ = μHE[d] (⋃ k, φ '' (s ∩ D k)) := by
        rw [measure_iUnion hdisj_img
          (fun k => himg_meas (s ∩ D k) (Set.inter_subset_left.trans hsV) (hs.inter (hD_meas k)))]
    _ = μHE[d] (φ '' s) := by
        rw [← Set.image_iUnion, ← hs_eq]

/-- Integral form of `chart_area_le`: holds for ANY function `g : E n → ENNReal` (no
measurability assumption on `g` needed, because `φ` restricted to `V` has a continuous left
inverse and is therefore a measurable embedding). -/
lemma chart_lintegral_le {d n : ℕ} {V : Set (E d)} (hV : IsOpen V) {φ : E d → E n} {π : E n → E d}
    (hφ : ContDiffOn ℝ 2 φ V) (hπ : Continuous π)
    (hπφ : ∀ u, π (φ u) = u) (hVimg : MeasurableSet (φ '' V))
    (hinj : ∀ u ∈ V, Function.Injective (fderiv ℝ φ u))
    {B' : Set (E d)} (hB'V : B' ⊆ V) (hB' : MeasurableSet B') (g : E n → ENNReal) :
    ∫⁻ u in B', ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet * g (φ u) ∂volume ≤
      ∫⁻ p in φ '' B', g p ∂μHE[d] := by
  let φV : V → E n := fun u => φ u.1
  have hφV_emb : MeasurableEmbedding φV :=
    { injective := fun u₁ u₂ h => Subtype.ext (by rw [← hπφ u₁.1, ← hπφ u₂.1]; exact congrArg π h)
      measurable := (hφ.continuousOn.restrict).measurable
      measurableSet_image' := fun s hs => by
        have hs_ed : MeasurableSet ((Subtype.val : V → E d) '' s) :=
          (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr hs
        have heq : φV '' s = (φ '' V) ∩ π ⁻¹' ((Subtype.val : V → E d) '' s) := by
          ext y
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, φV]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨⟨u.1, u.2, rfl⟩, u, hu, by rw [hπφ]⟩
          · rintro ⟨⟨v, hv, rfl⟩, ⟨u, hu, huv⟩⟩
            rw [hπφ] at huv
            subst huv
            exact ⟨u, hu, rfl⟩
        rw [heq]
        exact hVimg.inter (hs_ed.preimage hπ.measurable) }
  let wV : V → ENNReal := fun u => ENNReal.ofReal (fderiv ℝ φ u.1 : E d →ₗ[ℝ] E n).normDet
  have hwV_cont : Continuous wV := by
    refine ENNReal.continuous_ofReal.comp (continuous_normDet.comp ?_)
    have hcd : ContinuousOn (fun u => fderiv ℝ φ u) V := fun u hu =>
      ((hφ.contDiffAt (hV.mem_nhds hu)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
    exact hcd.restrict
  let B'V : Set V := Subtype.val ⁻¹' B'
  have hB'V_meas : MeasurableSet B'V := hB'.preimage continuous_subtype_val.measurable
  let μV : Measure V := ((volume : Measure (E d)).comap Subtype.val).restrict B'V
  let μ₁ : Measure V := μV.withDensity wV
  have hμ₁_le : μ₁.map φV ≤ μHE[d].restrict (φ '' B') := by
    refine Measure.le_iff.mpr fun A_set hA_set => ?_
    rw [Measure.map_apply hφV_emb.measurable hA_set, Measure.restrict_apply hA_set]
    have hpre_meas : MeasurableSet (φV ⁻¹' A_set) := hA_set.preimage hφV_emb.measurable
    rw [withDensity_apply _ hpre_meas, Measure.restrict_restrict hpre_meas]
    let s : Set (E d) := Subtype.val '' (φV ⁻¹' A_set ∩ B'V)
    have hs_meas : MeasurableSet s :=
      (MeasurableEmbedding.subtype_coe hV.measurableSet).measurableSet_image.mpr
        (hpre_meas.inter hB'V_meas)
    have hs_sub : s ⊆ V := by
      rintro _ ⟨u, -, rfl⟩
      exact u.2
    have hcomap : ∫⁻ u in φV ⁻¹' A_set ∩ B'V, wV u ∂((volume : Measure (E d)).comap Subtype.val) =
        ∫⁻ u in s, ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet ∂volume := by
      rw [← lintegral_indicator (hpre_meas.inter hB'V_meas),
        ← lintegral_indicator hs_meas]
      have hsub_emb : MeasurableEmbedding (Subtype.val : V → E d) :=
        MeasurableEmbedding.subtype_coe hV.measurableSet
      have hmap_sub : (((volume : Measure (E d)).comap (Subtype.val : V → E d)).map
          (Subtype.val : V → E d)) = volume.restrict V := by
        ext t ht
        rw [Measure.map_apply hsub_emb.measurable ht, Measure.restrict_apply ht,
          Measure.comap_apply (Subtype.val : V → E d) hsub_emb.injective
            (fun u hu => hsub_emb.measurableSet_image.mpr hu) _ (ht.preimage hsub_emb.measurable)]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      have h1 : ∫⁻ u : V, (φV ⁻¹' A_set ∩ B'V).indicator wV u ∂((volume : Measure (E d)).comap Subtype.val) =
          ∫⁻ x : E d, s.indicator (fun u => ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet) x
            ∂(((volume : Measure (E d)).comap (Subtype.val : V → E d)).map (Subtype.val : V → E d)) := by
        rw [hsub_emb.lintegral_map]
        congr 1
        ext u
        by_cases hu : u ∈ φV ⁻¹' A_set ∩ B'V
        · have hus : (u : E d) ∈ s := ⟨u, hu, rfl⟩
          simp [Set.indicator, hu, hus, wV]
        · have hus : (u : E d) ∉ s := by
            rintro ⟨v, hv, hvu⟩
            exact hu (Subtype.ext hvu ▸ hv)
          simp [Set.indicator, hu, hus]
      rw [h1, hmap_sub, lintegral_indicator hs_meas, Measure.restrict_restrict hs_meas,
        Set.inter_eq_left.mpr hs_sub, lintegral_indicator hs_meas]
    rw [hcomap]
    have hle := chart_area_le hV hφ hπ hπφ hVimg hinj hs_sub hs_meas
    have himg : φ '' s = A_set ∩ φ '' B' := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, s, B'V, φV, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨⟨u, huV⟩, ⟨huA, huB⟩, rfl⟩, rfl⟩
        exact ⟨huA, u, huB, rfl⟩
      · rintro ⟨hyA, u, huB, rfl⟩
        exact ⟨u, ⟨⟨u, hB'V huB⟩, ⟨hyA, huB⟩, rfl⟩, rfl⟩
    rw [himg] at hle
    exact hle
  have hsub_emb : MeasurableEmbedding (Subtype.val : V → E d) :=
    MeasurableEmbedding.subtype_coe hV.measurableSet
  have hmap_sub : (((volume : Measure (E d)).comap (Subtype.val : V → E d)).map
      (Subtype.val : V → E d)) = volume.restrict V := by
    ext t ht
    rw [Measure.map_apply hsub_emb.measurable ht, Measure.restrict_apply ht,
      Measure.comap_apply (Subtype.val : V → E d) hsub_emb.injective
        (fun u hu => hsub_emb.measurableSet_image.mpr hu) _ (ht.preimage hsub_emb.measurable)]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hLHS : ∫⁻ u in B', ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet * g (φ u) ∂volume =
      ∫⁻ u : V, wV u * g (φV u) ∂μV := by
    rw [← lintegral_indicator hB'V_meas]
    have h1 : ∫⁻ u : V, B'V.indicator (fun u => wV u * g (φV u)) u
        ∂((volume : Measure (E d)).comap (Subtype.val : V → E d)) =
      ∫⁻ x : E d, B'.indicator (fun u => ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet *
        g (φ u)) x ∂(((volume : Measure (E d)).comap (Subtype.val : V → E d)).map
          (Subtype.val : V → E d)) := by
      rw [hsub_emb.lintegral_map]
      refine lintegral_congr fun u => ?_
      by_cases hu : (u : E d) ∈ B' <;> simp [Set.indicator, B'V, hu, wV, φV]
    rw [h1, hmap_sub, lintegral_indicator hB', Measure.restrict_restrict hB',
      Set.inter_eq_left.mpr hB'V]
  calc ∫⁻ u in B', ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet * g (φ u) ∂volume
      = ∫⁻ u : V, wV u * g (φV u) ∂μV := hLHS
    _ = ∫⁻ u : V, g (φV u) ∂μ₁ := by
        rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hwV_cont.measurable
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ = ∫⁻ p, g p ∂(μ₁.map φV) := (hφV_emb.lintegral_map g).symm
    _ ≤ ∫⁻ p in φ '' B', g p ∂μHE[d] := lintegral_mono' hμ₁_le le_rfl

/-- Change of variables for an injective continuous linear map `M : E m →L[ℝ] E n` onto a
subspace `N`: holds for any function `h : E n → ENNReal`. -/
lemma linear_map_lintegral_eq {m n : ℕ} (M : E m →L[ℝ] E n) (hM : Function.Injective M)
    (N : Submodule ℝ (E n)) (hN : LinearMap.range (M : E m →ₗ[ℝ] E n) = N)
    (t : ℝ) (h : E n → ENNReal) :
    ENNReal.ofReal (M : E m →ₗ[ℝ] E n).normDet *
      (∫⁻ w in M ⁻¹' Metric.ball 0 t, h (M w) ∂volume) =
    ∫⁻ ν in (N : Set (E n)) ∩ Metric.ball 0 t, h ν ∂μHE[m] := by
  have hM_emb : MeasurableEmbedding M := by
    have hcl : Topology.IsClosedEmbedding M := by
      haveI : FiniteDimensional ℝ (E m) := inferInstance
      let M_cod : E m →L[ℝ] N := M.codRestrict N fun w => hN ▸ ⟨w, rfl⟩
      have hM_cod_inj : Function.Injective M_cod := fun w₁ w₂ hw => hM (congrArg Subtype.val hw)
      have hM_cod_surj : Function.Surjective M_cod := fun ⟨y, hy⟩ => by
        rw [← hN] at hy
        obtain ⟨w, hw⟩ := hy
        exact ⟨w, Subtype.ext hw⟩
      let e : E m ≃L[ℝ] N := ContinuousLinearEquiv.ofBijective M_cod
        (LinearMap.ker_eq_bot.mpr hM_cod_inj)
        (LinearMap.range_eq_top.mpr hM_cod_surj)
      have hN_cl : IsClosed (N : Set (E n)) := Submodule.closed_of_finiteDimensional N
      have hcomp : (M : E m → E n) = Subtype.val ∘ e := rfl
      rw [hcomp]
      exact hN_cl.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
    exact hcl.measurableEmbedding
  have hmap : (ENNReal.ofReal (M : E m →ₗ[ℝ] E n).normDet • (volume : Measure (E m))).map M =
      μHE[m].restrict (N : Set (E n)) := by
    ext s hs
    rw [Measure.map_apply M.continuous.measurable hs, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    have hdim : Module.finrank ℝ (E m) = m := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have himg := (M : E m →ₗ[ℝ] E n).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
      (M ⁻¹' s)
    rw [hdim] at himg
    rw [← himg]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, ← hN,
      LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w, rfl⟩
    · rintro ⟨hy, w, rfl⟩
      exact ⟨w, hy, rfl⟩
  rw [← Set.inter_comm (Metric.ball (0 : E n) t),
    ← Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet, ← hmap, hM_emb.lintegral_map,
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← lintegral_indicator (Metric.isOpen_ball.measurableSet.preimage M.continuous.measurable)]
  refine lintegral_congr fun w => ?_
  by_cases hw : M w ∈ Metric.ball (0 : E n) t <;> simp [Set.indicator, hw]

set_option maxHeartbeats 1600000 in
/-- Local bound on a single submersion chart around `p₀ ∈ S`. -/
lemma chart_bound {n d : ℕ} (S : Set (E n)) (hS : IsSmoothSubmanifold n d S)
    (hd0 : 0 < d) (hdn : d < n)
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p)
    (hA : ∀ p ∈ S, ∀ ν ∈ normalSpace S p, IsShapeOperator S p ν (A p ν))
    (t : ℝ) (p₀ : E n) (hp₀ : p₀ ∈ S) :
    ∃ W : Set (E n), IsOpen W ∧ p₀ ∈ W ∧ MeasurableSet (S ∩ W) ∧
      ∀ B ⊆ W, MeasurableSet B →
        volume {y | ∃ p ∈ S ∩ B, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ≤
          ∫⁻ p in S ∩ B, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
            ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - d]) ∂μHE[d] := by
  obtain ⟨U, hU, hp₀U, m, f, hdm, hf, hsurj, hSU⟩ := hS p₀ hp₀
  have hm_eq : n - d = m := by omega
  rw [hm_eq]
  -- Set up local graph coordinates around p₀ using the implicit function theorem.
  let L₀ : E n →L[ℝ] E m := fderiv ℝ f p₀
  obtain ⟨-, -, hker_dim, horth_dim⟩ := adjoint_injective_and_range hdm L₀ (hsurj p₀ hp₀U)
  let e₁ : E d ≃ₗᵢ[ℝ] L₀.ker :=
    (EuclideanSpace.basisFun (Fin d) ℝ).equiv (stdOrthonormalBasis ℝ L₀.ker) (finCongr hker_dim.symm)
  let e₂ : E m ≃ₗᵢ[ℝ] L₀.kerᗮ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).equiv (stdOrthonormalBasis ℝ L₀.kerᗮ)
      (finCongr horth_dim.symm)
  let split : (E d × E m) ≃L[ℝ] E n :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun uv => (e₁ uv.1 : E n) + (e₂ uv.2 : E n)
        invFun := fun x =>
          (e₁.symm (L₀.ker.orthogonalProjection x), e₂.symm (L₀.kerᗮ.orthogonalProjection x))
        map_add' := fun a b => by simp [Submodule.coe_add]; abel
        map_smul' := fun c a => by simp [smul_add]
        left_inv := fun ⟨u, v⟩ => by
          ext1
          · simp only [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
              Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (e₂ v).2,
              add_zero, LinearIsometryEquiv.symm_apply_apply]
          · have hm : (e₁ u : E n) ∈ L₀.kerᗮᗮ := Submodule.le_orthogonal_orthogonal _ (e₁ u).2
            simp [map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
              Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hm]
        right_inv := fun x => by
          simp only [LinearIsometryEquiv.apply_symm_apply]
          exact L₀.ker.starProjection_add_starProjection_orthogonal x }
  have hsp0 : split (0, 0) = 0 := map_zero split
  have hsp2 : ∀ v : E m, split (0, v) = (e₂ v : E n) := fun v => by
    change (e₁ 0 : E n) + (e₂ v : E n) = (e₂ v : E n)
    simp
  let F : E d × E m → E m := fun uv => f (p₀ + split uv)
  have hF_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (0, 0) := by
    have hf0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (p₀ + split (0, 0)) := by
      rw [hsp0, add_zero]
      exact hf.contDiffAt (hU.mem_nhds hp₀U)
    have hlin : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun uv : E d × E m => p₀ + split uv) (0, 0) :=
      contDiffAt_const.add split.toContinuousLinearMap.contDiff.contDiffAt
    exact hf0.comp (0, 0) hlin
  have hF_fderiv : fderiv ℝ F (0, 0) = L₀ ∘L split.toContinuousLinearMap := by
    have h1 : HasFDerivAt f L₀ (p₀ + split (0, 0)) := by
      rw [hsp0, add_zero]
      exact ((hf.contDiffAt (hU.mem_nhds hp₀U)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun uv : E d × E m => p₀ + split uv) split.toContinuousLinearMap (0, 0) :=
      split.toContinuousLinearMap.hasFDerivAt.const_add p₀
    exact (h1.comp (0, 0) h2).fderiv
  have hif₂ : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ (E d) (E m)).IsInvertible := by
    rw [hF_fderiv]
    have hinj : Function.Injective ((L₀ ∘L split.toContinuousLinearMap) ∘L
        ContinuousLinearMap.inr ℝ (E d) (E m)) := by
      intro v₁ v₂ hv
      have hv' : L₀ (e₂ v₁ : E n) = L₀ (e₂ v₂ : E n) := by
        simpa [hsp2] using hv
      have h0 : L₀ (e₂ (v₁ - v₂) : E n) = 0 := by
        rw [map_sub, Submodule.coe_sub, map_sub, hv', sub_self]
      have hker : (e₂ (v₁ - v₂) : E n) ∈ L₀.ker := h0
      have horth : (e₂ (v₁ - v₂) : E n) ∈ L₀.kerᗮ := (e₂ (v₁ - v₂)).2
      have hbot : (e₂ (v₁ - v₂) : E n) = 0 := by
        have := Submodule.inf_orthogonal_eq_bot L₀.ker
        exact (Submodule.mem_bot ℝ).mp (this ▸ ⟨hker, horth⟩)
      have hsub0 : e₂ (v₁ - v₂) = e₂ 0 := Subtype.ext (by simpa using hbot)
      exact sub_eq_zero.mp (e₂.injective hsub0)
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), rfl⟩
  let ψ : E d → E m := hF_cd.implicitFunction (by simp) hif₂
  have hψ0 : ψ 0 = 0 := hF_cd.implicitFunction_apply_self (by simp) hif₂
  have hψ_cd0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ 0 :=
    hF_cd.contDiffAt_implicitFunction (by simp) hif₂
  have hψ_iff := hF_cd.eventually_apply_eq_iff_implicitFunction (by simp) hif₂
  have hfp₀ : f p₀ = 0 := by
    have h0 : p₀ ∈ S ∩ U := ⟨hp₀, hp₀U⟩
    rw [hSU] at h0
    exact h0.2
  have hF0 : F (0, 0) = 0 := by simp [F, hsp0, hfp₀]
  simp only [hF0] at hψ_iff
  have hopen_U' : IsOpen {uv : E d × E m | p₀ + split uv ∈ U} :=
    hU.preimage (continuous_const.add split.continuous)
  have hmem_nhds : {uv : E d × E m | p₀ + split uv ∈ U ∧ (F uv = 0 ↔ ψ uv.1 = uv.2)} ∈
      𝓝 ((0 : E d), (0 : E m)) :=
    Filter.inter_mem (hopen_U'.mem_nhds (by simp [hsp0, hp₀U])) hψ_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩ := hmem_nhds
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := _root_.mem_nhds_iff.mp hs₁
  obtain ⟨W', hW'_sub, hW'_open, h0_W'⟩ := _root_.mem_nhds_iff.mp hs₂
  obtain ⟨V₁, hV₁_mem, hV₁_cd⟩ := hψ_cd0.contDiffOn (m := (3 : WithTop ℕ∞))
    (WithTop.coe_le_coe.mpr le_top) (by intro h; norm_cast at h)
  obtain ⟨V₂, hV₂_sub, hV₂_open, h0_V₂⟩ := _root_.mem_nhds_iff.mp hV₁_mem
  have hψ_pre : ψ ⁻¹' W' ∈ 𝓝 (0 : E d) :=
    hψ_cd0.continuousAt.preimage_mem_nhds (hW'_open.mem_nhds (by simpa [hψ0] using h0_W'))
  obtain ⟨V₃, hV₃_sub, hV₃_open, h0_V₃⟩ := _root_.mem_nhds_iff.mp hψ_pre
  let V : Set (E d) := V₀ ∩ V₂ ∩ V₃
  have hV_open : IsOpen V := (hV₀_open.inter hV₂_open).inter hV₃_open
  have h0_V : (0 : E d) ∈ V := ⟨⟨h0_V₀, h0_V₂⟩, h0_V₃⟩
  have hψ_cd : ContDiffOn ℝ 3 ψ V :=
    hV₁_cd.mono fun u hu => hV₂_sub hu.1.2
  let W : Set (E n) := (fun uv => p₀ + split uv) '' (V ×ˢ W')
  have hW_open : IsOpen W := by
    have heq : W = (fun x => split.symm (x - p₀)) ⁻¹' (V ×ˢ W') := by
      ext x
      simp only [W, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨uv, huv, rfl⟩
        simpa using huv
      · intro hx
        exact ⟨split.symm (x - p₀), hx, by simp⟩
    rw [heq]
    exact (hV_open.prod hW'_open).preimage (split.symm.continuous.comp (continuous_id.sub continuous_const))
  have hp₀_W : p₀ ∈ W := ⟨(0, 0), ⟨h0_V, h0_W'⟩, by simp [hsp0]⟩
  have hW_sub_U : W ⊆ U := by
    rintro _ ⟨uv, ⟨hu, hv⟩, rfl⟩
    exact (hs_sub ⟨hV₀_sub hu.1.1, hW'_sub hv⟩).1
  have hSW_meas : MeasurableSet (S ∩ W) := by
    have heq : S ∩ W = W \ (W ∩ f ⁻¹' ({0}ᶜ)) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyS, hyW⟩
        have hmem : y ∈ S ∩ U := ⟨hyS, hW_sub_U hyW⟩
        rw [hSU] at hmem
        exact ⟨hyW, fun h => h.2 hmem.2⟩
      · rintro ⟨hyW, hnot⟩
        have hfy : f y = 0 := by
          by_contra hne
          exact hnot ⟨hyW, hne⟩
        have hmem : y ∈ {z | z ∈ U ∧ f z = 0} := ⟨hW_sub_U hyW, hfy⟩
        rw [← hSU] at hmem
        exact ⟨hmem.1, hyW⟩
    rw [heq]
    have hopen_ne : IsOpen (W ∩ f ⁻¹' ({0}ᶜ)) :=
      (hf.continuousOn.mono hW_sub_U).isOpen_inter_preimage hW_open isOpen_compl_singleton
    exact hW_open.measurableSet.diff hopen_ne.measurableSet
  -- Parametrization φ and continuous left inverse π.
  let φ : E d → E n := fun u => p₀ + split (u, ψ u)
  let π : E n → E d := fun y => (split.symm (y - p₀)).1
  have hπ_cont : Continuous π :=
    continuous_fst.comp (split.symm.continuous.comp (continuous_id.sub continuous_const))
  have hπφ : ∀ u, π (φ u) = u := fun u => by simp [π, φ]
  have hφ_cd : ContDiffOn ℝ 3 φ V :=
    contDiffOn_const.add ((split.toContinuousLinearMap.contDiff (n := 3)).comp_contDiffOn
      (contDiffOn_id.prodMk hψ_cd))
  have hφ_img : φ '' V = S ∩ W := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hψu : ψ u ∈ W' := hV₃_sub hu.2
      have hpair : (u, ψ u) ∈ s₁ ×ˢ s₂ := ⟨hV₀_sub hu.1.1, hW'_sub hψu⟩
      have hUmem : φ u ∈ U := (hs_sub hpair).1
      have hf0 : f (φ u) = 0 := (hs_sub hpair).2.mpr rfl
      have hSmem : φ u ∈ S := by
        have hmem : φ u ∈ {z | z ∈ U ∧ f z = 0} := ⟨hUmem, hf0⟩
        rw [← hSU] at hmem
        exact hmem.1
      exact ⟨hSmem, (u, ψ u), ⟨hu, hψu⟩, rfl⟩
    · rintro ⟨hyS, ⟨u, v⟩, ⟨huV, hvW'⟩, rfl⟩
      have hpair : (u, v) ∈ s₁ ×ˢ s₂ := ⟨hV₀_sub huV.1.1, hW'_sub hvW'⟩
      have hUmem : p₀ + split (u, v) ∈ U := (hs_sub hpair).1
      have hmem : p₀ + split (u, v) ∈ S ∩ U := ⟨hyS, hUmem⟩
      rw [hSU] at hmem
      have hψv : ψ u = v := (hs_sub hpair).2.mp hmem.2
      exact ⟨u, huV, by simp [φ, hψv]⟩
  have hφ_in_SW : ∀ u ∈ V, φ u ∈ S ∩ W := fun u hu => hφ_img ▸ (⟨u, hu, rfl⟩ : φ u ∈ φ '' V)
  have hφ_in_U : ∀ u ∈ V, φ u ∈ U := fun u hu => hW_sub_U (hφ_in_SW u hu).2
  have hφ_in_S : ∀ u ∈ V, φ u ∈ S := fun u hu => (hφ_in_SW u hu).1
  have hφ_inj_deriv : ∀ u ∈ V, Function.Injective (fderiv ℝ φ u) := by
    intro u hu
    have hπ_diff : HasFDerivAt π (ContinuousLinearMap.fst ℝ (E d) (E m) ∘L
        split.symm.toContinuousLinearMap) (φ u) := by
      have hsub : HasFDerivAt (fun y : E n => y - p₀) (ContinuousLinearMap.id ℝ (E n)) (φ u) :=
        (hasFDerivAt_id (φ u)).sub_const p₀
      exact (ContinuousLinearMap.fst ℝ (E d) (E m)).hasFDerivAt.comp (φ u)
        (split.symm.toContinuousLinearMap.hasFDerivAt.comp (φ u) hsub)
    have hφ_diff : HasFDerivAt φ (fderiv ℝ φ u) u :=
      ((hφ_cd.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (π ∘ φ) ((ContinuousLinearMap.fst ℝ (E d) (E m) ∘L
        split.symm.toContinuousLinearMap) ∘L fderiv ℝ φ u) u := hπ_diff.comp u hφ_diff
    have hid : π ∘ φ = id := funext hπφ
    rw [hid] at hcomp
    have heq := hcomp.unique (hasFDerivAt_id u)
    intro v₁ v₂ hv
    have h1 := congrArg (fun L : E d →L[ℝ] E d => L v₁) heq
    have h2 := congrArg (fun L : E d →L[ℝ] E d => L v₂) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  have hφ_range_T : ∀ u ∈ V,
      LinearMap.range (fderiv ℝ φ u : E d →ₗ[ℝ] E n) = tangentSpace S (φ u) := by
    intro u hu
    have hT := tangentSpace_eq_ker hU (hφ_in_U u hu) (hφ_in_S u hu) hf
      (hsurj (φ u) (hφ_in_U u hu)) hSU
    rw [hT]
    have hle : LinearMap.range (fderiv ℝ φ u : E d →ₗ[ℝ] E n) ≤ (fderiv ℝ f (φ u)).ker := by
      rintro _ ⟨v, rfl⟩
      have hf_diff : HasFDerivAt f (fderiv ℝ f (φ u)) (φ u) :=
        ((hf.contDiffAt (hU.mem_nhds (hφ_in_U u hu))).differentiableAt (by simp)).hasFDerivAt
      have hφ_diff : HasFDerivAt φ (fderiv ℝ φ u) u :=
        ((hφ_cd.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hf_diff.comp u hφ_diff
      have hev : f ∘ φ =ᶠ[𝓝 u] fun _ => (0 : E m) := by
        filter_upwards [hV_open.mem_nhds hu] with u' hu'
        have hmem : φ u' ∈ S ∩ U := ⟨hφ_in_S u' hu', hφ_in_U u' hu'⟩
        rw [hSU] at hmem
        exact hmem.2
      have h0 : HasFDerivAt (f ∘ φ) (0 : E d →L[ℝ] E m) u :=
        (hasFDerivAt_const (0 : E m) u).congr_of_eventuallyEq hev
      have heq := hcomp.unique h0
      exact congrArg (fun L : E d →L[ℝ] E m => L v) heq
    obtain ⟨-, -, hker_u, -⟩ := adjoint_injective_and_range hdm (fderiv ℝ f (φ u))
      (hsurj (φ u) (hφ_in_U u hu))
    have hfr : Module.finrank ℝ (LinearMap.range (fderiv ℝ φ u : E d →ₗ[ℝ] E n)) = d := by
      rw [LinearMap.finrank_range_of_inj (hφ_inj_deriv u hu), finrank_euclideanSpace,
        Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hker_u])
  -- Smooth normal frame map M u = (fderiv ℝ f (φ u)).adjoint.
  let M : E d → (E m →L[ℝ] E n) := fun u => (fderiv ℝ f (φ u)).adjoint
  have hM_cd : ContDiffOn ℝ 3 M V := by
    have hf'_cd : ContDiffOn ℝ 3 (fderiv ℝ f) U := fun y hy =>
      ((hf.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := (3 : WithTop ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    let adjCLM : (E n →L[ℝ] E m) →L[ℝ] (E m →L[ℝ] E n) :=
      (ContinuousLinearMap.adjoint : (E n →L[ℝ] E m) ≃ₗᵢ[ℝ] (E m →L[ℝ] E n)).toContinuousLinearEquiv.toContinuousLinearMap
    have hadj_cd : ContDiff ℝ 3 adjCLM := adjCLM.contDiff
    exact hadj_cd.comp_contDiffOn (hf'_cd.comp hφ_cd hφ_in_U)
  have hM_props : ∀ u ∈ V, Function.Injective (M u) ∧
      LinearMap.range (M u : E m →ₗ[ℝ] E n) = normalSpace S (φ u) := by
    intro u hu
    obtain ⟨hinjM, hranM, -, -⟩ :=
      adjoint_injective_and_range hdm (fderiv ℝ f (φ u)) (hsurj (φ u) (hφ_in_U u hu))
    rw [← normalSpace_eq_ker_orth hU (hφ_in_U u hu) (hφ_in_S u hu) hf
      (hsurj (φ u) (hφ_in_U u hu)) hSU] at hranM
    exact ⟨hinjM, hranM⟩
  -- Weingarten identity: T.orthogonalProjection (Dφ(u) h + (DM(u) h) w) = (I - A_{M u w}) (Dφ(u) h).
  have hmemT : ∀ u ∈ V, ∀ a : E d, fderiv ℝ φ u a ∈ tangentSpace S (φ u) := fun u hu a =>
    hφ_range_T u hu ▸ LinearMap.mem_range.mpr ⟨a, rfl⟩
  have hweingarten : ∀ u (hu : u ∈ V), ∀ w : E m, ∀ h : E d,
      (tangentSpace S (φ u)).orthogonalProjection (fderiv ℝ φ u h + (fderiv ℝ M u h) w) =
        ((LinearMap.id - A (φ u) (M u w) :
            tangentSpace S (φ u) →ₗ[ℝ] tangentSpace S (φ u))
          ⟨fderiv ℝ φ u h, hmemT u hu h⟩) := by
    intro u hu w h₁
    have hφ_cd_u : ContDiffAt ℝ 3 φ u := hφ_cd.contDiffAt (hV_open.mem_nhds hu)
    have hφ'_cd_u : ContDiffAt ℝ 2 (fderiv ℝ φ) u :=
      hφ_cd_u.fderiv_right (m := 2) (by norm_num)
    have hM_cd_u : ContDiffAt ℝ 3 M u := hM_cd.contDiffAt (hV_open.mem_nhds hu)
    have hν_mem : M u w ∈ normalSpace S (φ u) := (hM_props u hu).2 ▸ LinearMap.mem_range.mpr ⟨w, rfl⟩
    obtain ⟨hAsym, hAquad⟩ := hA (φ u) (hφ_in_S u hu) (M u w) hν_mem
    -- Step 1: symmetry of the second derivative of φ at u.
    have hsym2 : ∀ a b : E d, (fderiv ℝ (fderiv ℝ φ) u a) b = (fderiv ℝ (fderiv ℝ φ) u b) a := by
      have h1 : ∀ᶠ x in 𝓝 u, HasFDerivAt φ (fderiv ℝ φ x) x := by
        filter_upwards [hV_open.mem_nhds hu] with x hx
        exact ((hφ_cd.contDiffAt (hV_open.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) u :=
        (hφ'_cd_u.differentiableAt (by norm_num)).hasFDerivAt
      exact second_derivative_symmetric_of_eventually h1 h2
    -- Step 2: quadratic form ⟨A_ν (Dφ a), Dφ a⟩ = ⟨ν, D²φ(a, a)⟩.
    have hquad : ∀ a : E d,
        inner ℝ (A (φ u) (M u w) ⟨fderiv ℝ φ u a, hmemT u hu a⟩ : E n)
          (fderiv ℝ φ u a) =
        inner ℝ (M u w) ((fderiv ℝ (fderiv ℝ φ) u a) a) := by
      intro a
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open u hu
      set c : ℝ := r / (2 * (‖a‖ + 1)) with hc_def
      have hcpos : 0 < c := by positivity
      let α : ℝ → E d := fun s => u + (c * Real.sin s) • a
      have hα_V : ∀ s, α s ∈ V := by
        intro s
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [α, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |c * Real.sin s| ≤ c := by
          rw [abs_mul, abs_of_pos hcpos]
          exact mul_le_of_le_one_right hcpos.le (Real.abs_sin_le_one s)
        have h2 : c * ‖a‖ < r := by
          rw [hc_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg a]
        calc |c * Real.sin s| * ‖a‖ ≤ c * ‖a‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ < r := h2
      let γ : ℝ → E n := fun s => φ (α s)
      have hα_cd : ContDiff ℝ 2 α :=
        contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
      have hγ_cd : ContDiff ℝ 2 γ :=
        (hφ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp_contDiff hα_cd hα_V
      have hγ_S : ∀ s, γ s ∈ S := fun s => hφ_in_S (α s) (hα_V s)
      have hγ0 : γ 0 = φ u := by simp [γ, α]
      have hα_deriv : ∀ s, HasDerivAt α ((c * Real.cos s) • a) s := fun s =>
        (((Real.hasDerivAt_sin s).const_mul c).smul_const a).const_add u
      have hγ_deriv : ∀ s, HasDerivAt γ ((c * Real.cos s) • fderiv ℝ φ (α s) a) s := by
        intro s
        have hφ_d : HasFDerivAt φ (fderiv ℝ φ (α s)) (α s) :=
          ((hφ_cd.contDiffAt (hV_open.mem_nhds (hα_V s))).differentiableAt (by norm_num)).hasFDerivAt
        have hcomp : HasDerivAt γ (fderiv ℝ φ (α s) ((c * Real.cos s) • a)) s :=
          hφ_d.comp_hasDerivAt s (hα_deriv s)
        rwa [map_smul] at hcomp
      have hγ_deriv_eq : deriv γ = fun s => (c * Real.cos s) • fderiv ℝ φ (α s) a :=
        funext fun s => (hγ_deriv s).deriv
      have hγ_d0 : deriv γ 0 =
          ((c • (⟨fderiv ℝ φ u a, hmemT u hu a⟩ : tangentSpace S (φ u)) :
            tangentSpace S (φ u)) : E n) := by
        rw [hγ_deriv_eq]
        simp [α]
      have hγ_d2 : deriv (deriv γ) 0 = (c * c) • ((fderiv ℝ (fderiv ℝ φ) u a) a) := by
        rw [hγ_deriv_eq]
        have h1 : HasDerivAt (fun s => c * Real.cos s) (c * (-Real.sin 0)) 0 :=
          (Real.hasDerivAt_cos 0).const_mul c
        have h2 : HasDerivAt (fun s => fderiv ℝ φ (α s))
            (fderiv ℝ (fderiv ℝ φ) u ((c * Real.cos 0) • a)) 0 := by
          have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) (α 0) := by
            have hα0 : α 0 = u := by simp [α]
            rw [hα0]
            exact (hφ'_cd_u.differentiableAt (by norm_num)).hasFDerivAt
          exact hd.comp_hasDerivAt 0 (hα_deriv 0)
        have h3 : HasDerivAt (fun s => fderiv ℝ φ (α s) a)
            ((fderiv ℝ (fderiv ℝ φ) u ((c * Real.cos 0) • a)) a) 0 := by
          simpa only [map_zero, add_zero] using h2.clm_apply (hasDerivAt_const 0 a)
        have h4 := h1.smul h3
        change deriv ((fun s => c * Real.cos s) • fun s => fderiv ℝ φ (α s) a) 0 = _
        rw [h4.deriv]
        simp [map_smul, smul_smul]
      have hq := hAquad (c • ⟨fderiv ℝ φ u a, hmemT u hu a⟩) γ hγ_cd hγ_S hγ0 hγ_d0
      rw [hγ_d2, map_smul, Submodule.coe_smul, Submodule.coe_smul, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right] at hq
      have hc2 : c * c ≠ 0 := by positivity
      have hq' : (c * c) *
          inner ℝ (A (φ u) (M u w) ⟨fderiv ℝ φ u a, hmemT u hu a⟩ : E n)
            (fderiv ℝ φ u a) =
          (c * c) * inner ℝ (M u w) ((fderiv ℝ (fderiv ℝ φ) u a) a) := by
        linarith
      exact mul_left_cancel₀ hc2 hq'
    -- Step 3: polarize to bilinear identity.
    have hbil : ∀ a b : E d,
        inner ℝ (A (φ u) (M u w) ⟨fderiv ℝ φ u a, hmemT u hu a⟩ : E n)
          (fderiv ℝ φ u b) =
        inner ℝ (M u w) ((fderiv ℝ (fderiv ℝ φ) u a) b) := by
      intro a b
      have hab := hquad (a + b)
      have ha := hquad a
      have hb := hquad b
      have hadd_sub : (⟨fderiv ℝ φ u (a + b), hmemT u hu (a + b)⟩ :
          tangentSpace S (φ u)) =
          ⟨fderiv ℝ φ u a, hmemT u hu a⟩ +
          ⟨fderiv ℝ φ u b, hmemT u hu b⟩ := by
        ext1; simp [map_add]
      rw [hadd_sub, map_add, Submodule.coe_add, map_add, map_add (fderiv ℝ (fderiv ℝ φ) u),
        ContinuousLinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right, ha, hb, hsym2 b a] at hab
      have hsymA := hAsym ⟨fderiv ℝ φ u b, hmemT u hu b⟩
        ⟨fderiv ℝ φ u a, hmemT u hu a⟩
      dsimp only at hsymA hab
      rw [hsymA, real_inner_comm (fderiv ℝ φ u b)] at hab
      rw [real_inner_comm]
      linarith
    -- Step 4: differentiate ⟨M (u + s • h₁) w, fderiv ℝ φ (u + s • h₁) h₂⟩ = 0 at s = 0.
    have hderiv_orth : ∀ h₂ : E d,
        inner ℝ ((fderiv ℝ M u h₁) w) (fderiv ℝ φ u h₂) +
          inner ℝ (M u w) ((fderiv ℝ (fderiv ℝ φ) u h₁) h₂) = 0 := by
      intro h₂
      let line : ℝ → E d := fun s => u + s • h₁
      have hline_d : HasDerivAt line h₁ 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const h₁).const_add u
      have hline_0 : line 0 = u := by simp [line]
      have hM_d : HasDerivAt (fun s => M (line s) w) ((fderiv ℝ M u h₁) w) 0 := by
        have hd : HasFDerivAt M (fderiv ℝ M u) (line 0) := by
          rw [hline_0]; exact (hM_cd_u.differentiableAt (by norm_num)).hasFDerivAt
        have hcomp : HasDerivAt (fun s => M (line s)) (fderiv ℝ M u h₁) 0 :=
          hd.comp_hasDerivAt 0 hline_d
        simpa only [map_zero, add_zero] using hcomp.clm_apply (hasDerivAt_const 0 w)
      have hφ'_d : HasDerivAt (fun s => fderiv ℝ φ (line s) h₂)
          ((fderiv ℝ (fderiv ℝ φ) u h₁) h₂) 0 := by
        have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) (line 0) := by
          rw [hline_0]; exact (hφ'_cd_u.differentiableAt (by norm_num)).hasFDerivAt
        have hcomp : HasDerivAt (fun s => fderiv ℝ φ (line s)) (fderiv ℝ (fderiv ℝ φ) u h₁) 0 :=
          hd.comp_hasDerivAt 0 hline_d
        simpa only [map_zero, add_zero] using hcomp.clm_apply (hasDerivAt_const 0 h₂)
      have hinner_d := hM_d.inner ℝ hφ'_d
      rw [hline_0] at hinner_d
      have hzero : (fun s => inner ℝ (M (line s) w) (fderiv ℝ φ (line s) h₂)) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => (0 : ℝ) := by
        have hline_cont : ContinuousAt line 0 := hline_d.continuousAt
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), line s ∈ V :=
          hline_cont.eventually (by rw [hline_0]; exact hV_open.mem_nhds hu)
        filter_upwards [hev] with s hs
        have h1 : M (line s) w ∈ normalSpace S (φ (line s)) :=
          (hM_props (line s) hs).2 ▸ LinearMap.mem_range.mpr ⟨w, rfl⟩
        have h2 : fderiv ℝ φ (line s) h₂ ∈ tangentSpace S (φ (line s)) :=
          hmemT (line s) hs h₂
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal h2 h1
      have h0d := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
      have heq := hinner_d.unique h0d
      linarith
    -- Step 5: deduce the orthogonal projection onto tangentSpace S (φ u).
    have hinner_all : ∀ z : tangentSpace S (φ u),
        inner ℝ (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w) (z : E n) =
        inner ℝ ((((LinearMap.id - A (φ u) (M u w) :
          tangentSpace S (φ u) →ₗ[ℝ] tangentSpace S (φ u))
          ⟨fderiv ℝ φ u h₁, hmemT u hu h₁⟩) : tangentSpace S (φ u)) : E n) (z : E n) := by
      intro z
      have hz : (z : E n) ∈ LinearMap.range (fderiv ℝ φ u : E d →ₗ[ℝ] E n) := by
        rw [hφ_range_T u hu]
        exact z.2
      obtain ⟨h₂, hh₂⟩ := hz
      change fderiv ℝ φ u h₂ = (z : E n) at hh₂
      rw [← hh₂, inner_add_left, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub,
        inner_sub_left]
      have h1 := hbil h₁ h₂
      have h2 := hderiv_orth h₂
      linarith
    set lhs := (tangentSpace S (φ u)).orthogonalProjection (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w)
    set rhs := (LinearMap.id - A (φ u) (M u w) :
      tangentSpace S (φ u) →ₗ[ℝ] tangentSpace S (φ u)) ⟨fderiv ℝ φ u h₁, hmemT u hu h₁⟩
    have hproj : ∀ z : tangentSpace S (φ u),
        inner ℝ (lhs : E n) (z : E n) =
        inner ℝ (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w) (z : E n) := by
      intro z
      have hdec := (tangentSpace S (φ u)).starProjection_add_starProjection_orthogonal
        (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w)
      have horth : inner ℝ ((tangentSpace S (φ u))ᗮ.starProjection
          (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w)) (z : E n) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal z.2
          ((tangentSpace S (φ u))ᗮ.orthogonalProjection _).2
      calc inner ℝ (lhs : E n) (z : E n)
          = inner ℝ ((tangentSpace S (φ u)).starProjection
              (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w)) (z : E n) +
            inner ℝ ((tangentSpace S (φ u))ᗮ.starProjection
              (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w)) (z : E n) := by
            rw [horth, add_zero]; rfl
        _ = inner ℝ (fderiv ℝ φ u h₁ + (fderiv ℝ M u h₁) w) (z : E n) := by
            rw [← inner_add_left, hdec]
    have hdiff : inner ℝ ((lhs - rhs : tangentSpace S (φ u)) : E n)
        ((lhs - rhs : tangentSpace S (φ u)) : E n) = 0 := by
      calc inner ℝ ((lhs - rhs : tangentSpace S (φ u)) : E n)
              ((lhs - rhs : tangentSpace S (φ u)) : E n)
          = inner ℝ (lhs : E n) ((lhs - rhs : tangentSpace S (φ u)) : E n) -
            inner ℝ (rhs : E n) ((lhs - rhs : tangentSpace S (φ u)) : E n) := by
            rw [Submodule.coe_sub, inner_sub_left]
        _ = 0 := by
            rw [hproj (lhs - rhs), hinner_all (lhs - rhs), sub_self]
    exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hdiff))
  -- Now prove the local measure bound for any measurable B ⊆ W!
  refine ⟨W, hW_open, hp₀_W, hSW_meas, ?_⟩
  intro B hBW hB_meas
  let B' : Set (E d) := V ∩ φ ⁻¹' B
  have hB'_sub : B' ⊆ V := Set.inter_subset_left
  have hB'_meas : MeasurableSet B' := by
    have heq : B' = (Subtype.val : V → E d) '' ((fun u : V => φ u.1) ⁻¹' B) := by
      ext u
      simp only [B', Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨huV, huB⟩
        exact ⟨u, huV, huB, rfl⟩
      · rintro ⟨v, hvV, hvB, rfl⟩
        exact ⟨hvV, hvB⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hV_open.measurableSet).measurableSet_image.mpr
      (hB_meas.preimage (hφ_cd.continuousOn.restrict).measurable)
  have hφ_B' : φ '' B' = S ∩ B := by
    ext y
    constructor
    · rintro ⟨u, ⟨huV, huB⟩, rfl⟩
      exact ⟨hφ_in_S u huV, huB⟩
    · rintro ⟨hyS, hyB⟩
      have hySW : y ∈ S ∩ W := ⟨hyS, hBW hyB⟩
      rw [← hφ_img] at hySW
      obtain ⟨u, huV, rfl⟩ := hySW
      exact ⟨u, ⟨huV, hyB⟩, rfl⟩
  let Ω : Set (E d × E m) := {uw | uw.1 ∈ B' ∧ ‖M uw.1 uw.2‖ < t}
  have hΩ_meas : MeasurableSet Ω := by
    let Ω_open : Set (E d × E m) := {uw | uw.1 ∈ V ∧ ‖M uw.1 uw.2‖ < t}
    have hΩ_eq : Ω = (B' ×ˢ Set.univ) ∩ Ω_open := by
      ext ⟨u, w⟩
      simp only [Ω, Ω_open, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1, hB'_sub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hopen : IsOpen Ω_open := by
      have hM_app_cont : ContinuousOn (fun uw : E d × E m => ‖M uw.1 uw.2‖) (V ×ˢ Set.univ) := by
        have h1 : ContinuousOn (fun uw : E d × E m => M uw.1) (V ×ˢ Set.univ) :=
          hM_cd.continuousOn.comp continuousOn_fst (fun uw huw => huw.1)
        exact (h1.clm_apply continuousOn_snd).norm
      have heq' : Ω_open = (V ×ˢ Set.univ) ∩ (fun uw : E d × E m => ‖M uw.1 uw.2‖) ⁻¹' Set.Iio t := by
        ext ⟨u, w⟩; simp [Ω_open]
      rw [heq']
      exact hM_app_cont.isOpen_inter_preimage (hV_open.prod isOpen_univ) isOpen_Iio
    rw [hΩ_eq]
    exact (hB'_meas.prod MeasurableSet.univ).inter hopen.measurableSet
  -- Define the normal map Φ : E n → E n.
  let Φ : E n → E n := fun x =>
    φ ((appendCLE hdm).symm x).1 + M ((appendCLE hdm).symm x).1 ((appendCLE hdm).symm x).2
  have hcover : {y | ∃ p ∈ S ∩ B, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ⊆
      Φ '' (appendCLE hdm '' Ω) := by
    rintro y ⟨p, hp, ν, hν, hνt, rfl⟩
    rw [← hφ_B'] at hp
    obtain ⟨u, huB', rfl⟩ := hp
    have huV : u ∈ V := hB'_sub huB'
    have hν' : ν ∈ LinearMap.range (M u : E m →ₗ[ℝ] E n) := (hM_props u huV).2.symm ▸ hν
    obtain ⟨w, hw⟩ := hν'
    change M u w = ν at hw
    refine ⟨appendCLE hdm (u, w), ⟨(u, w), ⟨huB', by rw [hw]; exact hνt⟩, rfl⟩, ?_⟩
    simp [Φ, hw]
  -- Differentiability and Jacobian determinant of Φ on appendCLE hdm '' Ω.
  have hΦ_hasFDeriv : ∀ u ∈ V, ∀ w : E m,
      HasFDerivAt Φ
        (((fderiv ℝ φ u).comp (ContinuousLinearMap.fst ℝ (E d) (E m)) +
          ((M u).comp (ContinuousLinearMap.snd ℝ (E d) (E m)) +
            ((fderiv ℝ M u).comp (ContinuousLinearMap.fst ℝ (E d) (E m))).flip w)) ∘L
          (appendCLE hdm).symm.toContinuousLinearMap) (appendCLE hdm (u, w)) := by
    intro u hu w
    have hfst : HasFDerivAt (Prod.fst : E d × E m → E d)
        (ContinuousLinearMap.fst ℝ (E d) (E m)) (u, w) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : E d × E m → E m)
        (ContinuousLinearMap.snd ℝ (E d) (E m)) (u, w) := hasFDerivAt_snd
    have hφ_u : HasFDerivAt φ (fderiv ℝ φ u) (Prod.fst (u, w)) :=
      ((hφ_cd.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
    have hM_u : HasFDerivAt M (fderiv ℝ M u) (Prod.fst (u, w)) :=
      ((hM_cd.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by norm_num)).hasFDerivAt
    have ha : HasFDerivAt (fun p : E d × E m => φ p.1)
        ((fderiv ℝ φ u).comp (ContinuousLinearMap.fst ℝ (E d) (E m))) (u, w) :=
      hφ_u.comp (u, w) hfst
    have hb1 : HasFDerivAt (fun p : E d × E m => M p.1)
        ((fderiv ℝ M u).comp (ContinuousLinearMap.fst ℝ (E d) (E m))) (u, w) :=
      hM_u.comp (u, w) hfst
    have h1 : HasFDerivAt (fun p : E d × E m => φ p.1 + M p.1 p.2)
        ((fderiv ℝ φ u).comp (ContinuousLinearMap.fst ℝ (E d) (E m)) +
          ((M u).comp (ContinuousLinearMap.snd ℝ (E d) (E m)) +
            ((fderiv ℝ M u).comp (ContinuousLinearMap.fst ℝ (E d) (E m))).flip w))
        ((appendCLE hdm).symm (appendCLE hdm (u, w))) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ha.add (hb1.clm_apply hsnd)
    exact h1.comp (appendCLE hdm (u, w)) (appendCLE hdm).symm.toContinuousLinearMap.hasFDerivAt
  have hΦ_diff : ∀ x ∈ appendCLE hdm '' Ω,
      HasFDerivWithinAt Φ (fderiv ℝ Φ x) (appendCLE hdm '' Ω) x := by
    rintro _ ⟨⟨u, w⟩, ⟨huB', -⟩, rfl⟩
    exact (hΦ_hasFDeriv u (hB'_sub huB') w).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hΦ_det : ∀ u ∈ V, ∀ w : E m,
      |(fderiv ℝ Φ (appendCLE hdm (u, w))).det| =
        |LinearMap.det (LinearMap.id - A (φ u) (M u w))| *
          (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet *
          (M u : E m →ₗ[ℝ] E n).normDet := by
    intro u hu w
    have h2 := hΦ_hasFDeriv u hu w
    have hderiv_apply : ∀ δu : E d, ∀ δw : E m,
        fderiv ℝ Φ (appendCLE hdm (u, w)) (appendCLE hdm (δu, δw)) =
          fderiv ℝ φ u δu + (fderiv ℝ M u δu) w + M u δw := by
      intro δu δw
      rw [h2.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.flip_apply]
      abel
    set T := tangentSpace S (φ u)
    have hT_rank : Module.finrank ℝ T = d := by
      change Module.finrank ℝ (tangentSpace S (φ u)) = d
      rw [← hφ_range_T u hu, LinearMap.finrank_range_of_inj (hφ_inj_deriv u hu),
        finrank_euclideanSpace, Fintype.card_fin]
    let Dφ_T : E d →ₗ[ℝ] T :=
      (fderiv ℝ φ u : E d →ₗ[ℝ] E n).codRestrict T fun δu => hmemT u hu δu
    let B₁ : E d →ₗ[ℝ] T := (LinearMap.id - A (φ u) (M u w)) ∘ₗ Dφ_T
    have hmemN : ∀ δw : E m, M u δw ∈ Tᗮ := fun δw => by
      change M u δw ∈ normalSpace S (φ u)
      rw [← (hM_props u hu).2]
      exact LinearMap.mem_range.mpr ⟨δw, rfl⟩
    let B₂ : E m →ₗ[ℝ] Tᗮ :=
      (M u : E m →ₗ[ℝ] E n).codRestrict Tᗮ hmemN
    have hblk := abs_det_block_lower hdm T hT_rank (fderiv ℝ Φ (appendCLE hdm (u, w))) B₁ B₂
      (fun δu δw => by
        rw [ContinuousLinearMap.coe_coe, hderiv_apply, map_add,
          Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (hmemN δw),
          add_zero]
        exact hweingarten u hu w δu)
      (fun δw => by
        rw [ContinuousLinearMap.coe_coe, hderiv_apply, map_zero, map_zero,
          ContinuousLinearMap.zero_apply, zero_add, zero_add]
        exact Submodule.orthogonalProjection_mem_subspace_eq_self ⟨M u δw, hmemN δw⟩)
    rw [hblk, LinearMap.normDet_comp_of_finrank_eq Dφ_T (LinearMap.id - A (φ u) (M u w))
      (by rw [hT_rank, finrank_euclideanSpace, Fintype.card_fin]),
      LinearMap.normDet_eq_abs_det, LinearMap.normDet_codRestrict, LinearMap.normDet_codRestrict]
  -- Continuity of (u, w) ↦ ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm (u, w))).det| on Ω for Tonelli!
  have hΦ_cd_open : ContDiffOn ℝ 2 Φ (appendCLE hdm '' (V ×ˢ Set.univ)) := by
    have h1 : ContDiffOn ℝ 3 (fun p : E d × E m => φ p.1 + M p.1 p.2)
        (V ×ˢ Set.univ) := by
      have ha := hφ_cd.comp contDiffOn_fst (fun (p : E d × E m) (hp : p ∈ V ×ˢ Set.univ) => hp.1)
      have hb1 := hM_cd.comp contDiffOn_fst (fun (p : E d × E m) (hp : p ∈ V ×ˢ Set.univ) => hp.1)
      exact ha.add (hb1.clm_apply contDiffOn_snd)
    have h2 : ContDiffOn ℝ 3 Φ (appendCLE hdm '' (V ×ˢ Set.univ)) :=
      h1.comp ((appendCLE hdm).symm.toContinuousLinearMap.contDiff (n := 3)).contDiffOn
        (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := hx
          simpa using hp)
    exact h2.of_le (by norm_num)
  have hopen_dom : IsOpen (appendCLE hdm '' (V ×ˢ Set.univ)) := by
    have heq : appendCLE hdm '' (V ×ˢ Set.univ) = (appendCLE hdm).symm ⁻¹' (V ×ˢ Set.univ) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hx => ⟨(appendCLE hdm).symm x, hx, by simp⟩⟩
    rw [heq]
    exact (hV_open.prod isOpen_univ).preimage (appendCLE hdm).symm.continuous
  have hf_meas_prod : AEMeasurable
      (fun p : E d × E m =>
        Ω.indicator (fun p => ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) p)
      (volume.prod volume) := by
    have hcont : ContinuousOn (fun p : E d × E m =>
        ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) (V ×ˢ Set.univ) := by
      refine ENNReal.continuous_ofReal.continuousOn.comp
        (continuous_abs.continuousOn.comp
          (ContinuousLinearMap.continuous_det.continuousOn.comp ?_ (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
      have hfd : ContinuousOn (fun x => fderiv ℝ Φ x) (appendCLE hdm '' (V ×ˢ Set.univ)) :=
        fun x hx => ((hΦ_cd_open.contDiffAt (hopen_dom.mem_nhds hx)).fderiv_right (m := 1)
          (by norm_num)).continuousAt.continuousWithinAt
      exact hfd.comp (appendCLE hdm).continuous.continuousOn (fun p hp => ⟨p, hp, rfl⟩)
    have hsub : Ω ⊆ V ×ˢ Set.univ := fun p hp => ⟨hB'_sub hp.1, trivial⟩
    have hcont_Ω : ContinuousOn (fun p : E d × E m =>
        ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) Ω := hcont.mono hsub
    exact (aemeasurable_indicator_iff hΩ_meas).mpr (hcont_Ω.aemeasurable hΩ_meas)
  have hΩ_img_meas : MeasurableSet (appendCLE hdm '' Ω) := by
    have heq : appendCLE hdm '' Ω = (appendCLE hdm).symm ⁻¹' Ω := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hx => ⟨(appendCLE hdm).symm x, hx, by simp⟩⟩
    rw [heq]
    exact hΩ_meas.preimage (appendCLE hdm).symm.continuous.measurable
  -- Assemble the full chain of inequalities!
  have hmp := measurePreserving_appendCLE hdm
  calc volume {y | ∃ p ∈ S ∩ B, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν}
      ≤ volume (Φ '' (appendCLE hdm '' Ω)) := measure_mono hcover
    _ ≤ ∫⁻ x in appendCLE hdm '' Ω, ENNReal.ofReal |(fderiv ℝ Φ x).det| ∂volume :=
        MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume hΩ_img_meas hΦ_diff
    _ = ∫⁻ p in Ω, ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det| ∂(volume.prod volume) := by
        rw [← lintegral_indicator hΩ_img_meas, ← lintegral_indicator hΩ_meas,
          ← hmp.lintegral_comp_emb (appendCLE hdm).toHomeomorph.measurableEmbedding]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ Ω
        · have hp' : appendCLE hdm p ∈ appendCLE hdm '' Ω := ⟨p, hp, rfl⟩
          simp [Set.indicator, hp, hp']
        · have hp' : appendCLE hdm p ∉ appendCLE hdm '' Ω := by
            rintro ⟨q, hq, hqp⟩
            exact hp ((appendCLE hdm).injective hqp ▸ hq)
          simp [Set.indicator, hp, hp']
    _ = ∫⁻ u, (∫⁻ w, Ω.indicator
          (fun p => ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) (u, w) ∂volume)
          ∂volume := by
        rw [← lintegral_indicator hΩ_meas, MeasureTheory.lintegral_prod _ hf_meas_prod]
    _ = ∫⁻ u in B', ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet *
          (∫⁻ ν in ((normalSpace S (φ u) : Set (E n)) ∩ Metric.ball 0 t),
            ENNReal.ofReal |LinearMap.det (LinearMap.id - A (φ u) ν)| ∂μHE[m]) ∂volume := by
        rw [← lintegral_indicator hB'_meas]
        congr 1
        ext u
        by_cases hu : u ∈ B'
        · have huV : u ∈ V := hB'_sub hu
          simp only [Set.indicator_of_mem hu]
          have hinner_eq : (fun w : E m => Ω.indicator
              (fun p => ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) (u, w)) =
              ((M u) ⁻¹' Metric.ball 0 t).indicator (fun w =>
                ENNReal.ofReal (fderiv ℝ φ u : E d →ₗ[ℝ] E n).normDet *
                  (ENNReal.ofReal (M u : E m →ₗ[ℝ] E n).normDet *
                    ENNReal.ofReal |LinearMap.det (LinearMap.id - A (φ u) (M u w))|)) := by
            ext w
            have hmem_iff : (u, w) ∈ Ω ↔ w ∈ (M u) ⁻¹' Metric.ball 0 t := by
              simp [Ω, hu, Metric.mem_ball, dist_zero_right]
            by_cases hw : w ∈ (M u) ⁻¹' Metric.ball 0 t
            · rw [Set.indicator_of_mem (hmem_iff.mpr hw), Set.indicator_of_mem hw, hΦ_det u huV w,
                ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (LinearMap.normDet_nonneg _)),
                ENNReal.ofReal_mul (abs_nonneg _)]
              ring
            · rw [Set.indicator_of_notMem (mt hmem_iff.mp hw), Set.indicator_of_notMem hw]
          rw [hinner_eq,
            lintegral_indicator (Metric.isOpen_ball.measurableSet.preimage (M u).continuous.measurable),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            linear_map_lintegral_eq (M u) (hM_props u huV).1 (normalSpace S (φ u))
              (hM_props u huV).2 t (fun ν => ENNReal.ofReal |LinearMap.det (LinearMap.id - A (φ u) ν)|)]
        · simp only [Set.indicator_of_notMem hu]
          have hzero : ∀ w : E m, Ω.indicator
              (fun p => ENNReal.ofReal |(fderiv ℝ Φ (appendCLE hdm p)).det|) (u, w) = 0 := by
            intro w
            have hnot : (u, w) ∉ Ω := fun h => hu h.1
            simp [Set.indicator_of_notMem hnot]
          simp [hzero]
    _ ≤ ∫⁻ p in φ '' B', (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
          ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[m]) ∂μHE[d] :=
        chart_lintegral_le hV_open (hφ_cd.of_le (by norm_num)) hπ_cont hπφ
          (hφ_img ▸ hSW_meas) hφ_inj_deriv hB'_sub hB'_meas _
    _ = ∫⁻ p in S ∩ B, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
          ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[m]) ∂μHE[d] := by
        rw [hφ_B']

/-- Intermediate-dimensional strata (`0 < d < n`): Weyl's computation for the normal map. -/
lemma stratum_bound_mid {n d : ℕ} (S : Set (E n)) (hS : IsSmoothSubmanifold n d S)
    (hd0 : 0 < d) (hdn : d < n)
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p)
    (hA : ∀ p ∈ S, ∀ ν ∈ normalSpace S p, IsShapeOperator S p ν (A p ν)) (t : ℝ) :
    volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ≤
      curvatureTubeIntegral d S A t := by
  rcases Set.eq_empty_or_nonempty S with rfl | hSne
  · simp [curvatureTubeIntegral]
  choose W hW_open hW_mem hSW_meas hW_bound using fun p : S =>
    chart_bound S hS hd0 hdn A hA t p.1 p.2
  obtain ⟨K, hK_count, hK_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hS_cov : S ⊆ ⋃ p ∈ K, W p := by
    rw [hK_cov]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩
  have hK_ne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    have hx' := hS_cov hx
    obtain ⟨p, hpK, -⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨p, hpK⟩
  obtain ⟨seq, hseq⟩ := hK_count.exists_eq_range hK_ne
  let U_seq : ℕ → Set (E n) := fun k => W (seq k)
  let B : ℕ → Set (E n) := disjointed U_seq
  have hB_meas : ∀ k, MeasurableSet (B k) :=
    MeasurableSet.disjointed fun k => (hW_open (seq k)).measurableSet
  have hB_sub : ∀ k, B k ⊆ U_seq k := disjointed_subset U_seq
  have hS_eq : S = ⋃ k, S ∩ B k := by
    rw [← Set.inter_iUnion, iUnion_disjointed]
    have hU_eq : S ⊆ ⋃ k, U_seq k := by
      intro x hx
      have hx' := hS_cov hx
      rw [hseq] at hx'
      simpa [U_seq] using hx'
    exact (Set.inter_eq_left.mpr hU_eq).symm
  have hSB_meas : ∀ k, MeasurableSet (S ∩ B k) := by
    intro k
    have heq : S ∩ B k = (S ∩ U_seq k) ∩ B k := by
      ext x
      exact ⟨fun h => ⟨⟨h.1, hB_sub k h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [heq]
    exact (hSW_meas (seq k)).inter (hB_meas k)
  have hdisj : Pairwise fun i j => Disjoint (S ∩ B i) (S ∩ B j) :=
    (disjoint_disjointed U_seq).mono fun _ _ h =>
      h.mono Set.inter_subset_right Set.inter_subset_right
  have hT_cov : {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ⊆
      ⋃ k, {y | ∃ p ∈ S ∩ B k, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} := by
    rintro y ⟨p, hp, ν, hν, hνt, rfl⟩
    rw [hS_eq] at hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨k, p, hk, ν, hν, hνt, rfl⟩
  unfold curvatureTubeIntegral
  calc volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν}
      ≤ volume (⋃ k, {y | ∃ p ∈ S ∩ B k, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν}) :=
        measure_mono hT_cov
    _ ≤ ∑' k, volume {y | ∃ p ∈ S ∩ B k, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} :=
        measure_iUnion_le _
    _ ≤ ∑' k, ∫⁻ p in S ∩ B k, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
          ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - d]) ∂μHE[d] :=
        ENNReal.tsum_le_tsum fun k => hW_bound (seq k) (B k) (hB_sub k) (hB_meas k)
    _ = ∫⁻ p in ⋃ k, S ∩ B k, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
          ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - d]) ∂μHE[d] :=
        (lintegral_iUnion hSB_meas hdisj _).symm
    _ = ∫⁻ p in S, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
          ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - d]) ∂μHE[d] := by
        rw [← hS_eq]

/-- The bound for one stratum. -/
lemma stratum_bound {n d : ℕ} (S : Set (E n)) (hS : IsSmoothSubmanifold n d S)
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p)
    (hA : ∀ p ∈ S, ∀ ν ∈ normalSpace S p, IsShapeOperator S p ν (A p ν)) (t : ℝ) :
    volume {y | ∃ p ∈ S, ∃ ν ∈ normalSpace S p, ‖ν‖ < t ∧ y = p + ν} ≤
      curvatureTubeIntegral d S A t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact stratum_bound_zero S hS A t
  rcases lt_or_ge d n with hdn | hdn
  · exact stratum_bound_mid S hS hd hdn A hA t
  rcases eq_or_lt_of_le hdn with hdn' | hdn'
  · subst hdn'
    exact stratum_bound_full S hS A hA t
  · -- `d > n`: the stratum is empty
    have hE : S = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      obtain ⟨U, -, -, m, -, hdm, -⟩ := hS p hp
      omega
    subst hE
    simp

/-- Part (2): the curvature bound. -/
lemma part2 : ∀ (n : ℕ) (X : Set (E n)) (k : ℕ) (S : Fin k → Set (E n)) (dim : Fin k → ℕ),
      IsCompact X → IsWhitneyStratification n X k S dim →
      ∀ A : ∀ (i : Fin k) (p ν : E n), tangentSpace (S i) p →ₗ[ℝ] tangentSpace (S i) p,
      (∀ i, ∀ p ∈ S i, ∀ ν ∈ normalSpace (S i) p, IsShapeOperator (S i) p ν (A i p ν)) →
      ∀ t > (0 : ℝ), volume (Metric.thickening t X) ≤
        ∑ i, curvatureTubeIntegral (dim i) (S i) (A i) t := by
  intro n X k S dim hX hW A hA t _
  have hsm := hW.2.2.1
  calc volume (Metric.thickening t X)
      ≤ volume (⋃ i, {y | ∃ p ∈ S i, ∃ ν ∈ normalSpace (S i) p, ‖ν‖ < t ∧ y = p + ν}) :=
        measure_mono (tube_sub X k S dim hX hW t)
    _ ≤ ∑ i, volume {y | ∃ p ∈ S i, ∃ ν ∈ normalSpace (S i) p, ‖ν‖ < t ∧ y = p + ν} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, curvatureTubeIntegral (dim i) (S i) (A i) t :=
        Finset.sum_le_sum fun i _ => stratum_bound (S i) (hsm i) (A i) (hA i) t

end OMA.S_mo_414836

theorem OMA.solution : type_of% @OMA.S_mo_414836.main :=
  ⟨OMA.S_mo_414836.part1, OMA.S_mo_414836.part2⟩
