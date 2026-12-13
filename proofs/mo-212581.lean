import OMAStatements.S_mo_212581

open MeasureTheory

/-- Disproof of L²-density of smooth kernel solutions via `P u = x u'` on `[-1, 1]` and `u = 1_{(0, 1]}`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro hall
  let c : Fin 2 → ℝ → ℝ := ![0, id]
  have hc : ∀ k : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (c k) := fun k => by
    fin_cases k
    · exact contDiff_const
    · exact contDiff_id
  let u : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun _ => 1)
  have htrans : ∀ (φ : ℝ → ℝ) (x : ℝ),
      ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x =
        - deriv (fun t => t * φ t) x := by
    intro φ x
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, zero_mul, zero_add]
    rfl
  have hu_mem : MemLp u 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have : Fact (volume (Set.Icc (-1 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · exact (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
    · by_cases hx : (0 : ℝ) < x <;> simp [u, hx]
  have hu_ker : OMA.S_mo_212581.InDistKer (-1) 1 c u := by
    refine ⟨hu_mem, fun φ hφ hsupp htsupp => ?_⟩
    have hcont_g : Continuous (fun t => t * φ t) := continuous_id.mul hφ.continuous
    have hderiv_g : ∀ x, HasDerivAt (fun t => t * φ t) (deriv (fun t => t * φ t) x) x :=
      fun x => ((contDiff_id.mul hφ).differentiable (by simp) x).hasDerivAt
    have hcont_dg : Continuous (fun x => - deriv (fun t => t * φ t) x) :=
      ((contDiff_id.mul hφ).continuous_deriv (by simp)).neg
    have hneg_zero : (∫ x in (-1 : ℝ)..0, u x *
        ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x) = 0 := by
      have hcongr : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
          u x * ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x = 0 := by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hnx : ¬ (0 : ℝ) < x := not_lt_of_ge hx.2
        simp [u, hnx]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hpos_zero : (∫ x in (0 : ℝ)..1, u x *
        ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x) = 0 := by
      have hcongr : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
          u x * ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x =
            - deriv (fun t => t * φ t) x := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        simp [u, hx.1, htrans]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun t => -(t * φ t)) (f' := fun t => - deriv (fun t => t * φ t) t)
        (fun x _ => (hderiv_g x).neg) (hcont_dg.intervalIntegrable 0 1)
      rw [hftc]
      have hnot1 : (1 : ℝ) ∉ tsupport φ := fun h => by
        have h1 := htsupp h
        norm_num at h1
      have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport hnot1
      simp [hφ1]
    have hi1 : IntervalIntegrable (fun x => u x *
        ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x)
        volume (-1) 0 := by
      refine ⟨?_, by simp [Set.Ioc_eq_empty]⟩
      refine (intervalIntegrable_const (c := (0 : ℝ))).1.congr_fun (fun x hx => ?_) measurableSet_Ioc
      have hnx : ¬ (0 : ℝ) < x := not_lt_of_ge hx.2
      simp [u, hnx]
    have hi2 : IntervalIntegrable (fun x => u x *
        ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x)
        volume 0 1 := by
      refine ⟨?_, by simp [Set.Ioc_eq_empty]⟩
      refine (hcont_dg.intervalIntegrable 0 1).1.congr_fun (fun x hx => ?_) measurableSet_Ioc
      simp [u, hx.1, htrans]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hneg_zero, hpos_zero, add_zero]
  obtain ⟨v, hv_smooth, hv_ker, hv_lt⟩ := hall (-1) 1 (by norm_num) 1 c hc u hu_ker (1 / 2) (by norm_num)
  let w : ℝ → ℝ := derivWithin v (Set.Icc (-1 : ℝ) 1)
  have hw_cont : ContinuousOn w (Set.Icc (-1 : ℝ) 1) :=
    hv_smooth.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hv_cont : ContinuousOn v (Set.Icc (-1 : ℝ) 1) := hv_smooth.continuousOn
  have hw_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt v (w x) x := by
    intro x hx
    have hdiff : DifferentiableAt ℝ v x :=
      (hv_smooth.differentiableOn (by simp) x (Set.Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)
    have heq : w x = deriv v x := by
      change derivWithin v (Set.Icc (-1 : ℝ) 1) x = deriv v x
      exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc (by norm_num)) x (Set.Ioo_subset_Icc_self hx))
    rw [heq]
    exact hdiff.hasDerivAt
  have hibp : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (-1 : ℝ) 1 →
      (∫ x in (-1 : ℝ)..1, (w x * x) * φ x) = 0 := by
    intro φ hφ hsupp htsupp
    have hF_cont : ContinuousOn (fun t => v t * (t * φ t)) (Set.Icc (-1 : ℝ) 1) :=
      hv_cont.mul (continuous_id.continuousOn.mul hφ.continuous.continuousOn)
    have hderiv_g : ∀ x, HasDerivAt (fun t => t * φ t) (deriv (fun t => t * φ t) x) x :=
      fun x => ((contDiff_id.mul hφ).differentiable (by simp) x).hasDerivAt
    have hF_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun t => v t * (t * φ t))
          (w x * (x * φ x) + v x * deriv (fun t => t * φ t) x) x := fun x hx =>
      (hw_deriv x hx).mul (hderiv_g x)
    have hint_sum : IntervalIntegrable
        (fun x => w x * (x * φ x) + v x * deriv (fun t => t * φ t) x) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have h1 : ContinuousOn (fun x => w x * (x * φ x)) (Set.Icc (-1 : ℝ) 1) :=
        hw_cont.mul (continuous_id.continuousOn.mul hφ.continuous.continuousOn)
      have h2 : ContinuousOn (fun x => v x * deriv (fun t => t * φ t) x) (Set.Icc (-1 : ℝ) 1) :=
        hv_cont.mul ((contDiff_id.mul hφ).continuous_deriv (by simp)).continuousOn
      exact h1.add h2
    have hint1 : IntervalIntegrable (fun x => w x * (x * φ x)) volume (-1) 1 :=
      (hw_cont.mul (continuous_id.continuousOn.mul hφ.continuous.continuousOn)).intervalIntegrable_of_Icc
        (by norm_num)
    have hint2 : IntervalIntegrable (fun x => v x * deriv (fun t => t * φ t) x) volume (-1) 1 :=
      (hv_cont.mul ((contDiff_id.mul hφ).continuous_deriv (by simp)).continuousOn).intervalIntegrable_of_Icc
        (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hF_cont hF_deriv hint_sum
    have hnot1 : (1 : ℝ) ∉ tsupport φ := fun h => by have h1 := htsupp h; norm_num at h1
    have hnotm1 : (-1 : ℝ) ∉ tsupport φ := fun h => by have h1 := htsupp h; norm_num at h1
    have hφ1 : φ 1 = 0 := image_eq_zero_of_notMem_tsupport hnot1
    have hφm1 : φ (-1) = 0 := image_eq_zero_of_notMem_tsupport hnotm1
    have hzero_sum : (∫ x in (-1 : ℝ)..1,
        w x * (x * φ x) + v x * deriv (fun t => t * φ t) x) = 0 := by
      rw [hftc, hφ1, hφm1]
      ring
    have hvker := hv_ker.2 φ hφ hsupp htsupp
    have hvker' : (∫ x in (-1 : ℝ)..1, v x * deriv (fun t => t * φ t) x) = 0 := by
      have heq : (fun x => v x *
          ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => c k t * φ t) x) =
          fun x => -(v x * deriv (fun t => t * φ t) x) := by
        ext x
        rw [htrans]
        ring
      rw [heq, intervalIntegral.integral_neg, neg_eq_zero] at hvker
      exact hvker
    rw [intervalIntegral.integral_add hint1 hint2, hvker', add_zero] at hzero_sum
    convert hzero_sum using 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hwx_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, w x * x = 0 := by
    intro x₀ hx₀
    by_contra hne
    let s : ℝ := if 0 < w x₀ * x₀ then 1 else -1
    have hs_pos : 0 < s * (w x₀ * x₀) := by
      dsimp only [s]
      split_ifs with h
      · simpa using h
      · have hlt : w x₀ * x₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
        nlinarith
    have hcont_g : ContinuousOn (fun x => s * (w x * x)) (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (hw_cont.mul continuous_id.continuousOn)
    have hcontAt : ContinuousWithinAt (fun x => s * (w x * x)) (Set.Icc (-1 : ℝ) 1) x₀ :=
      hcont_g x₀ (Set.Ioo_subset_Icc_self hx₀)
    have hnhds : ∀ᶠ x in nhdsWithin x₀ (Set.Icc (-1 : ℝ) 1), 0 < s * (w x * x) :=
      hcontAt.eventually (Ioi_mem_nhds hs_pos)
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx₀.1 hx₀.2), Metric.eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε_pos, hε⟩
    let δ : ℝ := min (ε / 2) (min (x₀ + 1) (1 - x₀) / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hε_pos) (half_pos (lt_min ?_ ?_)) <;> linarith [hx₀.1, hx₀.2]
    let b : ContDiffBump x₀ :=
      { rIn := δ / 2
        rOut := δ
        rIn_pos := half_pos hδ_pos
        rIn_lt_rOut := half_lt_self hδ_pos }
    have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
      intro y hy
      have hy_cb : y ∈ Metric.closedBall x₀ δ := by
        by_contra hnot
        have hopen : IsOpen (Metric.closedBall x₀ δ)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        have hev : (b : ℝ → ℝ) =ᶠ[nhds y] 0 := Filter.eventually_of_mem (hopen.mem_nhds hnot) fun z hz => by
          rw [Set.mem_compl_iff, Metric.mem_closedBall] at hz
          exact b.zero_of_le_dist (le_of_not_ge hz)
        exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hy
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy_cb
      have hδ1 : δ ≤ (x₀ + 1) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hδ2 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      constructor <;> linarith [hx₀.1, hx₀.2, hy_cb.1, hy_cb.2]
    have hzero_b := hibp b b.contDiff b.hasCompactSupport hb_supp
    have hpos_b : 0 < ∫ x in (-1 : ℝ)..1, (s * (w x * x)) * b x := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨x₀, Set.Ioo_subset_Icc_self hx₀, ?_⟩
      · exact hcont_g.mul b.continuous.continuousOn
      · intro x hx
        by_cases hbx : dist x x₀ < δ
        · have hxg : 0 < s * (w x * x) := hε (lt_of_lt_of_le hbx (min_le_left _ _ |>.trans (half_le_self hε_pos.le)))
          exact mul_nonneg hxg.le b.nonneg
        · have hb0 : b x = 0 := b.zero_of_le_dist (le_of_not_gt hbx)
          simp [hb0]
      · have hbx₀ : 0 < b x₀ := b.pos_of_mem_ball (Metric.mem_ball_self hδ_pos)
        exact mul_pos hs_pos hbx₀
    have heq_zero : (∫ x in (-1 : ℝ)..1, (s * (w x * x)) * b x) = 0 := by
      have heq_fn : (fun x => (s * (w x * x)) * b x) = fun x => s * ((w x * x) * b x) := by
        ext x; ring
      rw [heq_fn, intervalIntegral.integral_const_mul, hzero_b, mul_zero]
    exact absurd heq_zero hpos_b.ne'
  have hv_const_left : ∀ x ∈ Set.Icc (-1 : ℝ) 0, v x = v 0 := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (hv_cont.mono (Set.Icc_subset_Icc hx.1 (by norm_num)))
      (fun t ht => by
        have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, lt_trans ht.2 (by norm_num)⟩
        have hwx := hwx_zero t ht'
        have hw0 : w t = 0 := (mul_eq_zero.mp hwx).resolve_right ht.2.ne
        simpa [hw0] using hw_deriv t ht')
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hv_const_right : ∀ x ∈ Set.Ioc (0 : ℝ) 1, v x = v 0 := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hv_cont.mono (Set.Icc_subset_Icc (by norm_num) hx.2))
      (fun t ht => by
        have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans (by norm_num) ht.1, lt_of_lt_of_le ht.2 hx.2⟩
        have hwx := hwx_zero t ht'
        have hw0 : w t = 0 := (mul_eq_zero.mp hwx).resolve_right ht.1.ne'
        simpa [hw0] using hw_deriv t ht')
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hint_sq1 : IntervalIntegrable (fun x => (u x - v x) ^ 2) volume (-1) 0 := by
    refine ⟨?_, by simp [Set.Ioc_eq_empty]⟩
    have hcont1 : ContinuousOn (fun x => ((0 : ℝ) - v x) ^ 2) (Set.Icc (-1 : ℝ) 0) :=
      ((continuousOn_const (c := (0 : ℝ))).sub (hv_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))).pow 2
    refine (hcont1.intervalIntegrable_of_Icc (by norm_num)).1.congr_fun (fun x hx => ?_) measurableSet_Ioc
    have hnx : ¬ (0 : ℝ) < x := not_lt_of_ge hx.2
    simp [u, hnx]
  have hint_sq2 : IntervalIntegrable (fun x => (u x - v x) ^ 2) volume 0 1 := by
    refine ⟨?_, by simp [Set.Ioc_eq_empty]⟩
    have hcont2 : ContinuousOn (fun x => ((1 : ℝ) - v x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (1 : ℝ))).sub (hv_cont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))).pow 2
    refine (hcont2.intervalIntegrable_of_Icc (by norm_num)).1.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp [u, hx.1]
  have hev1 : (∫ x in (-1 : ℝ)..0, (u x - v x) ^ 2) = v 0 ^ 2 := by
    have hcongr : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, (u x - v x) ^ 2 = v 0 ^ 2 := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hnx : ¬ (0 : ℝ) < x := not_lt_of_ge hx.2
      rw [hv_const_left x hx]
      simp [u, hnx]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    norm_num
  have hev2 : (∫ x in (0 : ℝ)..1, (u x - v x) ^ 2) = (1 - v 0) ^ 2 := by
    have hcongr : ∀ x ∈ Set.uIoc (0 : ℝ) 1, (u x - v x) ^ 2 = (1 - v 0) ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rw [hv_const_right x hx]
      simp [u, hx.1]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr), intervalIntegral.integral_const]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_sq1 hint_sq2, hev1, hev2] at hv_lt
  nlinarith [sq_nonneg (v 0 - 1 / 2)]
