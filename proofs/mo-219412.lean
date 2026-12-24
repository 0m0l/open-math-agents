import OMAStatements.S_mo_219412

open Set MeasureTheory Filter OMA.S_mo_219412
open scoped NNReal Topology

private theorem square_subset_closed : square ⊆ closedSquare :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

private theorem square_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

private theorem compact_closedSquare : IsCompact closedSquare := isCompact_Icc.prod isCompact_Icc

private theorem integrable_square {q : Point → ℝ} (hq : Continuous q) :
    IntegrableOn q square :=
  (hq.continuousOn.integrableOn_compact compact_closedSquare).mono_set square_subset_closed

private theorem memLp_square {q : Point → ℝ} (hq : Continuous q) :
    MemLp q 2 (volume.restrict square) := by
  let : IsFiniteMeasure (volume.restrict square) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (lt_of_le_of_lt (measure_mono square_subset_closed)
        (compact_closedSquare.measure_lt_top (μ := volume)))⟩
  obtain ⟨bound, hbound⟩ := compact_closedSquare.exists_bound_of_continuousOn hq.continuousOn
  exact MemLp.of_bound hq.aestronglyMeasurable bound
    ((ae_restrict_mem square_open.measurableSet).mono fun p hp =>
      hbound p (square_subset_closed hp))

private theorem slice_x {φ : Point → ℝ} (hφ : ContDiff ℝ ⊤ φ) (p : Point) :
    HasDerivAt (fun x : ℝ => φ (x, p.2)) (fderiv ℝ φ p (1, 0)) p.1 := by
  have hline : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hline

private theorem slice_y {φ : Point → ℝ} (hφ : ContDiff ℝ ⊤ φ) (p : Point) :
    HasDerivAt (fun y : ℝ => φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 := by
  have hline : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hφ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hline

private theorem continuous_dx {φ : Point → ℝ} (hφ : ContDiff ℝ ⊤ φ) :
    Continuous (dx φ) := by
  have heq : dx φ = fun p => fderiv ℝ φ p (1, 0) :=
    funext fun p => (slice_x hφ p).deriv
  rw [heq]
  exact (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem continuous_dy {φ : Point → ℝ} (hφ : ContDiff ℝ ⊤ φ) :
    Continuous (dy φ) := by
  have heq : dy φ = fun p => fderiv ℝ φ p (0, 1) :=
    funext fun p => (slice_y hφ p).deriv
  rw [heq]
  exact (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem integrate_x {q : Point → ℝ} (hq : Continuous q)
    (hzero : ∀ y ∈ openInterval, (∫ x in openInterval, q (x, y)) = 0) :
    (∫ p in square, q p) = 0 := by
  have hprod : (volume : Measure Point).restrict square =
      (volume.restrict openInterval).prod (volume.restrict openInterval) := by
    exact (Measure.prod_restrict openInterval openInterval).symm
  have hi := integrable_square hq
  rw [IntegrableOn, hprod] at hi
  rw [hprod, integral_prod_symm q hi]
  change (∫ y in openInterval, ∫ x in openInterval, q (x, y)) = 0
  simpa only [integral_zero] using
    (setIntegral_congr_fun (μ := volume) (s := openInterval) isOpen_Ioo.measurableSet hzero)

private theorem integrate_y {q : Point → ℝ} (hq : Continuous q)
    (hzero : ∀ x ∈ openInterval, (∫ y in openInterval, q (x, y)) = 0) :
    (∫ p in square, q p) = 0 := by
  have hprod : (volume : Measure Point).restrict square =
      (volume.restrict openInterval).prod (volume.restrict openInterval) := by
    exact (Measure.prod_restrict openInterval openInterval).symm
  have hi := integrable_square hq
  rw [IntegrableOn, hprod] at hi
  rw [hprod, integral_prod q hi]
  change (∫ x in openInterval, ∫ y in openInterval, q (x, y)) = 0
  simpa only [integral_zero] using
    (setIntegral_congr_fun (μ := volume) (s := openInterval) isOpen_Ioo.measurableSet hzero)

private theorem interval_ftc {q Q : ℝ → ℝ} (hq : Continuous q)
    (hQ : ∀ x : ℝ, HasDerivAt Q (q x) x) :
    (∫ x in openInterval, q x) = Q 1 - Q 0 := by
  rw [openInterval, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQ x)
    (hq.intervalIntegrable 0 1)

private noncomputable def U (x : ℝ) : ℝ :=
  (4 / 9 : ℝ) * x ^ (9 / 4 : ℝ) - (4 / 13 : ℝ) * x ^ (13 / 4 : ℝ)

private noncomputable def G (x : ℝ) : ℝ := x ^ (5 / 4 : ℝ) - x ^ (9 / 4 : ℝ)

private noncomputable def H (x : ℝ) : ℝ :=
  (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) - (9 / 4 : ℝ) * x ^ (5 / 4 : ℝ)

-- The drift cancels the second derivative and zeroth order term in the interior.
private noncomputable def drift (x : ℝ) : ℝ := (H x - U x) / G x

private theorem deriv_U (x : ℝ) : HasDerivAt U (G x) x := by
  have h₁ := (Real.hasDerivAt_rpow_const (x := x) (p := 9 / 4) (Or.inr (by norm_num))).const_mul (4 / 9)
  have h₂ := (Real.hasDerivAt_rpow_const (x := x) (p := 13 / 4) (Or.inr (by norm_num))).const_mul (4 / 13)
  convert h₁.sub h₂ using 1 <;> first | rfl | (unfold G; ring_nf)

private theorem deriv_G (x : ℝ) : HasDerivAt G (H x) x := by
  have h₁ := Real.hasDerivAt_rpow_const (x := x) (p := 5 / 4) (Or.inr (by norm_num))
  have h₂ := Real.hasDerivAt_rpow_const (x := x) (p := 9 / 4) (Or.inr (by norm_num))
  convert h₁.sub h₂ using 1 <;> first | rfl | (unfold H; ring_nf)

private theorem continuous_U : Continuous U :=
  continuous_iff_continuousAt.mpr fun x => (deriv_U x).continuousAt

private theorem continuous_G : Continuous G :=
  continuous_iff_continuousAt.mpr fun x => (deriv_G x).continuousAt

private theorem continuous_H : Continuous H :=
  (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).sub
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))

private theorem G_pos {x : ℝ} (hx : x ∈ openInterval) : 0 < G x := by
  have hx₀ : 0 < x := hx.1
  have hx₁ : x < 1 := hx.2
  have hpow : x ^ (9 / 4 : ℝ) = x ^ (5 / 4 : ℝ) * x := by
    rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.rpow_add hx₀, Real.rpow_one]
  rw [G, hpow, ← mul_one_sub]
  exact mul_pos (Real.rpow_pos_of_pos hx₀ _) (sub_pos.mpr hx₁)

private theorem smooth_drift : ContDiffOn ℝ ⊤ drift openInterval := by
  have smooth (r : ℝ) : ContDiffOn ℝ ⊤ (fun x : ℝ => x ^ r) openInterval :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx.1)).contDiffWithinAt
  have hU : ContDiffOn ℝ ⊤ U openInterval :=
    (contDiffOn_const.mul (smooth _)).sub (contDiffOn_const.mul (smooth _))
  have hG : ContDiffOn ℝ ⊤ G openInterval := (smooth _).sub (smooth _)
  have hH : ContDiffOn ℝ ⊤ H openInterval :=
    (contDiffOn_const.mul (smooth _)).sub (contDiffOn_const.mul (smooth _))
  exact (hH.sub hU).div hG (fun _ hx => (G_pos hx).ne')

private theorem zero_drift_balance {x : ℝ} (hx : x ∈ openInterval) :
    drift x * G x = H x - U x :=
  div_mul_cancel₀ _ (G_pos hx).ne'

private theorem weak_gradient_counterexample :
    WeakGradient (fun p => U p.1) (fun p => G p.1) (fun _ => 0) := by
  refine ⟨memLp_square (continuous_U.comp continuous_fst),
    memLp_square (continuous_G.comp continuous_fst), memLp_square continuous_const, ?_⟩
  intro φ hφ hs
  have boundary_zero {p : Point} (hp : p ∉ square) : φ p = 0 := by
    by_contra hne
    exact hp (hs (subset_tsupport φ hne))
  constructor
  · apply integrate_x ((continuous_U.comp continuous_fst).mul (continuous_dx hφ) |>.add
      ((continuous_G.comp continuous_fst).mul hφ.continuous))
    intro y _
    rw [interval_ftc (Q := fun x => U x * φ (x, y))]
    · rw [boundary_zero (p := (1, y)) (fun hp => lt_irrefl 1 hp.1.2),
        boundary_zero (p := (0, y)) (fun hp => lt_irrefl 0 hp.1.1)]
      ring
    · exact (((continuous_U.comp continuous_fst).mul (continuous_dx hφ)).add
        ((continuous_G.comp continuous_fst).mul hφ.continuous)).comp
          (continuous_id.prodMk continuous_const)
    · intro x
      have hdx : HasDerivAt (fun t : ℝ => φ (t, y)) (dx φ (x, y)) x := by
        convert slice_x hφ (x, y) using 1
        exact (slice_x hφ (x, y)).deriv
      change HasDerivAt (fun t => U t * φ (t, y))
        (U x * dx φ (x, y) + G x * φ (x, y)) x
      convert (deriv_U x).mul hdx using 1 <;> first | rfl | ring
  · simp only [zero_mul, add_zero]
    apply integrate_y ((continuous_U.comp continuous_fst).mul (continuous_dy hφ))
    intro x _
    rw [interval_ftc (Q := fun y => U x * φ (x, y))]
    · rw [boundary_zero (p := (x, 1)) (fun hp => lt_irrefl 1 hp.2.2),
        boundary_zero (p := (x, 0)) (fun hp => lt_irrefl 0 hp.2.1)]
      ring
    · exact ((continuous_U.comp continuous_fst).mul (continuous_dy hφ)).comp
        (continuous_const.prodMk continuous_id)
    · intro y
      have hdy : HasDerivAt (fun t : ℝ => φ (x, t)) (dy φ (x, y)) y := by
        convert slice_y hφ (x, y) using 1
        exact (slice_y hφ (x, y)).deriv
      exact hdy.const_mul (U x)

private theorem neumann_counterexample :
    NeumannSolution drift (fun _ => 0) (fun _ => 0) (fun p => U p.1) := by
  refine ⟨fun p => G p.1, fun _ => 0, weak_gradient_counterexample, ?_, ?_⟩
  · rw [integrableOn_congr_fun (g := fun p => H p.1 - U p.1)
      ?_ square_open.measurableSet]
    · exact integrable_square ((continuous_H.sub continuous_U).comp continuous_fst)
    · intro p hp
      simpa only [zero_mul, add_zero] using zero_drift_balance hp.1
  · intro φ hφ
    calc
      _ = ∫ p in square, G p.1 * dx φ p + H p.1 * φ p := by
        apply setIntegral_congr_fun square_open.measurableSet
        intro p hp
        dsimp only
        rw [zero_drift_balance hp.1]
        ring
      _ = 0 := by
        apply integrate_x (((continuous_G.comp continuous_fst).mul (continuous_dx hφ)).add
          ((continuous_H.comp continuous_fst).mul hφ.continuous))
        intro y _
        rw [interval_ftc (Q := fun x => G x * φ (x, y))]
        · norm_num [G, Real.zero_rpow (show (5 / 4 : ℝ) ≠ 0 by norm_num),
            Real.zero_rpow (show (9 / 4 : ℝ) ≠ 0 by norm_num)]
        · exact (((continuous_G.comp continuous_fst).mul (continuous_dx hφ)).add
            ((continuous_H.comp continuous_fst).mul hφ.continuous)).comp
              (continuous_id.prodMk continuous_const)
        · intro x
          have hdx : HasDerivAt (fun t : ℝ => φ (t, y)) (dx φ (x, y)) x := by
            convert slice_x hφ (x, y) using 1
            exact (slice_x hφ (x, y)).deriv
          change HasDerivAt (fun t => G t * φ (t, y))
            (G x * dx φ (x, y) + H x * φ (x, y)) x
          convert (deriv_G x).mul hdx using 1 <;> first | rfl | ring

private theorem dx_eqOn {v w : Point → ℝ} (heq : EqOn v w square) :
    EqOn (dx v) (dx w) square := by
  intro p hp
  have hslice : (fun x : ℝ => v (x, p.2)) =ᶠ[𝓝 p.1] (fun x : ℝ => w (x, p.2)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun _ hx => heq ⟨hx, hp.2⟩
  exact hslice.deriv_eq

private theorem H_fourth_power {t : ℝ} (ht : 0 ≤ t) :
    H (t ^ 4) = (5 / 4 : ℝ) * t - (9 / 4 : ℝ) * t ^ 5 := by
  unfold H
  rw [← Real.rpow_natCast_mul ht 4, ← Real.rpow_natCast_mul ht 4]
  norm_num [show (4 : ℝ) * (1 / 4) = 1 by norm_num,
    show (4 : ℝ) * (5 / 4) = (5 : ℕ) by norm_num, Real.rpow_natCast]

private theorem no_regular_representative :
    ¬ HasRegularRepresentative (1 / 2) (fun p => U p.1) := by
  rintro ⟨v, hvae, hv, K, hK, _⟩
  have heq : EqOn v (fun p : Point => U p.1) square :=
    Measure.eqOn_open_of_ae_eq hvae square_open
      (hv.continuousOn.mono square_subset_closed) (continuous_U.comp continuous_fst).continuousOn
  have hdx : dx (fun p : Point => U p.1) = (fun p : Point => G p.1) :=
    funext fun p => (deriv_U p.1).deriv
  have hddx : dx (fun p : Point => G p.1) = (fun p : Point => H p.1) :=
    funext fun p => (deriv_G p.1).deriv
  have hessian_agrees := dx_eqOn (dx_eqOn heq)
  rw [hdx, hddx] at hessian_agrees
  let t : ℝ := 1 / (8 * ((K : ℝ) + 1))
  have hK₀ : 0 ≤ (K : ℝ) := K.coe_nonneg
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have ht_scale : (8 * ((K : ℝ) + 1)) * t = 1 := by
    dsimp [t]
    field_simp
  have ht₁ : t ≤ 1 / 8 := by nlinarith
  have htK : (K : ℝ) * t < 1 / 8 := by nlinarith
  -- These points are separated by at most t ^ 4, while the Hessian changes at order t.
  let p : Point := (t ^ 4, 1 / 2)
  let q : Point := ((t / 2) ^ 4, 1 / 2)
  have hp : p ∈ square := by
    change (0 < t ^ 4 ∧ t ^ 4 < 1) ∧ (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1)
    exact ⟨⟨by positivity, pow_lt_one₀ ht₀.le (by linarith) (by decide)⟩, by norm_num⟩
  have hq : q ∈ square := by
    change (0 < (t / 2) ^ 4 ∧ (t / 2) ^ 4 < 1) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1)
    exact ⟨⟨by positivity, pow_lt_one₀ (by positivity) (by linarith) (by decide)⟩, by norm_num⟩
  have hd : dist p q ≤ t ^ 4 := by
    have hpow : (t / 2) ^ 4 ≤ t ^ 4 := by gcongr; linarith
    rw [Prod.dist_eq]
    change max (dist (t ^ 4) ((t / 2) ^ 4)) (dist (1 / 2 : ℝ) (1 / 2)) ≤ t ^ 4
    rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpow)]
    linarith [show 0 ≤ (t / 2) ^ 4 by positivity]
  have hupper := hK.dist_le_of_le hp hq hd
  have hexponent : (t ^ 4) ^ (((1 / 2 : ℝ≥0) : ℝ)) = t ^ 2 := by
    rw [← Real.rpow_natCast_mul ht₀.le 4]
    norm_num [show (4 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hessian_agrees hp, hessian_agrees hq, hexponent] at hupper
  have hlow : t / 4 ≤ dist (H p.1) (H q.1) := by
    have hpow : t ^ 5 ≤ t ^ 2 :=
      pow_le_pow_of_le_one ht₀.le (by linarith) (by decide)
    have hsmall : t ^ 2 ≤ t / 8 := by
      nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht₁)]
    calc
      t / 4 ≤ H p.1 - H q.1 := by
        change t / 4 ≤ H (t ^ 4) - H ((t / 2) ^ 4)
        rw [H_fourth_power ht₀.le, H_fourth_power (by positivity)]
        nlinarith [show 0 ≤ (t / 2) ^ 5 by positivity]
      _ ≤ dist (H p.1) (H q.1) := by rw [Real.dist_eq]; exact le_abs_self _
  have hmul := mul_lt_mul_of_pos_right htK ht₀
  nlinarith [hlow.trans hupper]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219412.main) := by
  intro h
  apply no_regular_representative
  refine h (1 / 2) (by norm_num) (by norm_num) drift (fun _ => 0) (fun _ => 0)
    (fun p => U p.1) smooth_drift contDiffOn_const ?_ neumann_counterexample
  exact ⟨0, by simp [HolderOnWith]⟩
