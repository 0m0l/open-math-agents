import OMAStatements.S_mo_132259

open OMA.S_mo_132259 MeasureTheory Laplacian

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def zt (L : ℝ) (x : E2) : ℝ :=
  Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))

lemma zt_hasFDerivAt (L : ℝ) (x : E2) :
    HasFDerivAt (zt L)
      ((deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))) •
        (-L⁻¹ • ((1 + ‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)))) x := by
  have h1 : HasFDerivAt (fun x : E2 => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E2 => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ x) x := h1.const_add 1
  have hpos : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h3 := h2.log hpos
  have h4 := (h3.const_mul L⁻¹).const_sub 2
  have h5 := ((Real.smoothTransition.contDiff (n := 1)).contDiffAt.differentiableAt
      (by simp)).hasDerivAt.comp_hasFDerivAt x h4
  refine h5.congr_fderiv ?_
  ext w
  simp

lemma zt_fderiv (L : ℝ) (x w : E2) :
    fderiv ℝ (zt L) x w = deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2)) *
      (-(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * inner ℝ x w)))) := by
  rw [(zt_hasFDerivAt L x).fderiv]
  simp [innerSL_apply_apply]

lemma zt_contDiff (L : ℝ) : ContDiff ℝ 1 (zt L) := by
  unfold zt
  refine (Real.smoothTransition.contDiff (n := 1)).comp ?_
  refine contDiff_const.sub (contDiff_const.mul ?_)
  refine ContDiff.log ?_ (fun x => by positivity)
  exact contDiff_const.add (contDiff_norm_sq ℝ)

lemma st_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) := by
    have := (Real.smoothTransition.contDiff (n := 1))
    exact this.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (by simpa using hM t ht) (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with h | h
      · have h' : t < 0 := by simpa using h
        have : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds h'] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        simp [this.deriv_eq]
      · have h' : 1 < t := by simpa using h
        have : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h'] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        simp [this.deriv_eq]
    simp [h0]


lemma st_deriv_neg {a : ℝ} (h : a < 0) : deriv Real.smoothTransition a = 0 := by
  have : Real.smoothTransition =ᶠ[nhds a] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  simp [this.deriv_eq]

noncomputable def Mst : ℝ := st_deriv_bound.choose

lemma Mst_nonneg : 0 ≤ Mst := st_deriv_bound.choose_spec.1

lemma Mst_bound (t : ℝ) : |deriv Real.smoothTransition t| ≤ Mst := st_deriv_bound.choose_spec.2 t

noncomputable def ei (i : Fin 2) : E2 := EuclideanSpace.single i 1

lemma zt_grad_le (L : ℝ) (x : E2) :
    ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 ≤ 4 * Mst ^ 2 * (L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
  have hr : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hd : (deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))) ^ 2 ≤ Mst ^ 2 := by
    have := Mst_bound (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))
    exact sq_le_sq' (by linarith [abs_le.mp this]) (by linarith [abs_le.mp this])
  simp only [Fin.sum_univ_two, zt_fderiv, ei, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  set d := deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))
  have hq : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have key : (d * -(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * x 0)))) ^ 2
      + (d * -(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * x 1)))) ^ 2
      = 4 * d ^ 2 * L⁻¹ ^ 2 * (((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) := by
    rw [hr]; ring
  rw [key]
  have h2 : ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2)⁻¹ := by
    have : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
    have hqi : 0 < (1 + ‖x‖ ^ 2)⁻¹ := inv_pos.mpr hq
    calc ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 ≤ ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) :=
          by gcongr
      _ = (1 + ‖x‖ ^ 2)⁻¹ := by field_simp
  have h3 : 0 ≤ ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 := by positivity
  calc 4 * d ^ 2 * L⁻¹ ^ 2 * (((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2)
      ≤ 4 * Mst ^ 2 * L⁻¹ ^ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
        have : 0 ≤ L⁻¹ ^ 2 := by positivity
        have h4 : 4 * d ^ 2 * L⁻¹ ^ 2 ≤ 4 * Mst ^ 2 * L⁻¹ ^ 2 := by gcongr
        calc _ ≤ 4 * Mst ^ 2 * L⁻¹ ^ 2 * (((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h4 h3
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma zt_grad_zero (L : ℝ) (hL : 0 < L) (x : E2) (hx : Real.exp L < ‖x‖) :
    ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 = 0 := by
  have h1 : Real.exp (2 * L) < 1 + ‖x‖ ^ 2 := by
    have : Real.exp (2 * L) = Real.exp L ^ 2 := by rw [← Real.exp_nat_mul]; norm_num [two_mul]
    have h0 : 0 < Real.exp L := Real.exp_pos L
    rw [this]; nlinarith
  have h2 : 2 * L < Real.log (1 + ‖x‖ ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact h1
  have h3 : 2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2) < 0 := by
    have : 2 < L⁻¹ * Real.log (1 + ‖x‖ ^ 2) := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hL]; linarith
    linarith
  simp [zt_fderiv, st_deriv_neg h3]

lemma radial_integral (c L : ℝ) (hL : 1 ≤ L) (hc : 0 ≤ c) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E2 - 1) •
      (Set.Iic (Real.exp L)).indicator (fun r : ℝ => c / (1 + r ^ 2)) y ≤ c * (3 * L) / 2 := by
  have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
  have e1 : ∀ y : ℝ, y ^ (Module.finrank ℝ E2 - 1) •
      (Set.Iic (Real.exp L)).indicator (fun r : ℝ => c / (1 + r ^ 2)) y
      = (Set.Iic (Real.exp L)).indicator (fun y : ℝ => y * (c / (1 + y ^ 2))) y := by
    intro y
    rw [hfin]
    by_cases hy : y ∈ Set.Iic (Real.exp L) <;> simp [Set.indicator, hy]
  simp only [e1]
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (Real.exp_pos L).le]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (Real.exp L),
      HasDerivAt (fun y : ℝ => c / 2 * Real.log (1 + y ^ 2)) (y * (c / (1 + y ^ 2))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 := (h1.log (by positivity)).const_mul (c / 2)
    refine h2.congr_deriv ?_
    have hq : (1 + y ^ 2) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h3 : Real.log (1 + Real.exp L ^ 2) ≤ 3 * L := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h4 : (1 : ℝ) ≤ Real.exp L := by
        have := Real.add_one_le_exp L; linarith
      have h5 : 2 ≤ Real.exp L := by
        have := Real.add_one_le_exp L; linarith
      have h6 : Real.exp (3 * L) = Real.exp L ^ 2 * Real.exp L := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring_nf
      rw [h6]; nlinarith [sq_nonneg (Real.exp L)]
    simp only [zero_pow two_ne_zero, add_zero, Real.log_one, mul_zero, sub_zero]
    have : 0 ≤ c / 2 := by positivity
    calc c / 2 * Real.log (1 + Real.exp L ^ 2) ≤ c / 2 * (3 * L) := by gcongr
      _ = c * (3 * L) / 2 := by ring
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intro x; positivity)

lemma zt_energy : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    ∫ x : E2, ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 ≤ K / L := by
  refine ⟨12 * (volume.real (Metric.ball (0 : E2) 1)) * Mst ^ 2, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  set c : ℝ := 4 * Mst ^ 2 * (L⁻¹) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set h : ℝ → ℝ := (Set.Iic (Real.exp L)).indicator (fun r : ℝ => c / (1 + r ^ 2)) with hh
  have hH : ∀ x : E2, h ‖x‖ =
      (Metric.closedBall (0 : E2) (Real.exp L)).indicator (fun x : E2 => c / (1 + ‖x‖ ^ 2)) x := by
    intro x
    by_cases hx : ‖x‖ ≤ Real.exp L
    · have : x ∈ Metric.closedBall (0 : E2) (Real.exp L) := by simpa using hx
      simp [hh, Set.indicator, hx, this]
    · have : x ∉ Metric.closedBall (0 : E2) (Real.exp L) := by simpa using hx
      simp [hh, Set.indicator, hx, this]
  have hint : Integrable (fun x : E2 => h ‖x‖) volume := by
    simp_rw [hH]
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    exact (by fun_prop (disch := intro x; positivity) : Continuous fun x : E2 => c / (1 + ‖x‖ ^ 2)).continuousOn
  have hle : ∀ x : E2, ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 ≤ h ‖x‖ := by
    intro x
    by_cases hx : ‖x‖ ≤ Real.exp L
    · simp only [hh, Set.indicator, Set.mem_Iic, hx, if_true]
      have := zt_grad_le L x
      rw [hc, div_eq_mul_inv]; exact this
    · have hx' : Real.exp L < ‖x‖ := not_le.mp hx
      rw [zt_grad_zero L hL0 x hx']
      simp only [hh, Set.indicator, Set.mem_Iic, hx, if_false, le_refl]
  have hnn : ∀ x : E2, 0 ≤ ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 := fun x => by positivity
  calc ∫ x : E2, ∑ i, (fderiv ℝ (zt L) x (ei i)) ^ 2 ≤ ∫ x : E2, h ‖x‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hint
          (Filter.Eventually.of_forall hle)
    _ = (Module.finrank ℝ E2 : ℝ) * (volume.real (Metric.ball (0 : E2) 1) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E2 - 1) • h y) := by
        rw [integral_fun_norm_addHaar volume h]; simp
    _ ≤ 2 * (volume.real (Metric.ball (0 : E2) 1) * (c * (3 * L) / 2)) := by
        have hfin : (Module.finrank ℝ E2 : ℝ) = 2 := by simp [E2]
        rw [hfin]
        have := radial_integral c L hL hc0
        have hV : 0 ≤ volume.real (Metric.ball (0 : E2) 1) := measureReal_nonneg
        gcongr
    _ = 12 * (volume.real (Metric.ball (0 : E2) 1)) * Mst ^ 2 / L := by
        rw [hc]; field_simp; ring

noncomputable def Dd (φ : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ := fderiv ℝ φ x (ei i)

lemma Dd_contDiff {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (i : Fin 2) : ContDiff ℝ 1 (Dd φ i) := by
  have h : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  exact h.clm_apply contDiff_const

lemma lap_eq {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E2) :
    Δ φ x = ∑ i, Dd (Dd φ i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfl : fderiv ℝ (Dd φ i) x = (fderiv ℝ (fderiv ℝ φ) x).flip (ei i) := by
    unfold Dd
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [iteratedFDeriv_two_apply]
  simp [Dd, hfl, ei]

noncomputable def Fv (u v : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ :=
  u x * Dd v i x - v x * Dd u i x

lemma Fv_contDiff {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : Fin 2) :
    ContDiff ℝ 1 (Fv u v i) := by
  unfold Fv
  exact ((hu.of_le (by norm_num)).mul (Dd_contDiff hv i)).sub
    ((hv.of_le (by norm_num)).mul (Dd_contDiff hu i))

lemma Fv_deriv {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : Fin 2) (x : E2) :
    fderiv ℝ (Fv u v i) x (ei i) = u x * Dd (Dd v i) i x - v x * Dd (Dd u i) i x := by
  have h1 : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)) x
  have h2 : DifferentiableAt ℝ v x := (hv.differentiable (by norm_num)) x
  have h3 : DifferentiableAt ℝ (Dd v i) x := ((Dd_contDiff hv i).differentiable one_ne_zero) x
  have h4 : DifferentiableAt ℝ (Dd u i) x := ((Dd_contDiff hu i).differentiable one_ne_zero) x
  have h5 := (h1.hasFDerivAt.mul h3.hasFDerivAt).sub (h2.hasFDerivAt.mul h4.hasFDerivAt)
  have h6 : Fv u v i = u * Dd v i - v * Dd u i := rfl
  rw [h6, h5.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  have e1 : fderiv ℝ u x (ei i) = Dd u i x := rfl
  have e2 : fderiv ℝ v x (ei i) = Dd v i x := rfl
  have e3 : fderiv ℝ (Dd v i) x (ei i) = Dd (Dd v i) i x := rfl
  have e4 : fderiv ℝ (Dd u i) x (ei i) = Dd (Dd u i) i x := rfl
  rw [e1, e2, e3, e4]
  ring

lemma Fv_div {u v f g : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hv' : ∀ x, Δ v x = g x * v x) (hu' : ∀ x, Δ u x = (f x + g x) * u x) (x : E2) :
    ∑ i, fderiv ℝ (Fv u v i) x (ei i) = - (f x * u x * v x) := by
  simp only [Fv_deriv hu hv, Finset.sum_sub_distrib, ← Finset.mul_sum, ← lap_eq hu, ← lap_eq hv,
    hv', hu']
  ring

lemma psi_Dd {u v ζ : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hζ : ContDiff ℝ 1 ζ)
    (hv0 : ∀ x, 0 < v x) (i : Fin 2) (x : E2) :
    Dd (fun x => ζ x ^ 2 * u x * (v x)⁻¹) i x =
      2 * ζ x * Dd ζ i x * u x * (v x)⁻¹ + ζ x ^ 2 * Dd u i x * (v x)⁻¹
        - ζ x ^ 2 * u x * ((v x) ^ 2)⁻¹ * Dd v i x := by
  have h1 : HasFDerivAt ζ (fderiv ℝ ζ x) x := ((hζ.differentiable one_ne_zero) x).hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u x) x := ((hu.differentiable (by norm_num)) x).hasFDerivAt
  have h3 : HasFDerivAt v (fderiv ℝ v x) x := ((hv.differentiable (by norm_num)) x).hasFDerivAt
  have h4 := (hasDerivAt_inv (hv0 x).ne').comp_hasFDerivAt x h3
  have h5 := ((h1.pow 2).mul h2).mul h4
  unfold Dd
  have h6 : HasFDerivAt (fun x => ζ x ^ 2 * u x * (v x)⁻¹) _ x := h5
  rw [h6.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp
  ring

lemma psi_pointwise {u v ζ : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hζ : ContDiff ℝ 1 ζ) (hv0 : ∀ x, 0 < v x) (i : Fin 2) (x : E2) :
    Dd (fun x => ζ x ^ 2 * u x * (v x)⁻¹) i x * Fv u v i x ≤
      -(1 / 2) * (ζ x ^ 2 * Fv u v i x ^ 2 / v x ^ 2) + 2 * (u x ^ 2 * Dd ζ i x ^ 2) := by
  rw [psi_Dd hu hv hζ hv0 i x]
  have hvx : v x ≠ 0 := (hv0 x).ne'
  have key : (2 * ζ x * Dd ζ i x * u x * (v x)⁻¹ + ζ x ^ 2 * Dd u i x * (v x)⁻¹
        - ζ x ^ 2 * u x * ((v x) ^ 2)⁻¹ * Dd v i x) * Fv u v i x
      = 2 * (ζ x * Fv u v i x / v x) * (u x * Dd ζ i x) - (ζ x * Fv u v i x / v x) ^ 2 := by
    unfold Fv
    field_simp
    ring
  rw [key]
  have : ζ x ^ 2 * Fv u v i x ^ 2 / v x ^ 2 = (ζ x * Fv u v i x / v x) ^ 2 := by
    field_simp
  rw [this]
  nlinarith [sq_nonneg ((ζ x * Fv u v i x / v x) - 2 * (u x * Dd ζ i x))]

lemma energy_ineq {u v f g ζ : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : ∀ x, 0 < u x) (hv0 : ∀ x, 0 < v x) (hf : ∀ x, 0 ≤ f x)
    (hv' : ∀ x, Δ v x = g x * v x) (hu' : ∀ x, Δ u x = (f x + g x) * u x)
    (hζ : ContDiff ℝ 1 ζ) (hcs : HasCompactSupport ζ) :
    ∫ x, ζ x ^ 2 * (∑ i, Fv u v i x ^ 2) / v x ^ 2 ≤ 4 * ∫ x, u x ^ 2 * ∑ i, Dd ζ i x ^ 2 := by
  set ψ : E2 → ℝ := fun x => ζ x ^ 2 * u x * (v x)⁻¹ with hψdef
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hvne : ∀ x, v x ≠ 0 := fun x => (hv0 x).ne'
  have hψ : ContDiff ℝ 1 ψ := ((hζ.pow 2).mul hu1).mul (hv1.inv hvne)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro hcs (fun x hx => ?_)
    simp [hψdef, image_eq_zero_of_notMem_tsupport hx]
  have hcsof : ∀ h : E2 → ℝ, (∀ x, ζ x = 0 → h x = 0) → HasCompactSupport h := by
    intro h hh
    exact HasCompactSupport.intro hcs (fun x hx => hh x (image_eq_zero_of_notMem_tsupport hx))
  have hdψ : ∀ i, HasCompactSupport (Dd ψ i) := fun i => hψc.fderiv_apply ℝ (ei i)
  have hDψc : ∀ i, Continuous (Dd ψ i) := fun i =>
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hFi : ∀ i, ContDiff ℝ 1 (Fv u v i) := fun i => Fv_contDiff hu hv i
  have hdF : ∀ i, Continuous (fun x => fderiv ℝ (Fv u v i) x (ei i)) := fun i =>
    (((hFi i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have int1 : ∀ i, Integrable (fun x => Dd ψ i x * Fv u v i x) := fun i =>
    ((hDψc i).mul (hFi i).continuous).integrable_of_hasCompactSupport (hdψ i).mul_right
  have int2 : ∀ i, Integrable (fun x => ψ x * fderiv ℝ (Fv u v i) x (ei i)) := fun i =>
    (hψ.continuous.mul (hdF i)).integrable_of_hasCompactSupport hψc.mul_right
  have int3 : ∀ i, Integrable (fun x => ψ x * Fv u v i x) := fun i =>
    (hψ.continuous.mul (hFi i).continuous).integrable_of_hasCompactSupport hψc.mul_right
  have IBP : ∀ i, ∫ x, ψ x * fderiv ℝ (Fv u v i) x (ei i) =
      - ∫ x, Dd ψ i x * Fv u v i x := by
    intro i
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int1 i) (int2 i)
      (int3 i) (fun x _ => (hψ.differentiable one_ne_zero) x)
      (fun x _ => ((hFi i).differentiable one_ne_zero) x)
  -- sum of the two integrations by parts
  have hsum : (∫ x, ψ x * fderiv ℝ (Fv u v 0) x (ei 0)) + (∫ x, ψ x * fderiv ℝ (Fv u v 1) x (ei 1))
      = ∫ x, ψ x * (-(f x * u x * v x)) := by
    rw [← integral_add (int2 0) (int2 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have := Fv_div hu hv hv' hu' x
    simp only [Fin.sum_univ_two] at this
    simp only [← mul_add, this]
  have hψnn : ∀ x, 0 ≤ ψ x := fun x => by
    have := hu0 x; have := hv0 x
    simp only [hψdef]; positivity
  have hnp : ∫ x, ψ x * (-(f x * u x * v x)) ≤ 0 := by
    refine integral_nonpos fun x => ?_
    show ψ x * (-(f x * u x * v x)) ≤ 0
    have := hf x; have := hu0 x; have := hv0 x
    have : 0 ≤ f x * u x * v x := by positivity
    have := hψnn x
    nlinarith
  have h0 : 0 ≤ ∫ x, (Dd ψ 0 x * Fv u v 0 x + Dd ψ 1 x * Fv u v 1 x) := by
    rw [integral_add (int1 0) (int1 1)]
    have e0 := IBP 0
    have e1 := IBP 1
    linarith
  -- pointwise bound
  set A : E2 → ℝ := fun x => ζ x ^ 2 * (Fv u v 0 x ^ 2 + Fv u v 1 x ^ 2) / v x ^ 2 with hA
  set B : E2 → ℝ := fun x => u x ^ 2 * (Dd ζ 0 x ^ 2 + Dd ζ 1 x ^ 2) with hB
  have hAc : Continuous A := by
    have c0 := (hFi 0).continuous
    have c1 := (hFi 1).continuous
    have cv := hv.continuous
    simp only [hA]
    exact (((hζ.continuous.pow 2).mul ((c0.pow 2).add (c1.pow 2))).div (cv.pow 2)
      (fun x => pow_ne_zero 2 (hvne x)))
  have hAcs : HasCompactSupport A :=
    hcsof A (fun x hx => by simp [hA, hx])
  have hBc : Continuous B := by
    have d0 : Continuous (Dd ζ 0) := (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have d1 : Continuous (Dd ζ 1) := (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    simp only [hB]
    exact (hu.continuous.pow 2).mul ((d0.pow 2).add (d1.pow 2))
  have hBcs : HasCompactSupport B := by
    have d0 : HasCompactSupport (Dd ζ 0) := hcs.fderiv_apply ℝ (ei 0)
    have d1 : HasCompactSupport (Dd ζ 1) := hcs.fderiv_apply ℝ (ei 1)
    have := (HasCompactSupport.mul_left (f := fun x => u x ^ 2)
      ((d0.mul_left (f := Dd ζ 0)).add (d1.mul_left (f := Dd ζ 1))))
    refine HasCompactSupport.intro this (fun x hx => ?_)
    have hx' := image_eq_zero_of_notMem_tsupport hx
    simp only [hB]
    simp only [Pi.mul_apply, Pi.add_apply] at hx'
    linarith [hx', (by ring : u x ^ 2 * (Dd ζ 0 x ^ 2 + Dd ζ 1 x ^ 2) =
      u x ^ 2 * (Dd ζ 0 x * Dd ζ 0 x + Dd ζ 1 x * Dd ζ 1 x))]
  have hAi : Integrable A := hAc.integrable_of_hasCompactSupport hAcs
  have hBi : Integrable B := hBc.integrable_of_hasCompactSupport hBcs
  have hle : ∫ x, (Dd ψ 0 x * Fv u v 0 x + Dd ψ 1 x * Fv u v 1 x) ≤
      ∫ x, (-(1 / 2) * A x + 2 * B x) := by
    refine integral_mono ((int1 0).add (int1 1)) ((hAi.const_mul _).add (hBi.const_mul _))
      (fun x => ?_)
    have p0 := psi_pointwise hu hv hζ hv0 0 x
    have p1 := psi_pointwise hu hv hζ hv0 1 x
    simp only [hA, hB]
    have e : ∀ a b : ℝ, ζ x ^ 2 * (a ^ 2 + b ^ 2) / v x ^ 2 =
        ζ x ^ 2 * a ^ 2 / v x ^ 2 + ζ x ^ 2 * b ^ 2 / v x ^ 2 := fun a b => by ring
    rw [e]
    linarith
  rw [integral_add (hAi.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul]
    at hle
  simp only [Fin.sum_univ_two]
  change ∫ x, A x ≤ 4 * ∫ x, B x
  linarith

lemma zt_nonneg (L : ℝ) (x : E2) : 0 ≤ zt L x := Real.smoothTransition.nonneg _

lemma zt_eq_one {L : ℝ} (hL : 0 < L) {x : E2} (h : Real.log (1 + ‖x‖ ^ 2) ≤ L) : zt L x = 1 := by
  unfold zt
  apply Real.smoothTransition.one_of_one_le
  have : L⁻¹ * Real.log (1 + ‖x‖ ^ 2) ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left h (by positivity)
  rw [inv_mul_cancel₀ hL.ne'] at this
  linarith

lemma zt_mono {L L' : ℝ} (hL : 0 < L) (h : L ≤ L') (x : E2) : zt L x ≤ zt L' x := by
  unfold zt
  apply Real.smoothTransition.monotone
  have h1 : L'⁻¹ ≤ L⁻¹ := inv_anti₀ hL h
  have h2 : 0 ≤ Real.log (1 + ‖x‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖])
  nlinarith

lemma zt_cs {L : ℝ} (hL : 0 < L) : HasCompactSupport (zt L) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (Real.exp L)) (fun x hx => ?_)
  have hx' : Real.exp L < ‖x‖ := by simpa using hx
  have h1 : Real.exp (2 * L) < 1 + ‖x‖ ^ 2 := by
    have : Real.exp (2 * L) = Real.exp L ^ 2 := by rw [← Real.exp_nat_mul]; norm_num [two_mul]
    have h0 : 0 < Real.exp L := Real.exp_pos L
    rw [this]; nlinarith
  have h2 : 2 * L < Real.log (1 + ‖x‖ ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact h1
  have h3 : 2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2) ≤ 0 := by
    have : 2 < L⁻¹ * Real.log (1 + ‖x‖ ^ 2) := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hL]; linarith
    linarith
  exact Real.smoothTransition.zero_of_nonpos h3

theorem OMA.solution : type_of% @OMA.S_mo_132259.main := by
  intro f g u v hf hf0 hu hv hu0 hv0 hv' hu' hbdd
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ x, u x ≤ C := fun x => hC ⟨x, rfl⟩
  obtain ⟨K, hK0, hK⟩ := zt_energy
  set h : E2 → ℝ := fun x => (∑ i, Fv u v i x ^ 2) / v x ^ 2 with hh
  have hvne : ∀ x, v x ≠ 0 := fun x => (hv0 x).ne'
  have hFc : ∀ i, Continuous (Fv u v i) := fun i => (Fv_contDiff hu hv i).continuous
  have hhc : Continuous h := by
    simp only [hh]
    exact (continuous_finsetSum _ (fun i _ => (hFc i).pow 2)).div (hv.continuous.pow 2)
      (fun x => pow_ne_zero 2 (hvne x))
  have hhnn : ∀ x, 0 ≤ h x := fun x => by simp only [hh]; positivity
  have hzero : ∀ x, h x = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hpos : 0 < h p := lt_of_le_of_ne (hhnn p) (Ne.symm hp)
    set L0 : ℝ := max 1 (Real.log (1 + ‖p‖ ^ 2)) with hL0
    have hL0pos : 0 < L0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hz0 : zt L0 p = 1 := zt_eq_one hL0pos (le_max_right _ _)
    set G : E2 → ℝ := fun x => zt L0 x ^ 2 * h x with hG
    have hzc : ∀ L, Continuous (zt L) := fun L => (zt_contDiff L).continuous
    have hGc : Continuous G := ((hzc L0).pow 2).mul hhc
    have hGcs : HasCompactSupport G := by
      refine HasCompactSupport.intro (zt_cs hL0pos) (fun x hx => ?_)
      simp [hG, image_eq_zero_of_notMem_tsupport hx]
    have hGnn : ∀ x, 0 ≤ G x := fun x => mul_nonneg (sq_nonneg _) (hhnn x)
    have hI0 : 0 < ∫ x, G x :=
      hGc.integral_pos_of_hasCompactSupport_nonneg_nonzero hGcs hGnn (x := p)
        (by simp [hG, hz0, hpos.ne'])
    set I0 := ∫ x, G x with hI0def
    -- choose L large
    set L : ℝ := max L0 (4 * C ^ 2 * K / I0 + 1) with hLdef
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hLpos : 0 < L := by linarith
    have hLL0 : L0 ≤ L := le_max_left _ _
    have hLbig : 4 * C ^ 2 * K / I0 < L := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    -- upper bound
    have hup : ∫ x, zt L x ^ 2 * h x ≤ 4 * C ^ 2 * K / L := by
      have e := energy_ineq hu hv hu0 hv0 hf hv' hu' (zt_contDiff L) (zt_cs hLpos)
      have e2 : ∫ x, zt L x ^ 2 * h x = ∫ x, zt L x ^ 2 * (∑ i, Fv u v i x ^ 2) / v x ^ 2 := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hh]; ring
      rw [e2]
      refine le_trans e ?_
      have hT : ∀ i, Continuous (Dd (zt L) i) := fun i =>
        ((zt_contDiff L).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hTcs : ∀ i, HasCompactSupport (Dd (zt L) i) := fun i =>
        (zt_cs hLpos).fderiv_apply ℝ (ei i)
      have hTi : Integrable (fun x => ∑ i, Dd (zt L) i x ^ 2) := by
        have hc : HasCompactSupport (fun x => Dd (zt L) 0 x * Dd (zt L) 0 x
            + Dd (zt L) 1 x * Dd (zt L) 1 x) :=
          ((hTcs 0).mul_left (f := Dd (zt L) 0)).add ((hTcs 1).mul_left (f := Dd (zt L) 1))
        have hcont : Continuous (fun x => Dd (zt L) 0 x * Dd (zt L) 0 x
            + Dd (zt L) 1 x * Dd (zt L) 1 x) := ((hT 0).mul (hT 0)).add ((hT 1).mul (hT 1))
        simpa [Fin.sum_univ_two, pow_two] using hcont.integrable_of_hasCompactSupport hc
      have hTnn : ∀ x, 0 ≤ ∑ i, Dd (zt L) i x ^ 2 := fun x => by positivity
      have hC0 : 0 ≤ C := le_trans (hu0 (0 : E2)).le (hC' 0)
      have hstep : ∫ x, u x ^ 2 * ∑ i, Dd (zt L) i x ^ 2 ≤ ∫ x, C ^ 2 * ∑ i, Dd (zt L) i x ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (hTi.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        · have := hu0 x
          have := hTnn x
          positivity
        · have := hTnn x
          have h1 : u x ^ 2 ≤ C ^ 2 := by
            have := hu0 x; have := hC' x
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 (hTnn x)
      have hen := hK L hL1
      rw [integral_const_mul] at hstep
      have : C ^ 2 * ∫ x, ∑ i, Dd (zt L) i x ^ 2 ≤ C ^ 2 * (K / L) :=
        mul_le_mul_of_nonneg_left hen (sq_nonneg C)
      calc 4 * ∫ x, u x ^ 2 * ∑ i, Dd (zt L) i x ^ 2
          ≤ 4 * (C ^ 2 * (K / L)) := by linarith
        _ = 4 * C ^ 2 * K / L := by ring
    have hlow : I0 ≤ ∫ x, zt L x ^ 2 * h x := by
      have hint2 : Integrable (fun x => zt L x ^ 2 * h x) := by
        refine (((hzc L).pow 2).mul hhc).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro (zt_cs hLpos) (fun x hx => ?_)
        simp [image_eq_zero_of_notMem_tsupport hx]
      refine integral_mono (hGc.integrable_of_hasCompactSupport hGcs) hint2 (fun x => ?_)
      simp only [hG]
      have h1 := zt_mono hL0pos hLL0 x
      have h2 := zt_nonneg L0 x
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 2) (hhnn x)
    have hfin : 4 * C ^ 2 * K / L < I0 := by
      rw [div_lt_iff₀ hLpos]
      have := (div_lt_iff₀ hI0).mp hLbig
      linarith
    linarith
  have hF0 : ∀ i x, Fv u v i x = 0 := by
    intro i x
    have h1 := hzero x
    simp only [hh] at h1
    have h2 : ∑ i, Fv u v i x ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h1 with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.mp h) (hvne x)
    have h3 : Fv u v i x ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (Fv u v j x))).mp h2 i
        (Finset.mem_univ i)
      exact this
    exact pow_eq_zero_iff two_ne_zero |>.mp h3
  obtain ⟨x, hx⟩ := hf0
  have hD : ∀ i, fderiv ℝ (Fv u v i) x (ei i) = 0 := by
    intro i
    have : Fv u v i = fun _ => 0 := funext (hF0 i)
    rw [this]; simp
  have hdiv := Fv_div hu hv hv' hu' x
  simp only [hD, Finset.sum_const_zero] at hdiv
  have : f x * u x * v x = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hx h
    · exact (hu0 x).ne' h
  · exact (hv0 x).ne' h
