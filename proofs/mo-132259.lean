import OMAStatements.S_mo_132259

open OMA.S_mo_132259 MeasureTheory Laplacian Set Filter

abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable def ei (i : Fin 2) : E2 := EuclideanSpace.single i 1
noncomputable def Dd (φ : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ := fderiv ℝ φ x (ei i)
noncomputable def Fv (u v : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ := u x * Dd v i x - v x * Dd u i x
noncomputable def zt (L : ℝ) (x : E2) : ℝ := Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))

lemma zt_fderiv (L : ℝ) (x w : E2) :
    fderiv ℝ (zt L) x w = deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2)) *
      (-(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * inner ℝ x w)))) := by
  have h4 := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log (by positivity)).const_mul L⁻¹).const_sub 2
  have h5 := ((Real.smoothTransition.contDiff (n := 1)).contDiffAt.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x h4
  rw [show zt L = Real.smoothTransition ∘ fun x => 2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2) from rfl, h5.fderiv]
  simp [innerSL_apply_apply]

lemma zt_cd (L : ℝ) : ContDiff ℝ 1 (zt L) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun _ => by positivity)))

lemma st_deriv_zero_neg {a : ℝ} (h : a < 0) : deriv Real.smoothTransition a = 0 := by
  have : Real.smoothTransition =ᶠ[nhds a] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono (Iio_mem_nhds h) fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le
  simp [this.deriv_eq]

lemma log_gt_2L {L : ℝ} (hL : 0 < L) {x : E2} (hx : Real.exp L < ‖x‖) :
    2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2) < 0 := by
  have h1 : Real.exp (2 * L) < 1 + ‖x‖ ^ 2 := by
    rw [show Real.exp (2 * L) = Real.exp L ^ 2 by rw [← Real.exp_nat_mul]; norm_num [two_mul]]
    nlinarith [Real.exp_pos L]
  have h2 : 2 * L < Real.log (1 + ‖x‖ ^ 2) := (Real.lt_log_iff_exp_lt (by positivity)).mpr h1
  have : 2 < L⁻¹ * Real.log (1 + ‖x‖ ^ 2) := by rw [← div_eq_inv_mul, lt_div_iff₀ hL]; linarith
  linarith

lemma zt_cs {L : ℝ} (hL : 0 < L) : HasCompactSupport (zt L) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) (Real.exp L)) fun _ hx =>
    Real.smoothTransition.zero_of_nonpos (log_gt_2L hL (by simpa using hx)).le

lemma zt_energy : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    ∫ x : E2, ∑ i, (Dd (zt L) i x) ^ 2 ≤ K / L := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  set M := max M0 0
  have hMb : ∀ t, |deriv Real.smoothTransition t| ≤ M := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (by simpa [Real.norm_eq_abs] using hM0 t ht : |deriv Real.smoothTransition t| ≤ M0).trans (le_max_left _ _)
    · rcases not_and_or.mp ht with h | h
      · simp [st_deriv_zero_neg (by simpa using h), M]
      · have : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) :=
          Filter.Eventually.mono (Ioi_mem_nhds (by simpa using h)) fun _ hy => Real.smoothTransition.one_of_one_le hy.le
        simp [this.deriv_eq, M]
  refine ⟨12 * volume.real (Metric.ball (0 : E2) 1) * M ^ 2, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  set c : ℝ := 4 * M ^ 2 * L⁻¹ ^ 2
  have hc0 : 0 ≤ c := by positivity
  set h : ℝ → ℝ := (Iic (Real.exp L)).indicator (fun r : ℝ => c / (1 + r ^ 2))
  have hH : ∀ x : E2, h ‖x‖ = (Metric.closedBall (0 : E2) (Real.exp L)).indicator (fun x : E2 => c / (1 + ‖x‖ ^ 2)) x := fun x => by
    by_cases hx : ‖x‖ ≤ Real.exp L <;> simp [h, Set.indicator, hx]
  have hint : Integrable (fun x : E2 => h ‖x‖) volume := by
    simp_rw [hH]; rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (by fun_prop (disch := intro x; positivity) : Continuous fun x : E2 => c / (1 + ‖x‖ ^ 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hle : ∀ x : E2, ∑ i, (Dd (zt L) i x) ^ 2 ≤ h ‖x‖ := fun x => by
    by_cases hx : ‖x‖ ≤ Real.exp L
    · simp only [h, Set.indicator, mem_Iic, hx, if_true]
      have hr : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      set d := deriv Real.smoothTransition (2 - L⁻¹ * Real.log (1 + ‖x‖ ^ 2))
      have hd : d ^ 2 ≤ M ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) (hMb _) 2
      simp only [Dd, Fin.sum_univ_two, zt_fderiv, ei, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      rw [show (d * -(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * x 0)))) ^ 2 + (d * -(L⁻¹ * ((1 + ‖x‖ ^ 2)⁻¹ * (2 * x 1)))) ^ 2
          = 4 * d ^ 2 * L⁻¹ ^ 2 * (((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) by rw [hr]; ring]
      have h2 : ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2)⁻¹ := by
        have hq : 0 < 1 + ‖x‖ ^ 2 := by positivity
        calc _ ≤ ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) := by gcongr; linarith
          _ = _ := by field_simp
      rw [div_eq_mul_inv]
      calc _ ≤ 4 * M ^ 2 * L⁻¹ ^ 2 * (((1 + ‖x‖ ^ 2)⁻¹) ^ 2 * ‖x‖ ^ 2) := by gcongr
        _ ≤ c * (1 + ‖x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
    · simp only [h, Set.indicator, mem_Iic, hx, if_false, Dd, zt_fderiv, st_deriv_zero_neg (log_gt_2L hL0 (not_le.mp hx)),
        zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, le_refl]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E2 - 1) • h y ≤ c * (3 * L) / 2 := by
    have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
    have e1 : ∀ y : ℝ, y ^ (Module.finrank ℝ E2 - 1) • h y = (Iic (Real.exp L)).indicator (fun y : ℝ => y * (c / (1 + y ^ 2))) y := fun y => by
      rw [hfin]; by_cases hy : y ∈ Iic (Real.exp L) <;> simp [h, Set.indicator, hy]
    simp_rw [e1]; rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le (Real.exp_pos L).le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => c / 2 * Real.log (1 + y ^ 2))
      (fun y _ => (((((hasDerivAt_pow 2 y).const_add 1).log (by positivity)).const_mul (c / 2)).congr_deriv (by
        have : 1 + y ^ 2 ≠ 0 := by positivity
        norm_num; field_simp)))
      (by apply Continuous.intervalIntegrable; fun_prop (disch := intro x; positivity))]
    have h3 : Real.log (1 + Real.exp L ^ 2) ≤ 3 * L := by
      rw [Real.log_le_iff_le_exp (by positivity), show Real.exp (3 * L) = Real.exp L ^ 2 * Real.exp L by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num; ring_nf]
      nlinarith [Real.add_one_le_exp L, sq_nonneg (Real.exp L)]
    simp only [zero_pow two_ne_zero, add_zero, Real.log_one, mul_zero, sub_zero]
    calc c / 2 * Real.log (1 + Real.exp L ^ 2) ≤ c / 2 * (3 * L) := by gcongr
      _ = c * (3 * L) / 2 := by ring
  calc ∫ x : E2, ∑ i, (Dd (zt L) i x) ^ 2 ≤ ∫ x : E2, h ‖x‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hint (Eventually.of_forall hle)
    _ = (Module.finrank ℝ E2 : ℝ) * (volume.real (Metric.ball (0 : E2) 1) * ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E2 - 1) • h y) := by
        rw [integral_fun_norm_addHaar volume h]; simp
    _ ≤ 2 * (volume.real (Metric.ball (0 : E2) 1) * (c * (3 * L) / 2)) := by
        rw [show (Module.finrank ℝ E2 : ℝ) = 2 by simp [E2]]; have : 0 ≤ volume.real (Metric.ball (0 : E2) 1) := measureReal_nonneg; gcongr
    _ = 12 * volume.real (Metric.ball (0 : E2) 1) * M ^ 2 / L := by dsimp [c]; field_simp; ring

lemma Dd_cd {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (i : Fin 2) : ContDiff ℝ 1 (Dd φ i) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma Fv_cd {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : Fin 2) : ContDiff ℝ 1 (Fv u v i) :=
  ((hu.of_le (by norm_num)).mul (Dd_cd hv i)).sub ((hv.of_le (by norm_num)).mul (Dd_cd hu i))

lemma Fv_div {u v f g : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hv' : ∀ x, Δ v x = g x * v x) (hu' : ∀ x, Δ u x = (f x + g x) * u x) (x : E2) :
    ∑ i, fderiv ℝ (Fv u v i) x (ei i) = -(f x * u x * v x) := by
  have lap_eq : ∀ {φ : E2 → ℝ}, ContDiff ℝ 2 φ → Δ φ x = ∑ i, Dd (Dd φ i) i x := fun {φ} hφ => by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : Differentiable ℝ (fderiv ℝ φ) := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have hfl : fderiv ℝ (Dd φ i) x = (fderiv ℝ (fderiv ℝ φ) x).flip (ei i) := by
      unfold Dd; rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]; simp
    rw [iteratedFDeriv_two_apply]; simp [Dd, hfl, ei]
  have hderiv : ∀ i, fderiv ℝ (Fv u v i) x (ei i) = u x * Dd (Dd v i) i x - v x * Dd (Dd u i) i x := fun i => by
    have h5 := (((hu.differentiable (by norm_num)) x).hasFDerivAt.mul
      (((Dd_cd hv i).differentiable one_ne_zero) x).hasFDerivAt).sub
      (((hv.differentiable (by norm_num)) x).hasFDerivAt.mul
        (((Dd_cd hu i).differentiable one_ne_zero) x).hasFDerivAt)
    change fderiv ℝ (u * Dd v i - v * Dd u i) x (ei i) = _
    rw [h5.fderiv]; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; dsimp [Dd]; ring
  simp only [hderiv, Finset.sum_sub_distrib, ← Finset.mul_sum, ← lap_eq hu, ← lap_eq hv, hv', hu']; ring

lemma energy_ineq {u v f g ζ : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu0 : ∀ x, 0 < u x) (hv0 : ∀ x, 0 < v x) (hf : ∀ x, 0 ≤ f x)
    (hv' : ∀ x, Δ v x = g x * v x) (hu' : ∀ x, Δ u x = (f x + g x) * u x)
    (hζ : ContDiff ℝ 1 ζ) (hcs : HasCompactSupport ζ) :
    ∫ x, ζ x ^ 2 * (∑ i, Fv u v i x ^ 2) / v x ^ 2 ≤ 4 * ∫ x, u x ^ 2 * ∑ i, Dd ζ i x ^ 2 := by
  set ψ : E2 → ℝ := fun x => ζ x ^ 2 * u x * (v x)⁻¹
  have hvne : ∀ x, v x ≠ 0 := fun x => (hv0 x).ne'
  have hψ : ContDiff ℝ 1 ψ := ((hζ.pow 2).mul (hu.of_le (by norm_num))).mul ((hv.of_le (by norm_num)).inv hvne)
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro hcs fun _ hx => by simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  have hDψc (i : Fin 2) : Continuous (Dd ψ i) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFi (i : Fin 2) : ContDiff ℝ 1 (Fv u v i) := Fv_cd hu hv i
  have int1 (i : Fin 2) : Integrable (fun x => Dd ψ i x * Fv u v i x) :=
    ((hDψc i).mul (hFi i).continuous).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ (ei i)).mul_right
  have int2 (i : Fin 2) : Integrable (fun x => ψ x * fderiv ℝ (Fv u v i) x (ei i)) :=
    (hψ.continuous.mul (((hFi i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport hψc.mul_right
  have IBP (i : Fin 2) : ∫ x, ψ x * fderiv ℝ (Fv u v i) x (ei i) = -∫ x, Dd ψ i x * Fv u v i x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int1 i) (int2 i)
      ((hψ.continuous.mul (hFi i).continuous).integrable_of_hasCompactSupport hψc.mul_right)
      (fun x _ => (hψ.differentiable one_ne_zero) x) (fun x _ => ((hFi i).differentiable one_ne_zero) x)
  have hsum : (∫ x, ψ x * fderiv ℝ (Fv u v 0) x (ei 0)) + (∫ x, ψ x * fderiv ℝ (Fv u v 1) x (ei 1))
      = ∫ x, ψ x * -(f x * u x * v x) := by
    rw [← integral_add (int2 0) (int2 1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := Fv_div hu hv hv' hu' x; simp only [Fin.sum_univ_two] at this; simp only [← mul_add, this]
  have hnp : ∫ x, ψ x * -(f x * u x * v x) ≤ 0 := integral_nonpos fun x => by
    show ψ x * -(f x * u x * v x) ≤ 0
    have : 0 ≤ ψ x := by have := hu0 x; have := hv0 x; dsimp [ψ]; positivity
    have : 0 ≤ f x * u x * v x := by have := hf x; have := hu0 x; have := hv0 x; positivity
    nlinarith
  have h0 : 0 ≤ ∫ x, (Dd ψ 0 x * Fv u v 0 x + Dd ψ 1 x * Fv u v 1 x) := by
    rw [integral_add (int1 0) (int1 1)]; linarith [IBP 0, IBP 1]
  set A : E2 → ℝ := fun x => ζ x ^ 2 * (Fv u v 0 x ^ 2 + Fv u v 1 x ^ 2) / v x ^ 2
  set B : E2 → ℝ := fun x => u x ^ 2 * (Dd ζ 0 x ^ 2 + Dd ζ 1 x ^ 2)
  have hAi : Integrable A :=
    ((((hζ.continuous.pow 2).mul (((hFi 0).continuous.pow 2).add ((hFi 1).continuous.pow 2))).div
      (hv.continuous.pow 2) fun x => pow_ne_zero 2 (hvne x))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcs fun _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hBi : Integrable B := by
    have hBc : Continuous B := (hu.continuous.pow 2).mul
      ((((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).add
        (((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2))
    have hBcs : HasCompactSupport B := by
      have h2 := HasCompactSupport.mul_left (f := fun x => u x ^ 2)
        ((((hcs.fderiv_apply ℝ (ei 0)).mul_left (f := Dd ζ 0)).add ((hcs.fderiv_apply ℝ (ei 1)).mul_left (f := Dd ζ 1))))
      exact HasCompactSupport.intro h2 fun x hx => by
        have hx' := image_eq_zero_of_notMem_tsupport hx; simp only [Pi.mul_apply, Pi.add_apply] at hx'
        dsimp [B, Dd] at hx' ⊢; linear_combination hx'
    exact hBc.integrable_of_hasCompactSupport hBcs
  have hpw : ∀ i x, Dd ψ i x * Fv u v i x ≤ -(1 / 2) * (ζ x ^ 2 * Fv u v i x ^ 2 / v x ^ 2) + 2 * (u x ^ 2 * Dd ζ i x ^ 2) := fun i x => by
    have h5 : HasFDerivAt (fun x => ζ x ^ 2 * u x * (v x)⁻¹) _ x :=
      (((((hζ.differentiable one_ne_zero) x).hasFDerivAt.pow 2).mul
      ((hu.differentiable (by norm_num)) x).hasFDerivAt).mul
      ((hasDerivAt_inv (hvne x)).comp_hasFDerivAt x ((hv.differentiable (by norm_num)) x).hasFDerivAt))
    have hdψ : Dd ψ i x = 2 * ζ x * Dd ζ i x * u x * (v x)⁻¹ + ζ x ^ 2 * Dd u i x * (v x)⁻¹
        - ζ x ^ 2 * u x * (v x ^ 2)⁻¹ * Dd v i x := by
      unfold Dd; rw [show ψ = fun x => ζ x ^ 2 * u x * (v x)⁻¹ from rfl, h5.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; simp; ring
    have hvx := hvne x
    rw [hdψ, show (2 * ζ x * Dd ζ i x * u x * (v x)⁻¹ + ζ x ^ 2 * Dd u i x * (v x)⁻¹
        - ζ x ^ 2 * u x * (v x ^ 2)⁻¹ * Dd v i x) * Fv u v i x
        = 2 * (ζ x * Fv u v i x / v x) * (u x * Dd ζ i x) - (ζ x * Fv u v i x / v x) ^ 2 by unfold Fv; field_simp; ring,
      show ζ x ^ 2 * Fv u v i x ^ 2 / v x ^ 2 = (ζ x * Fv u v i x / v x) ^ 2 by field_simp]
    nlinarith [sq_nonneg (ζ x * Fv u v i x / v x - 2 * (u x * Dd ζ i x))]
  have hle : ∫ x, (Dd ψ 0 x * Fv u v 0 x + Dd ψ 1 x * Fv u v 1 x) ≤ ∫ x, (-(1 / 2) * A x + 2 * B x) :=
    integral_mono ((int1 0).add (int1 1)) ((hAi.const_mul _).add (hBi.const_mul _)) fun x => by
      dsimp [A, B]; rw [show ζ x ^ 2 * (Fv u v 0 x ^ 2 + Fv u v 1 x ^ 2) / v x ^ 2 =
        ζ x ^ 2 * Fv u v 0 x ^ 2 / v x ^ 2 + ζ x ^ 2 * Fv u v 1 x ^ 2 / v x ^ 2 by ring]
      linarith [hpw 0 x, hpw 1 x]
  rw [integral_add (hAi.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul] at hle
  simp only [Fin.sum_univ_two]; change ∫ x, A x ≤ 4 * ∫ x, B x; linarith

theorem OMA.solution : type_of% @OMA.S_mo_132259.main := by
  intro f g u v hf hf0 hu hv hu0 hv0 hv' hu' ⟨C, hC⟩
  have hC' (x : E2) : u x ≤ C := hC ⟨x, rfl⟩
  obtain ⟨K, hK0, hK⟩ := zt_energy
  set h : E2 → ℝ := fun x => (∑ i, Fv u v i x ^ 2) / v x ^ 2
  have hvne (x : E2) : v x ≠ 0 := (hv0 x).ne'
  have hhc : Continuous h := (continuous_finsetSum _ fun i _ => (Fv_cd hu hv i).continuous.pow 2).div
    (hv.continuous.pow 2) fun x => pow_ne_zero 2 (hvne x)
  have hhnn (x : E2) : 0 ≤ h x := by dsimp [h]; positivity
  have hzero : ∀ x, h x = 0 := by
    by_contra hcon; push Not at hcon; obtain ⟨p, hp⟩ := hcon
    have hpos : 0 < h p := lt_of_le_of_ne (hhnn p) (Ne.symm hp)
    set L0 : ℝ := max 1 (Real.log (1 + ‖p‖ ^ 2))
    have hL0p : 0 < L0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hz0 : zt L0 p = 1 := Real.smoothTransition.one_of_one_le (by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (Real.log (1 + ‖p‖ ^ 2))) (inv_nonneg.mpr hL0p.le)
      rw [inv_mul_cancel₀ hL0p.ne'] at this; linarith)
    set G : E2 → ℝ := fun x => zt L0 x ^ 2 * h x
    have hGc : Continuous G := ((zt_cd L0).continuous.pow 2).mul hhc
    have hGcs : HasCompactSupport G := HasCompactSupport.intro (zt_cs hL0p) fun _ hx => by simp [G, image_eq_zero_of_notMem_tsupport hx]
    have hI0 : 0 < ∫ x, G x := hGc.integral_pos_of_hasCompactSupport_nonneg_nonzero hGcs
      (fun x => mul_nonneg (sq_nonneg _) (hhnn x)) (x := p) (by simp [G, hz0, hpos.ne'])
    set I0 := ∫ x, G x
    set L : ℝ := max L0 (4 * C ^ 2 * K / I0 + 1)
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hLp : 0 < L := by linarith
    have hup : ∫ x, zt L x ^ 2 * h x ≤ 4 * C ^ 2 * K / L := by
      have e2 : ∫ x, zt L x ^ 2 * h x = ∫ x, zt L x ^ 2 * (∑ i, Fv u v i x ^ 2) / v x ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ => by dsimp [h]; ring)
      rw [e2]
      refine (energy_ineq hu hv hu0 hv0 hf hv' hu' (zt_cd L) (zt_cs hLp)).trans ?_
      have hT (i : Fin 2) : Continuous (Dd (zt L) i) := ((zt_cd L).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hTcs (i : Fin 2) : HasCompactSupport (Dd (zt L) i) := (zt_cs hLp).fderiv_apply ℝ (ei i)
      have hTi : Integrable (fun x => ∑ i, Dd (zt L) i x ^ 2) := by
        have hc : HasCompactSupport (fun x => Dd (zt L) 0 x * Dd (zt L) 0 x + Dd (zt L) 1 x * Dd (zt L) 1 x) :=
          ((hTcs 0).mul_left (f := Dd (zt L) 0)).add ((hTcs 1).mul_left (f := Dd (zt L) 1))
        have hcont : Continuous (fun x => Dd (zt L) 0 x * Dd (zt L) 0 x + Dd (zt L) 1 x * Dd (zt L) 1 x) :=
          ((hT 0).mul (hT 0)).add ((hT 1).mul (hT 1))
        simpa [Fin.sum_univ_two, pow_two] using hcont.integrable_of_hasCompactSupport hc
      have hstep : ∫ x, u x ^ 2 * ∑ i, Dd (zt L) i x ^ 2 ≤ C ^ 2 * ∫ x, ∑ i, Dd (zt L) i x ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by have := hu0 x; positivity)
          (hTi.const_mul _) (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right
            (by have := hu0 x; have := hC' x; nlinarith) (by positivity))
      calc 4 * ∫ x, u x ^ 2 * ∑ i, Dd (zt L) i x ^ 2 ≤ 4 * (C ^ 2 * (K / L)) := by
            linarith [mul_le_mul_of_nonneg_left (hK L hL1) (sq_nonneg C)]
        _ = 4 * C ^ 2 * K / L := by ring
    have hlow : I0 ≤ ∫ x, zt L x ^ 2 * h x := by
      refine integral_mono (hGc.integrable_of_hasCompactSupport hGcs)
        ((((zt_cd L).continuous.pow 2).mul hhc).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (zt_cs hLp) fun _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])) fun x => ?_
      have h1 : zt L0 x ≤ zt L x := Real.smoothTransition.monotone (by
        have := inv_anti₀ hL0p (le_max_left L0 (4 * C ^ 2 * K / I0 + 1))
        have := Real.log_nonneg (by nlinarith [sq_nonneg ‖x‖] : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2)
        nlinarith)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.smoothTransition.nonneg _) h1 2) (hhnn x)
    have hfin : 4 * C ^ 2 * K / L < I0 := by
      rw [div_lt_iff₀ hLp]
      have := (div_lt_iff₀ hI0).mp (lt_of_lt_of_le (by linarith) (le_max_right L0 (4 * C ^ 2 * K / I0 + 1)))
      linarith
    linarith
  have hF0 (i : Fin 2) (x : E2) : Fv u v i x = 0 := by
    have h2 : ∑ j, Fv u v j x ^ 2 = 0 := (div_eq_zero_iff.mp (hzero x)).resolve_right (pow_ne_zero 2 (hvne x))
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (Fv u v j x)).mp h2 i (Finset.mem_univ i))
  obtain ⟨x, hx⟩ := hf0
  have hdiv := Fv_div hu hv hv' hu' x
  have hD (i : Fin 2) : fderiv ℝ (Fv u v i) x (ei i) = 0 := by rw [show Fv u v i = fun _ => 0 from funext (hF0 i)]; simp
  simp only [hD, Finset.sum_const_zero] at hdiv
  have : f x * u x * v x = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hx h
    · exact (hu0 x).ne' h
  · exact (hv0 x).ne' h
