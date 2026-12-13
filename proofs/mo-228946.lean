import OMAStatements.S_mo_228946

open MeasureTheory Filter OMA.S_mo_228946
open scoped ENNReal InnerProductSpace LineDeriv Topology

noncomputable section

private theorem inner_test (f : SquareIntegrable) (g : Test) :
    ⟪g.toLp 2 volume, f⟫_ℝ = ∫ x, g x * f x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  change inner ℝ ((g.toLp 2 volume) x) (f x) = _
  rw [hx]
  simp [mul_comm]

private def graphOf (g : Test) : Graph :=
  WithLp.toLp 2 fun
    | none => g.toLp 2 volume
    | some i => (∂_{axis i} g).toLp 2 volume

private def sobolevOf (g : Test) : HOne := by
  refine ⟨graphOf g, ?_⟩
  simp only [sobolev, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i φ
  change ⟪(∂_{axis i} φ).toLp 2 volume, g.toLp 2 volume⟫_ℝ +
    ⟪φ.toLp 2 volume, (∂_{axis i} g).toLp 2 volume⟫_ℝ = 0
  rw [inner_test, inner_test]
  have h₁ : (∫ x, ∂_{axis i} φ x * (g.toLp 2 volume) x) =
      ∫ x, g x * ∂_{axis i} φ x := by
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume] with x hx
    rw [hx, mul_comm]
  have h₂ : (∫ x, φ x * ((∂_{axis i} g).toLp 2 volume) x) =
      ∫ x, ∂_{axis i} g x * φ x := by
    apply integral_congr_ae
    filter_upwards [(∂_{axis i} g).coeFn_toLp 2 volume] with x hx
    rw [hx, mul_comm]
  rw [h₁, h₂, SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left g φ (axis i), neg_add_cancel]

private theorem value_test (g : Test) :
    value (sobolevOf g) =ᵐ[(volume : Measure Space)] g :=
  g.coeFn_toLp 2 volume

private theorem norm_sobolevOf_sq (g : Test) :
    ‖sobolevOf g‖ ^ 2 = ‖g.toLp 2 volume‖ ^ 2 +
      ∑ i : Fin 3, ‖(∂_{axis i} g).toLp 2 volume‖ ^ 2 := by
  change ‖graphOf g‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

private def stretch (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    (LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i) : ℝ ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv

private theorem stretch_apply (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : Space) (i : Fin 3) : stretch d hd x i = d i * x i := rfl

private theorem stretch_axis (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (i : Fin 3) :
    stretch d hd (axis i) = d i • axis i := by
  ext j
  rw [stretch_apply]
  by_cases h : j = i
  · subst j
    simp [axis]
  · simp [axis, Pi.single_eq_of_ne h]

private def scaled (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (g : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (stretch d hd) g

private theorem scaled_deriv (d : Fin 3 → ℝ) (hd : ∀ i, d i ≠ 0) (g : Test) (i : Fin 3) :
    ∂_{axis i} (scaled d hd g) = d i • scaled d hd (∂_{axis i} g) := by
  unfold scaled
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, stretch_axis,
    LineDeriv.lineDerivOp_left_smul, map_smul]

private theorem map_stretch (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) :
    Measure.map (stretch d (fun i => (hd i).ne')) volume =
      ENNReal.ofReal ((∏ i, d i)⁻¹) • (volume : Measure Space) := by
  have hp : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have hm : Matrix.det (Matrix.diagonal d) ≠ 0 := by
    simpa only [Matrix.det_diagonal] using hp.ne'
  have hfun : (stretch d (fun i => (hd i).ne') : Space → Space) =
      Matrix.toLin' (Matrix.diagonal d) := by
    funext x i
    simp [stretch_apply, Matrix.diagonal_toLin']
  rw [hfun, Real.map_matrix_volume_pi_eq_smul_volume_pi hm,
    Matrix.det_diagonal, abs_of_pos (inv_pos.mpr hp)]

private theorem scaled_norm (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) (g : Test)
    (p : ℝ≥0∞) (_hp : p ≠ 0) (hpt : p ≠ ⊤) :
    ‖(scaled d (fun i => (hd i).ne') g).toLp p volume‖ =
      ((∏ i, d i)⁻¹) ^ p.toReal⁻¹ * ‖g.toLp p volume‖ := by
  let C := stretch d (fun i => (hd i).ne')
  have hC : AEMeasurable C (volume : Measure Space) := C.continuous.measurable.aemeasurable
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  change (eLpNorm (g ∘ C) p volume).toReal = _
  rw [← eLpNorm_map_measure g.continuous.aestronglyMeasurable hC,
    map_stretch d hd, eLpNorm_smul_measure_of_ne_top hpt, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (hd i).le))]
  simp

private theorem value_mem (p : ℝ≥0∞) (g : Test) :
    MemLp (value (sobolevOf g)) p volume :=
  (g.memLp p volume).ae_eq (value_test g).symm

private theorem lpNorm_test (p : ℝ≥0∞) (g : Test) :
    OMA.S_mo_228946.lpNorm p (sobolevOf g) = ‖g.toLp p volume‖ := by
  rw [OMA.S_mo_228946.lpNorm, SchwartzMap.norm_toLp, eLpNorm_congr_ae (value_test g)]

private theorem integrable_bound (g : Test) (f : HOne)
    (hf : MemLp (value f) 1 volume) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖∫ x, g x * value f x‖ ≤ C * OMA.S_mo_228946.lpNorm 1 f := by
  have hi : Integrable (value f) volume := memLp_one_iff_integrable.mp hf
  have h₁ : (∫ x, ‖value f x‖) = OMA.S_mo_228946.lpNorm 1 f := by
    rw [OMA.S_mo_228946.lpNorm, eLpNorm_one_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  rw [← h₁, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.norm.const_mul C) <|
    ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

set_option maxHeartbeats 900000 in
private theorem inner_bound (g : Test) (f : HOne) (hf : MemLp (value f) 1 volume)
    (C : ℝ) (hg : ∀ x, ‖g x‖ ≤ C)
    (hgg : ∀ (i : Fin 3) x, ‖∂_{axis i} (∂_{axis i} g) x‖ ≤ C) :
    ‖⟪sobolevOf g, f⟫_ℝ‖ ≤ (4 * C) * OMA.S_mo_228946.lpNorm 1 f := by
  change ‖⟪graphOf g, f.val⟫_ℝ‖ ≤ _
  rw [PiLp.inner_apply, Fintype.sum_option]
  change ‖⟪g.toLp 2 volume, f.val none⟫_ℝ +
    ∑ i : Fin 3, ⟪(∂_{axis i} g).toLp 2 volume, f.val (some i)⟫_ℝ‖ ≤ _
  have hweak (i : Fin 3) :
      ⟪(∂_{axis i} (∂_{axis i} g)).toLp 2 volume, f.val none⟫_ℝ +
        ⟪(∂_{axis i} g).toLp 2 volume, f.val (some i)⟫_ℝ = 0 := by
    have h := f.property
    simp only [sobolev, Submodule.mem_iInf, LinearMap.mem_ker] at h
    exact h i (∂_{axis i} g)
  have hs (i : Fin 3) :
      ‖⟪(∂_{axis i} g).toLp 2 volume, f.val (some i)⟫_ℝ‖ ≤
        C * OMA.S_mo_228946.lpNorm 1 f := by
    rw [eq_neg_of_add_eq_zero_right (hweak i), norm_neg, inner_test]
    exact integrable_bound _ f hf C (hgg i)
  calc
    _ ≤ ‖⟪g.toLp 2 volume, f.val none⟫_ℝ‖ +
        ∑ i : Fin 3, ‖⟪(∂_{axis i} g).toLp 2 volume, f.val (some i)⟫_ℝ‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ C * OMA.S_mo_228946.lpNorm 1 f + ∑ _i : Fin 3, C * OMA.S_mo_228946.lpNorm 1 f := by
      rw [inner_test]
      exact add_le_add (integrable_bound g f hf C hg) (Finset.sum_le_sum fun i _ => hs i)
    _ = _ := by simp; ring

private def bump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

private def base : Test := bump.hasCompactSupport.toSchwartzMap bump.contDiff

private theorem base_deriv_ne : ∂_{axis 0} base ≠ 0 := by
  intro hz
  let h : ℝ → ℝ := fun t => base (t • axis 0)
  have hd (t : ℝ) : HasDerivAt h 0 t := by
    have H := (base.hasFDerivAt (t • axis 0)).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (axis 0))
    have Hzero : fderiv ℝ base (t • axis 0) (axis 0) = 0 := by
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, zero_apply] using
        congrArg (fun u : Test => u (t • axis 0)) hz
    simpa only [h, Function.comp_def, id_eq, one_smul, Hzero] using H
  have hf : h = fun _ => 1 := by
    refine eq_of_fderiv_eq (fun t => (hd t).differentiableAt) (differentiable_const 1)
      (fun t => by rw [(hd t).hasFDerivAt.fderiv, show (fun _ : ℝ => (1 : ℝ)) = Function.const ℝ 1 from rfl, fderiv_const]; simp) 0 ?_
    simpa [h, base] using bump.one_of_mem_closedBall (x := (0 : Space)) (by simp [bump])
  have hzero : h 3 = 0 := by
    change bump (3 • axis 0) = 0
    apply bump.zero_of_le_dist
    have hn : ‖axis (0 : Fin 3)‖ = 1 := by simp [axis, Pi.norm_single]
    simpa [bump, dist_zero_right, norm_smul, hn] using (by norm_num : (2 : ℝ) ≤ 3)
  have hthree := congrFun hf 3
  linarith

private theorem base_deriv_pos :
    0 < ‖(∂_{axis 0} base).toLp 2 volume‖ := by
  apply norm_pos_iff.mpr
  intro h
  apply base_deriv_ne
  apply SchwartzMap.injective_toLp 2 (volume : Measure Space)
  change (SchwartzMap.toLpCLM ℝ ℝ 2 volume) _ = (SchwartzMap.toLpCLM ℝ ℝ 2 volume) 0
  rwa [map_zero]

/-- The inverse determinant is (K a)² and the first partial derivative gains a. -/
private def coeff (K a : ℝ) : Fin 3 → ℝ :=
  ![a, (a * (K * a)^2)⁻¹, 1]

private theorem coeff_pos {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (i : Fin 3) :
    0 < coeff K a i := by
  fin_cases i <;> simp [coeff] <;> positivity

private theorem coeff_prod {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    (∏ i, coeff K a i)⁻¹ = (K * a)^2 := by
  rw [Fin.prod_univ_three]
  simp [coeff]
  field_simp

private def profile (K a : ℝ) (hK : 0 < K) (ha : 0 < a) : Test :=
  scaled (coeff K a) (fun i => (coeff_pos hK ha i).ne') base

private def D : ℝ := ‖(∂_{axis 0} base).toLp 2 volume‖

private theorem Dpos : 0 < D := base_deriv_pos

private theorem profile_sobolev_lower {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    K * a^2 * D ≤ ‖sobolevOf (profile K a hK ha)‖ := by
  have h := PiLp.norm_apply_le (graphOf (profile K a hK ha)) (some 0)
  change ‖(∂_{axis (0 : Fin 3)} (profile K a hK ha)).toLp 2 volume‖ ≤ _ at h
  unfold profile at h
  rw [scaled_deriv] at h
  change ‖SchwartzMap.toLpCLM ℝ ℝ 2 volume
    (coeff K a 0 • scaled (coeff K a) _ (∂_{axis 0} base))‖ ≤ _ at h
  rw [map_smul, norm_smul] at h
  change ‖coeff K a 0‖ * ‖(scaled (coeff K a) _ (∂_{axis 0} base)).toLp 2 volume‖ ≤ _ at h
  rw [scaled_norm _ (coeff_pos hK ha) _ _ (by norm_num) (by simp), coeff_prod hK ha] at h
  have hpow : ((K * a)^2) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = K * a := by
    rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [hpow] at h
  simp only [coeff, Matrix.cons_val_zero, Real.norm_of_nonneg ha.le] at h
  change _ ≤ ‖sobolevOf (profile K a hK ha)‖ at h
  convert h using 1 <;> unfold D <;> ring

private def C : ℝ := 1 + SchwartzMap.seminorm ℝ 0 0 base +
  ∑ i : Fin 3, SchwartzMap.seminorm ℝ 0 0 (∂_{axis i} (∂_{axis i} base))

private theorem Cpos : 0 < C := by
  unfold C
  positivity

private theorem profile_kernel_bound {K a : ℝ} (hK : 0 < K) (ha : 1 ≤ a)
    (hKa : 1 ≤ K * a) :
    (∀ x, ‖profile K a hK (zero_lt_one.trans_le ha) x‖ ≤ a^2 * C) ∧
    (∀ (i : Fin 3) x, ‖∂_{axis i} (∂_{axis i}
      (profile K a hK (zero_lt_one.trans_le ha))) x‖ ≤ a^2 * C) := by
  have ha' := zero_lt_one.trans_le ha
  have hCbase : SchwartzMap.seminorm ℝ 0 0 base ≤ C := by
    unfold C
    have : 0 ≤ ∑ i : Fin 3, SchwartzMap.seminorm ℝ 0 0
      (∂_{axis i} (∂_{axis i} base)) := by positivity
    linarith
  have hCas (i : Fin 3) :
      SchwartzMap.seminorm ℝ 0 0 (∂_{axis i} (∂_{axis i} base)) ≤ C := by
    unfold C
    have hs := Finset.single_le_sum
      (f := fun j : Fin 3 => SchwartzMap.seminorm ℝ 0 0 (∂_{axis j} (∂_{axis j} base)))
      (fun j _ => apply_nonneg _ _) (Finset.mem_univ i)
    have hb := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) base
    linarith
  have hdle (i : Fin 3) : coeff K a i ≤ a := by
    fin_cases i
    · simp [coeff]
    · have hpos : 0 < a * (K * a)^2 := by positivity
      have hge : 1 ≤ a * (K * a)^2 := by
        calc
          1 = 1 * 1^2 := by norm_num
          _ ≤ a * (K * a)^2 := by gcongr
      exact (by simpa [coeff] using ((inv_le_one₀ hpos).2 hge).trans ha)
    · simpa [coeff] using ha
  refine ⟨fun x => ?_, fun i x => ?_⟩
  · change ‖base (stretch _ _ x)‖ ≤ _
    exact (base.norm_le_seminorm ℝ _).trans <| hCbase.trans <| by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by nlinarith) Cpos.le
  · unfold profile
    rw [scaled_deriv, LineDeriv.lineDerivOp_smul, scaled_deriv]
    change ‖coeff K a i * (coeff K a i *
      (∂_{axis i} (∂_{axis i} base)) (stretch _ _ x))‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (coeff_pos hK ha' i).le, ← mul_assoc]
    have hb := ((∂_{axis i} (∂_{axis i} base)).norm_le_seminorm ℝ (stretch (coeff K a) (fun j => (coeff_pos hK ha' j).ne') x)).trans (hCas i)
    rw [← sq]
    gcongr <;> first | exact (coeff_pos hK ha' i).le | exact hdle i

private theorem profile_lp {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    OMA.S_mo_228946.lpNorm (ENNReal.ofReal p) (sobolevOf (profile K a hK ha)) =
      (K * a) ^ (2 / p) * ‖base.toLp (ENNReal.ofReal p) volume‖ := by
  rw [lpNorm_test]
  unfold profile
  rw [scaled_norm _ (coeff_pos hK ha) _ _ (by simpa using hp) (by simp), coeff_prod hK ha,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_natCast_mul (by positivity)]
  norm_num [div_eq_mul_inv]

private theorem lpNorm_nonnegative (p : ℝ≥0∞) (f : HOne) :
    0 ≤ OMA.S_mo_228946.lpNorm p f := ENNReal.toReal_nonneg

private theorem value_smul (r : ℝ) (f : HOne) :
    value (r • f) =ᵐ[(volume : Measure Space)] r • value f :=
  Lp.coeFn_smul r (f.val none)

private theorem value_add (f g : HOne) :
    value (f + g) =ᵐ[(volume : Measure Space)] value f + value g :=
  Lp.coeFn_add (f.val none) (g.val none)

private theorem lpNorm_smul (p : ℝ≥0∞) (r : ℝ) (f : HOne) :
    OMA.S_mo_228946.lpNorm p (r • f) = ‖r‖ * OMA.S_mo_228946.lpNorm p f := by
  simp only [OMA.S_mo_228946.lpNorm, eLpNorm_congr_ae (value_smul r f),
    eLpNorm_const_smul, ENNReal.toReal_mul]
  rfl

private theorem profile_small {p K ε : ℝ} (hp : 1 < p) (hK : 0 < K) (hε : 0 < ε) :
    ∃ (a : ℝ) (ha : 1 ≤ a), 1 ≤ K * a ∧
      OMA.S_mo_228946.lpNorm (ENNReal.ofReal p)
        (sobolevOf (profile K a hK (zero_lt_one.trans_le ha))) <
      ε * (K * a^2 * D) := by
  have hp' : 0 < p := by linarith
  have he : 0 < 2 - 2 / p := by
    have := (div_lt_iff₀ hp').2 (show (2 : ℝ) < 2 * p by linarith)
    linarith
  let B := K ^ (2 / p) * ‖base.toLp (ENNReal.ofReal p) volume‖
  have ht : Tendsto (fun a : ℝ => B * a ^ (-(2 - 2 / p))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he).const_mul B
  have hlarge : ∀ᶠ a : ℝ in atTop, B * a ^ (-(2 - 2 / p)) < ε * (K * D) :=
    ht.eventually (gt_mem_nhds (mul_pos hε (mul_pos hK Dpos)))
  obtain ⟨a, hab, ha, haK⟩ := (hlarge.and ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop K⁻¹))).exists
  have hapos := zero_lt_one.trans_le ha
  have hKa : 1 ≤ K * a := by
    rw [← mul_inv_cancel₀ hK.ne']
    exact mul_le_mul_of_nonneg_left haK hK.le
  refine ⟨a, ha, hKa, ?_⟩
  rw [profile_lp hK hapos hp', Real.mul_rpow hK.le hapos.le]
  have heq : a ^ (2 / p) = a ^ (-(2 - 2 / p)) * a^2 := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add hapos]
    congr 1
    push_cast
    ring
  rw [heq]
  unfold B at hab
  calc
    _ = (K ^ (2 / p) * ‖base.toLp (ENNReal.ofReal p) volume‖ *
          a ^ (-(2 - 2 / p))) * a^2 := by ring
    _ < (ε * (K * D)) * a^2 := mul_lt_mul_of_pos_right hab (by positivity)
    _ = _ := by ring

private theorem ratio_bound {p : ℝ≥0∞} (T : HOne →L[ℝ] ℝ) (f : HOne) :
    ‖T f‖ / (‖f‖ + OMA.S_mo_228946.lpNorm p f) ≤ ‖T‖ := by
  by_cases h : f = 0
  · subst f
    simpa using T.opNorm_nonneg
  · apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (lpNorm_nonnegative _ _))).2
    exact (T.le_opNorm f).trans <|
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (lpNorm_nonnegative _ _)) T.opNorm_nonneg

private theorem ratio_bdd (p : ℝ≥0∞) (T : HOne →L[ℝ] ℝ) :
    BddAbove {r | ∃ f : HOne, MemLp (value f) p volume ∧
      r = ‖T f‖ / (‖f‖ + OMA.S_mo_228946.lpNorm p f)} := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨f, _, rfl⟩
  exact ratio_bound T f

private theorem best_le (p : ℝ≥0∞) (T : HOne →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ f : HOne, MemLp (value f) p volume →
      ‖T f‖ / (‖f‖ + OMA.S_mo_228946.lpNorm p f) ≤ c) :
    bestConstant p T ≤ c := by
  have hz : MemLp (value (0 : HOne)) p volume := MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  unfold bestConstant
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

private theorem le_best {p : ℝ≥0∞} (T : HOne →L[ℝ] ℝ) (f : HOne)
    (hf : MemLp (value f) p volume) :
    ‖T f‖ / (‖f‖ + OMA.S_mo_228946.lpNorm p f) ≤ bestConstant p T :=
  le_csSup (ratio_bdd p T) ⟨f, hf, rfl⟩

private theorem best_sub_le (T S : HOne →L[ℝ] ℝ) (p : ℝ≥0∞) :
    bestConstant p T - bestConstant p S ≤ ‖T - S‖ := by
  rw [sub_le_iff_le_add']
  apply best_le
  intro f hf
  have h0 : 0 ≤ ‖f‖ + OMA.S_mo_228946.lpNorm p f :=
    add_nonneg (norm_nonneg _) (lpNorm_nonnegative _ _)
  calc
    _ ≤ (‖S f‖ + ‖(T - S) f‖) / (‖f‖ + OMA.S_mo_228946.lpNorm p f) := by
      apply div_le_div_of_nonneg_right _ h0
      simpa using (norm_add_le (S f) (T f - S f))
    _ ≤ _ := by rw [add_div]; exact add_le_add (le_best S f hf) (ratio_bound (T - S) f)

private theorem best_continuous (p : ℝ≥0∞) :
    Continuous (fun T : HOne →L[ℝ] ℝ => bestConstant p T) := by
  have h : LipschitzWith 1 (fun T : HOne →L[ℝ] ℝ => bestConstant p T) := by
    apply LipschitzWith.of_dist_le_mul
    intro T S
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
    have hrev : ‖S - T‖ = ‖T - S‖ := norm_sub_rev S T
    have hST := neg_le_neg (best_sub_le S T p)
    rw [hrev, neg_sub] at hST
    exact ⟨hST, best_sub_le T S p⟩
  exact h.continuous

private theorem lpNorm_add {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : HOne)
    (hf : MemLp (value f) p volume) :
    OMA.S_mo_228946.lpNorm p (f + g) ≤
      OMA.S_mo_228946.lpNorm p f + OMA.S_mo_228946.lpNorm p g := by
  unfold OMA.S_mo_228946.lpNorm
  rw [eLpNorm_congr_ae (value_add f g)]
  have hg : AEStronglyMeasurable (value g) volume := Lp.aestronglyMeasurable (g.val none)
  rw [toReal_eLpNorm (hf.aestronglyMeasurable.add hg),
    toReal_eLpNorm hf.aestronglyMeasurable, toReal_eLpNorm hg]
  exact MeasureTheory.lpNorm_add_le hf hp

private theorem ratio_inner (p : ℝ≥0∞) (g : HOne) (h : 0 < ‖g‖) :
    ‖(innerSL ℝ g) g‖ / (‖g‖ + OMA.S_mo_228946.lpNorm p g) =
      ‖g‖ / (1 + OMA.S_mo_228946.lpNorm p g / ‖g‖) := by
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
  have h' := lpNorm_nonnegative p g
  field_simp

private theorem profile_norm_one {K x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    OMA.S_mo_228946.lpNorm 1 (sobolevOf (profile K x hK hx)) =
      (K * x)^2 * ‖base.toLp 1 volume‖ := by
  have h := profile_lp hK hx (p := 1) zero_lt_one
  rw [ENNReal.ofReal_one, div_one, Real.rpow_two] at h
  exact h

/-- Unit vectors on opposite sides of the prescribed L¹ estimate, with small Lᵖ norms. -/
private theorem vectors {p r ε : ℝ} (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1) (hε : 0 < ε) :
    ∃ u v : HOne, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      MemLp (value u) (ENNReal.ofReal p) volume ∧
      MemLp (value v) (ENNReal.ofReal p) volume ∧
      OMA.S_mo_228946.lpNorm (ENNReal.ofReal p) u < ε ∧
      OMA.S_mo_228946.lpNorm (ENNReal.ofReal p) v < ε ∧
      bestConstant 1 (innerSL ℝ u) ≤ r ∧ r ≤ bestConstant 1 (innerSL ℝ v) := by
  set K := 4 * C / (r * D) with hK
  set B := ‖base.toLp 1 volume‖ with hB
  set L := D * (1 - r) / (1 + B) with hL
  have hKpos : 0 < K := by rw [hK]; exact div_pos (mul_pos (by norm_num) Cpos) (mul_pos hr Dpos)
  have hB0 : 0 ≤ B := norm_nonneg _
  have hLpos : 0 < L := by rw [hL]; exact div_pos (mul_pos Dpos (sub_pos.mpr hr₁)) (by linarith)
  obtain ⟨x, hx, hxK, hxu⟩ := profile_small hp hKpos hε
  obtain ⟨y, hy, _, hyv⟩ := profile_small hp hLpos hε
  let gu := profile K x hKpos (zero_lt_one.trans_le hx)
  let gv := profile L y hLpos (zero_lt_one.trans_le hy)
  let U := sobolevOf gu
  let V := sobolevOf gv
  have hu := profile_sobolev_lower hKpos (zero_lt_one.trans_le hx)
  have hv := profile_sobolev_lower hLpos (zero_lt_one.trans_le hy)
  change K * x^2 * D ≤ ‖U‖ at hu
  change L * y^2 * D ≤ ‖V‖ at hv
  have hu0 : 0 < ‖U‖ := lt_of_lt_of_le (mul_pos (mul_pos hKpos (sq_pos_of_pos (zero_lt_one.trans_le hx))) Dpos) hu
  have hv0 : 0 < ‖V‖ := lt_of_lt_of_le (mul_pos (mul_pos hLpos (sq_pos_of_pos (zero_lt_one.trans_le hy))) Dpos) hv
  let u := ‖U‖⁻¹ • U
  let v := ‖V‖⁻¹ • V
  have un : ‖u‖ = 1 := by
    change ‖‖U‖⁻¹ • U‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
  have vn : ‖v‖ = 1 := by
    change ‖‖V‖⁻¹ • V‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne']
  refine ⟨u, v, un, vn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((value_mem _ gu).const_smul _).ae_eq (value_smul _ U).symm
  · exact ((value_mem _ gv).const_smul _).ae_eq (value_smul _ V).symm
  · change OMA.S_mo_228946.lpNorm _ U < _ at hxu
    rw [show u = ‖U‖⁻¹ • U from rfl, lpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hu0).2 (hxu.trans_le (mul_le_mul_of_nonneg_left hu hε.le))
  · change OMA.S_mo_228946.lpNorm _ V < _ at hyv
    rw [show v = ‖V‖⁻¹ • V from rfl, lpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hv0).2 (hyv.trans_le (mul_le_mul_of_nonneg_left hv hε.le))
  · apply best_le
    intro f hf
    obtain ⟨hg, hgg⟩ := profile_kernel_bound hKpos hx hxK
    have h0 := inner_bound gu f hf (x^2 * C) hg hgg
    have hcoeff : 4 * (x^2 * C) ≤ r * ‖U‖ := by
      have he : 4 * (x^2 * C) = r * (K * x^2 * D) := by
        rw [hK]
        field_simp [hr.ne', Dpos.ne']
      rw [he]
      exact mul_le_mul_of_nonneg_left hu hr.le
    have hpoint : ‖(innerSL ℝ u) f‖ ≤ r * OMA.S_mo_228946.lpNorm 1 f := by
      rw [innerSL_apply_apply, show u = ‖U‖⁻¹ • U from rfl, real_inner_smul_left U f (‖U‖⁻¹), norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), ← div_eq_inv_mul, div_le_iff₀ hu0]
      exact h0.trans (by
        have H := mul_le_mul_of_nonneg_right hcoeff (lpNorm_nonnegative 1 f)
        convert H using 1 <;> ring)
    by_cases hfz : f = 0
    · subst f
      simp [hr.le]
    · apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hfz)
        (lpNorm_nonnegative 1 f))).2
      exact hpoint.trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))
  · have hvl : OMA.S_mo_228946.lpNorm 1 v ≤ 1 - r := by
      rw [show v = ‖V‖⁻¹ • V from rfl, lpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), ← div_eq_inv_mul]
      apply (div_le_iff₀ hv0).2
      rw [show OMA.S_mo_228946.lpNorm 1 V = (L * y)^2 * B from
        profile_norm_one hLpos (zero_lt_one.trans_le hy)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by linarith))
      have H : L * B ≤ (1 - r) * D := by
        rw [hL, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr₁.le) Dpos.le]
      have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ L * y^2 by positivity)
      convert H' using 1 <;> ring
    have h := le_best (innerSL ℝ v) v
      (((value_mem 1 gv).const_smul _).ae_eq (value_smul _ V).symm)
    rw [ratio_inner _ _ (by rw [vn]; norm_num), vn] at h
    refine le_trans ?_ h
    rw [div_one, le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (lpNorm_nonnegative 1 v))]
    nlinarith [mul_le_mul_of_nonneg_left hvl hr.le, sq_nonneg (1 - r)]

private theorem best_pos_smul (p : ℝ≥0∞) (T : HOne →L[ℝ] ℝ) (b : ℝ) (hb : 0 < b) :
    bestConstant p (b • T) = b * bestConstant p T := by
  apply le_antisymm
  · apply best_le
    intro f hf
    simp only [smul_apply, norm_smul, Real.norm_of_nonneg hb.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_best T f hf) hb.le
  · rw [← le_div_iff₀' hb]
    apply best_le
    intro f hf
    apply (le_div_iff₀' hb).2
    simpa only [smul_apply, norm_smul, Real.norm_of_nonneg hb.le, mul_div_assoc]
      using le_best (b • T) f hf

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_228946.main := by
  refine ⟨fun p T => best_le _ _ _ fun f _ => ratio_bound T f, ?_⟩
  intro p a b c hp _ ha hab hcb
  have hb := ha.trans hab
  let r := a / b
  let q := max 0 (c / b)
  let ε := (1 - q) / 4
  have hr : 0 < r := div_pos ha hb
  have hr₁ : r < 1 := (div_lt_one hb).2 hab
  have hq₀ : 0 ≤ q := le_max_left _ _
  have hq₁ : q < 1 := max_lt_iff.mpr ⟨zero_lt_one, (div_lt_one hb).2 hcb⟩
  have hε : 0 < ε := by dsimp [ε]; positivity
  let P := ENNReal.ofReal p
  obtain ⟨u, v₀, hu, hv₀, hmu, hmv₀, hlu, hlv₀, hbu, hbv₀⟩ := vectors hp hr hr₁ hε
  have ⟨v, hv, hmv, hlv, hbv, huv⟩ :
      ∃ v : HOne, ‖v‖ = 1 ∧ MemLp (value v) P volume ∧
        OMA.S_mo_228946.lpNorm P v < ε ∧ r ≤ bestConstant 1 (innerSL ℝ v) ∧
        0 ≤ ⟪u, v⟫_ℝ := by
    by_cases h : 0 ≤ ⟪u, v₀⟫_ℝ
    · exact ⟨v₀, hv₀, hmv₀, hlv₀, hbv₀, h⟩
    · refine ⟨(-1 : ℝ) • v₀, ?_, (hmv₀.const_smul _).ae_eq (value_smul _ _).symm,
        ?_, ?_, ?_⟩
      · simpa [norm_smul] using hv₀
      · rw [lpNorm_smul]
        simpa using hlv₀
      · simpa [bestConstant, innerSL_apply_apply, real_inner_smul_left] using hbv₀
      · simpa [real_inner_smul_right] using le_of_not_ge h
  -- Interpolate on the unit sphere through vectors with small Lᵖ norms.
  let w : ℝ → HOne := fun t => (1 - t) • u + t • v
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hwp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 / 2 ≤ ‖w t‖ := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcross : 0 ≤ (1-t) * t * ⟪u, v⟫_ℝ :=
      mul_nonneg (mul_nonneg ht' ht.1) huv
    have h := norm_add_sq_real ((1-t) • u) (t • v)
    have hinner : ⟪(1-t) • u, t • v⟫_ℝ = (1-t) * (t * ⟪u, v⟫_ℝ) :=
      (real_inner_smul_left u (t • v) (1-t)).trans
        (congrArg ((1-t) * ·) (real_inner_smul_right u v t))
    rw [norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg ht', Real.norm_of_nonneg ht.1, hinner] at h
    change ‖w t‖^2 = _ at h
    nlinarith [sq_nonneg (t - 1/2), norm_nonneg (w t)]
  let z : ℝ → HOne := fun t => ‖w t‖⁻¹ • w t
  have hzc : ContinuousOn z (Set.Icc 0 1) :=
    (hwc.norm.continuousOn.inv₀ fun t ht => (lt_of_lt_of_le (by norm_num) (hwp t ht)).ne').smul
      hwc.continuousOn
  have hz₀ : z 0 = u := by
    have hw₀ : w 0 = u := by simp [w]
    change ‖w 0‖⁻¹ • w 0 = u
    rw [hw₀, hu, inv_one, one_smul]
  have hz₁ : z 1 = v := by
    have hw₁ : w 1 = v := by simp [w]
    change ‖w 1‖⁻¹ • w 1 = v
    rw [hw₁, hv, inv_one, one_smul]
  have hfc : ContinuousOn (fun t => bestConstant 1 (innerSL ℝ (z t))) (Set.Icc 0 1) :=
    (best_continuous 1).comp_continuousOn ((innerSL ℝ).continuous.comp_continuousOn hzc)
  have hbetween : r ∈ Set.Icc (bestConstant 1 (innerSL ℝ (z 0)))
      (bestConstant 1 (innerSL ℝ (z 1))) := by simpa [hz₀, hz₁] using And.intro hbu hbv
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (by norm_num) hfc hbetween
  have hwp' : 0 < ‖w t‖ := lt_of_lt_of_le (by norm_num) (hwp t ht)
  have hzn : ‖z t‖ = 1 := by
    change ‖‖w t‖⁻¹ • w t‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp'.le), inv_mul_cancel₀ hwp'.ne']
  have hwa : MemLp (value ((1-t) • u)) P volume :=
    (hmu.const_smul _).ae_eq (value_smul _ _).symm
  have hwb : MemLp (value (t • v)) P volume :=
    (hmv.const_smul _).ae_eq (value_smul _ _).symm
  have hwm : MemLp (value (w t)) P volume :=
    (hwa.add hwb).ae_eq (value_add _ _).symm
  have hzm : MemLp (value (z t)) P volume :=
    (hwm.const_smul _).ae_eq (value_smul _ _).symm
  have hlw : OMA.S_mo_228946.lpNorm P (w t) ≤ ε := by
    refine (lpNorm_add (by simpa [P] using hp.le) _ _ hwa).trans ?_
    rw [lpNorm_smul, lpNorm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hlu.le (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hlv.le ht.1]
  have hlz : OMA.S_mo_228946.lpNorm P (z t) ≤ 2 * ε := by
    rw [show z t = ‖w t‖⁻¹ • w t from rfl, lpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp'.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hwp').2 (hlw.trans (by nlinarith [mul_le_mul_of_nonneg_left (hwp t ht) hε.le]))
  have hbest := le_best (innerSL ℝ (z t)) (z t) hzm
  rw [ratio_inner _ _ (by rw [hzn]; norm_num), hzn, div_one] at hbest
  have hstrict : q < bestConstant P (innerSL ℝ (z t)) := by
    refine lt_of_lt_of_le ?_ hbest
    rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (lpNorm_nonnegative _ _))]
    have H := mul_le_mul_of_nonneg_left hlz hq₀
    dsimp [ε] at H
    nlinarith [sq_nonneg (1 - q)]
  refine ⟨b • innerSL ℝ (z t), ?_, ?_, ?_⟩
  · have H : (b • innerSL ℝ (z t)) = innerSL ℝ (b • z t) := by
      ext f
      exact (real_inner_smul_left (z t) f b).symm
    rw [H, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg hb.le, hzn, mul_one]
  · change bestConstant 1 (innerSL ℝ (z t)) = r at htr
    rw [best_pos_smul _ _ _ hb, htr]
    exact mul_div_cancel₀ a hb.ne'
  · rw [best_pos_smul _ _ _ hb]
    apply (div_lt_iff₀' hb).1
    exact lt_of_le_of_lt (le_max_right 0 (c / b)) hstrict
