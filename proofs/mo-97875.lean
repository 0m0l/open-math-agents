import OMAStatements.S_mo_97875

open OMA.S_mo_97875 MeasureTheory ProbabilityTheory Real Set

lemma gauss2_eq : (gaussianReal 0 1).prod (gaussianReal 0 1) =
    (volume : Measure (ℝ × ℝ)).withDensity
      (fun p => ENNReal.ofReal ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (by fun_prop) (by fun_prop), Measure.volume_eq_prod]
  congr 1
  ext p
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (-p.1 ^ 2 / 2) = -p.1 ^ 2 / 2 from rfl]
  have h1 : rexp (-p.1 ^ 2 / 2) * rexp (-p.2 ^ 2 / 2) = rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc (√(2 * π))⁻¹ * rexp (-p.1 ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-p.2 ^ 2 / 2))
      = ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (rexp (-p.1 ^ 2 / 2) * rexp (-p.2 ^ 2 / 2)) := by ring
    _ = _ := by rw [h1, h2]

lemma radial_deriv : ∀ x ∈ Ici (0 : ℝ),
    HasDerivAt (fun r : ℝ => -rexp (-(r ^ 2) / 2)) (x * rexp (-(x ^ 2) / 2)) x := by
  intro x _
  have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2) / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine this.congr_deriv ?_
    norm_num
    ring
  exact (h1.exp.neg).congr_deriv (by ring)

lemma radial_tendsto : Filter.Tendsto (fun r : ℝ => -rexp (-(r ^ 2) / 2)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun r : ℝ => r ^ 2 / 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  have h2 : Filter.Tendsto (fun r : ℝ => -(r ^ 2) / 2) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp h).congr (fun r => by simp [neg_div])
  simpa using (Real.tendsto_exp_atBot.comp h2).neg

lemma radial_integrable : IntegrableOn (fun x : ℝ => x * rexp (-(x ^ 2) / 2)) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (g := fun r : ℝ => -rexp (-(r ^ 2) / 2))
    (g' := fun x : ℝ => x * rexp (-(x ^ 2) / 2)) (l := 0) ?_ (fun x hx => radial_deriv x hx.out.le) ?_
    radial_tendsto
  · exact (radial_deriv 0 (by simp)).continuousAt.continuousWithinAt
  · intro x hx; exact mul_nonneg hx.out.le (Real.exp_pos _).le

lemma radial_int : ∫ r in Ioi (0 : ℝ), r * rexp (-(r ^ 2) / 2) = 1 := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' radial_deriv radial_integrable radial_tendsto
  simpa using this

lemma cos_pos_iff_of_mem (θ : ℝ) (h1 : -π < θ) (h2 : θ < π) :
    0 < cos θ ↔ θ ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor
  · intro h
    by_contra hn
    simp only [mem_Ioo, not_and_or, not_lt] at hn
    rcases hn with hn | hn
    · have : cos θ ≤ 0 := by
        rw [← cos_neg]; exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · have : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)
      linarith
  · intro h; exact cos_pos_of_mem_Ioo h

lemma wedge_iff (α r θ : ℝ) (h0 : 0 < α) (hπ : α < π) (hr : 0 < r) (h1 : -π < θ) (h2 : θ < π) :
    (0 < r * cos θ ∧ 0 < cos α * (r * cos θ) + sin α * (r * sin θ)) ↔
      θ ∈ Ioo (α - π / 2) (π / 2) := by
  have hc : cos α * (r * cos θ) + sin α * (r * sin θ) = r * cos (θ - α) := by
    rw [cos_sub]; ring
  rw [hc, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr, cos_pos_iff_of_mem θ h1 h2]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨?_, hb⟩
    by_contra hn
    push Not at hn
    have : cos (θ - α) ≤ 0 := by
      rw [← cos_neg]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith
  · rintro ⟨ha, hb⟩
    refine ⟨⟨by linarith, hb⟩, ?_⟩
    exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma wedge (α : ℝ) (h0 : 0 < α) (hπ : α < π) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2} =
      ENNReal.ofReal ((π - α) / (2 * π)) := by
  set S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < cos α * p.1 + sin α * p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ => cos α * p.1 + sin α * p.2))
  set f : ℝ × ℝ → ENNReal :=
    fun p => ENNReal.ofReal ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) with hf
  rw [gauss2_eq, withDensity_apply _ hSm, ← lintegral_indicator hSm,
    ← lintegral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • S.indicator f (polarCoord.symm p) =
        ENNReal.ofReal (p.1 * ((2 * π)⁻¹ * rexp (-(p.1 ^ 2) / 2))) *
          (Ioo (α - π / 2) (π / 2)).indicator (fun _ => (1 : ENNReal)) p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      have := sin_sq_add_cos_sq θ
      nlinarith
    have hiff := wedge_iff α r θ h0 hπ hr hθ.1 hθ.2
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hm : θ ∈ Ioo (α - π / 2) (π / 2)
    · have hmS : (r * cos θ, r * sin θ) ∈ S := (hiff.mpr hm)
      rw [indicator_of_mem hmS, indicator_of_mem hm, mul_one, hf]
      simp only [hsq]
      rw [← ENNReal.ofReal_mul hr.le]
    · have hmS : (r * cos θ, r * sin θ) ∉ S := fun h => hm (hiff.mp h)
      rw [indicator_of_notMem hmS, indicator_of_notMem hm]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key]
  have hA : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ((2 * π)⁻¹ * rexp (-r ^ 2 / 2))) =
      ENNReal.ofReal (2 * π)⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      have : ∀ r : ℝ, r * ((2 * π)⁻¹ * rexp (-r ^ 2 / 2)) = (2 * π)⁻¹ * (r * rexp (-(r ^ 2) / 2)) := by
        intro r; ring
      simp_rw [this]
      rw [integral_const_mul, radial_int, mul_one]
    · simpa [mul_left_comm] using radial_integrable.const_mul ((2 * π)⁻¹)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (le_of_lt hr) (by positivity)
  have hB : ∫⁻ θ in Ioo (-π) π, (Ioo (α - π / 2) (π / 2)).indicator (fun _ => (1 : ENNReal)) θ =
      ENNReal.ofReal (π - α) := by
    rw [lintegral_indicator_const measurableSet_Ioo, one_mul,
      Measure.restrict_apply measurableSet_Ioo]
    have : Ioo (α - π / 2) (π / 2) ∩ Ioo (-π) π = Ioo (α - π / 2) (π / 2) := by
      apply inter_eq_left.mpr
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [this, Real.volume_Ioo]
    congr 1
    ring
  rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict,
    lintegral_prod_mul
      (f := fun r : ℝ => ENNReal.ofReal (r * ((2 * π)⁻¹ * rexp (-r ^ 2 / 2))))
      (g := fun θ : ℝ => (Ioo (α - π / 2) (π / 2)).indicator (fun _ => (1 : ENNReal)) θ)
      (by fun_prop) (measurable_const.indicator measurableSet_Ioo).aemeasurable, hA, hB, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

abbrev E4 := EuclideanSpace ℝ (Fin 4)

lemma coord_prod : (Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)).map
    (fun x : Fin 4 → ℝ => (x 0, x 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hind : IndepFun (fun x : Fin 4 → ℝ => x 0) (fun x : Fin 4 → ℝ => x 1)
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)) := by
    have := iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 1)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
    exact this.indepFun (by decide)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable).mp hind]
  have h0 := (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) 0).map_eq
  have h1 := (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) 1).map_eq
  rw [h0, h1]

/-- An orthonormal basis of `E4` whose first two vectors are `e1, e2` (given orthonormal). -/
lemma exists_basis (e1 e2 : E4) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1) (h12 : inner ℝ e1 e2 = 0) :
    ∃ b : OrthonormalBasis (Fin 4) ℝ E4, b 0 = e1 ∧ b 1 = e2 := by
  have hcard : Module.finrank ℝ E4 = Fintype.card (Fin 4) := by simp
  let f : Fin 4 → E4 := ![e1, e2, 0, 0]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 4)).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [f, Set.domRestrict, h1, h2, h12, real_inner_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  exact ⟨b, by simpa [f] using hb 0 (by simp), by simpa [f] using hb 1 (by simp)⟩

lemma meas_inner (u : E4) : Measurable fun x : E4 => inner ℝ u x :=
  (continuous_const.inner continuous_id).measurable

lemma pair_prob (u v : E4) (hu : u ≠ 0) (hv : v ≠ 0)
    (hlt : |inner ℝ u v| < ‖u‖ * ‖v‖) :
    stdGaussian E4 {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      ENNReal.ofReal ((π - InnerProductGeometry.angle u v) / (2 * π)) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨e1, he1def⟩ : ∃ e : E4, e = ‖u‖⁻¹ • u := ⟨_, rfl⟩
  obtain ⟨vh, hvhdef⟩ : ∃ e : E4, e = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = inner ℝ e1 vh := ⟨_, rfl⟩
  have hne1 : ‖e1‖ = 1 := by
    rw [he1def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hnvh : ‖vh‖ = 1 := by
    rw [hvhdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have hc : c = inner ℝ u v / (‖u‖ * ‖v‖) := by
    rw [hcdef, he1def, hvhdef, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hcabs : |c| < 1 := by
    rw [hc, abs_div, abs_of_pos (mul_pos hun hvn), div_lt_one (mul_pos hun hvn)]
    exact hlt
  have hc2 : c ^ 2 < 1 := by
    have := abs_lt.mp hcabs
    nlinarith [this.1, this.2]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = √(1 - c ^ 2) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [hsdef]; exact Real.sq_sqrt (by linarith)
  obtain ⟨e2, he2def⟩ : ∃ e : E4, e = s⁻¹ • (vh - c • e1) := ⟨_, rfl⟩
  have hi11 : inner ℝ e1 e1 = 1 := by
    rw [real_inner_self_eq_norm_sq, hne1]; norm_num
  have hi_vh_e1 : inner ℝ vh e1 = c := by rw [real_inner_comm, ← hcdef]
  have hvv : inner ℝ vh vh = 1 := by
    rw [real_inner_self_eq_norm_sq, hnvh]; norm_num
  have h12 : inner ℝ e1 e2 = 0 := by
    rw [he2def, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hi11, ← hcdef]
    simp
  have hne2 : ‖e2‖ = 1 := by
    have : inner ℝ e2 e2 = 1 := by
      rw [he2def]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        hvv, hi_vh_e1, hi11, ← hcdef]
      have hs0 : s ≠ 0 := hs.ne'
      field_simp
      nlinarith [hs2]
    rw [real_inner_self_eq_norm_sq] at this
    have h0 : 0 ≤ ‖e2‖ := norm_nonneg _
    nlinarith
  obtain ⟨b, hb0, hb1⟩ := exists_basis e1 e2 hne1 hne2 h12
  have hvdecomp : vh = c • e1 + s • e2 := by
    rw [he2def, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hu_eq : u = ‖u‖ • b 0 := by
    rw [hb0, he1def, smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
  have hv_eq : v = ‖v‖ • (c • b 0 + s • b 1) := by
    rw [hb0, hb1, ← hvdecomp, hvhdef, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
  have hbo := b.orthonormal
  rw [orthonormal_iff_ite] at hbo
  have hinu : ∀ x : Fin 4 → ℝ, inner ℝ u (∑ i, x i • b i) = ‖u‖ * x 0 := by
    intro x
    conv_lhs => rw [hu_eq]
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, hbo]
    simp
    ring
  have hinv : ∀ x : Fin 4 → ℝ, inner ℝ v (∑ i, x i • b i) = ‖v‖ * (c * x 0 + s * x 1) := by
    intro x
    conv_lhs => rw [hv_eq]
    rw [inner_sum]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, hbo]
    simp [Fin.sum_univ_four]
    ring
  have hc1 := abs_lt.mp hcabs
  have hα0 : 0 < Real.arccos c := Real.arccos_pos.mpr hc1.2
  have hαπ : Real.arccos c < π := Real.arccos_lt_pi.mpr hc1.1
  have hcosα : cos (Real.arccos c) = c := Real.cos_arccos hc1.1.le hc1.2.le
  have hsinα : sin (Real.arccos c) = s := by rw [Real.sin_arccos, hsdef]
  have hang : InnerProductGeometry.angle u v = Real.arccos c := by
    rw [InnerProductGeometry.angle, hc]
  have hSm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos (Real.arccos c) * p.1 + sin (Real.arccos c) * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        (by fun_prop : Measurable fun p : ℝ × ℝ => cos (Real.arccos c) * p.1 + sin (Real.arccos c) * p.2))
  have hT : Measurable (fun x : Fin 4 → ℝ => ∑ i, x i • b i) := by fun_prop
  have hA : MeasurableSet {x : E4 | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} :=
    (measurableSet_lt measurable_const (meas_inner u)).inter
      (measurableSet_lt measurable_const (meas_inner v))
  have hpre : (fun x : Fin 4 → ℝ => ∑ i, x i • b i) ⁻¹' {x : E4 | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (fun x : Fin 4 → ℝ => (x 0, x 1)) ⁻¹'
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < cos (Real.arccos c) * p.1 + sin (Real.arccos c) * p.2} := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, hinu, hinv, hcosα, hsinα,
      mul_pos_iff_of_pos_left hun, mul_pos_iff_of_pos_left hvn]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hT hA, hpre,
    ← Measure.map_apply (by fun_prop) hSm, coord_prod, wedge _ hα0 hαπ, hang]

lemma sym_gauss : (stdGaussian E4).map (fun x : E4 => -x) = stdGaussian E4 := by
  have := stdGaussian_map (E := E4) (F := E4) (LinearIsometryEquiv.neg ℝ)
  simpa using this

lemma null_hyp (w : E4) (hw : w ≠ 0) : stdGaussian E4 {x | inner ℝ w x = 0} = 0 := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E4) (innerSL ℝ w)
  have hvar : (Var[(innerSL ℝ w); stdGaussian E4]).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian]
    have : 0 < ‖innerSL ℝ w‖ := by
      rw [innerSL_apply_norm]; exact norm_pos_iff.mpr hw
    have h2 : 0 < ‖innerSL ℝ w‖ ^ 2 := by positivity
    exact (Real.toNNReal_pos.mpr h2).ne'
  have hset : {x : E4 | inner ℝ w x = 0} = (innerSL ℝ w) ⁻¹' {0} := by
    ext x; simp
  rw [hset, ← Measure.map_apply (innerSL ℝ w).continuous.measurable (measurableSet_singleton 0),
    hmap]
  exact gaussianReal_absolutelyContinuous _ hvar (by simp)

lemma neg_preimage_meas (A : Set E4) (hA : MeasurableSet A) :
    stdGaussian E4 ((fun x : E4 => -x) ⁻¹' A) = stdGaussian E4 A := by
  conv_rhs => rw [← sym_gauss]
  rw [Measure.map_apply measurable_neg hA]

lemma lt_ae_compl (w : E4) (hw : w ≠ 0) :
    {x : E4 | inner ℝ w x < 0} =ᵐ[stdGaussian E4] {x : E4 | 0 < inner ℝ w x}ᶜ := by
  have hz := null_hyp w hw
  rw [measure_eq_zero_iff_ae_notMem] at hz
  filter_upwards [hz] with x hx
  apply propext
  show inner ℝ w x < 0 ↔ ¬ (0 < inner ℝ w x)
  rw [not_lt]
  constructor
  · intro h; exact h.le
  · intro h; exact lt_of_le_of_ne h hx

lemma half (w : E4) (hw : w ≠ 0) : (stdGaussian E4).real {x | 0 < inner ℝ w x} = 1 / 2 := by
  have hA : MeasurableSet {x : E4 | 0 < inner ℝ w x} :=
    measurableSet_lt measurable_const (meas_inner w)
  have h1 : (stdGaussian E4).real {x | inner ℝ w x < 0} =
      (stdGaussian E4).real {x | 0 < inner ℝ w x} := by
    have : {x : E4 | inner ℝ w x < 0} = (fun x : E4 => -x) ⁻¹' {x | 0 < inner ℝ w x} := by
      ext x; simp
    rw [this]
    unfold Measure.real
    rw [neg_preimage_meas _ hA]
  have h2 := probReal_compl_eq_one_sub (μ := stdGaussian E4) hA
  have h3 : (stdGaussian E4).real {x : E4 | inner ℝ w x < 0} =
      (stdGaussian E4).real {x : E4 | 0 < inner ℝ w x}ᶜ := measureReal_congr (lt_ae_compl w hw)
  rw [← h3, h1] at h2
  linarith

lemma triple (w1 w2 w3 : E4) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) (h3 : w3 ≠ 0) :
    (stdGaussian E4).real {x | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} =
      ((stdGaussian E4).real {x | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x}
        + (stdGaussian E4).real {x | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w3 x}
        + (stdGaussian E4).real {x | 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} - 1 / 2) / 2 := by
  have mA : ∀ w : E4, MeasurableSet {x : E4 | 0 < inner ℝ w x} :=
    fun w => measurableSet_lt measurable_const (meas_inner w)
  have hz : ∀ w : E4, w ≠ 0 → ∀ᵐ x ∂(stdGaussian E4), inner ℝ w x ≠ 0 := by
    intro w hw
    have := null_hyp w hw
    rw [measure_eq_zero_iff_ae_notMem] at this
    filter_upwards [this] with x hx
    exact hx
  have hTm : MeasurableSet {x : E4 | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} :=
    (mA w1).inter ((mA w2).inter (mA w3))
  have hT' : (stdGaussian E4).real
      {x : E4 | inner ℝ w1 x < 0 ∧ inner ℝ w2 x < 0 ∧ inner ℝ w3 x < 0} =
      (stdGaussian E4).real {x | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} := by
    have : {x : E4 | inner ℝ w1 x < 0 ∧ inner ℝ w2 x < 0 ∧ inner ℝ w3 x < 0} =
        (fun x : E4 => -x) ⁻¹' {x | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} := by
      ext x; simp
    rw [this]
    unfold Measure.real
    rw [neg_preimage_meas _ hTm]
  have hmU : MeasurableSet ({x : E4 | 0 < inner ℝ w1 x} ∪ {x : E4 | 0 < inner ℝ w2 x} ∪
      {x : E4 | 0 < inner ℝ w3 x}) := ((mA w1).union (mA w2)).union (mA w3)
  have hC : (stdGaussian E4).real
      {x : E4 | inner ℝ w1 x < 0 ∧ inner ℝ w2 x < 0 ∧ inner ℝ w3 x < 0} =
      1 - (stdGaussian E4).real ({x : E4 | 0 < inner ℝ w1 x} ∪ {x : E4 | 0 < inner ℝ w2 x} ∪
        {x : E4 | 0 < inner ℝ w3 x}) := by
    rw [← probReal_compl_eq_one_sub hmU]
    apply measureReal_congr
    filter_upwards [hz w1 h1, hz w2 h2, hz w3 h3] with x a b c
    apply propext
    change x ∈ {x : E4 | inner ℝ w1 x < 0 ∧ inner ℝ w2 x < 0 ∧ inner ℝ w3 x < 0} ↔
      x ∈ ({x : E4 | 0 < inner ℝ w1 x} ∪ {x : E4 | 0 < inner ℝ w2 x} ∪
        {x : E4 | 0 < inner ℝ w3 x})ᶜ
    simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_lt]
    constructor
    · rintro ⟨p, q, r⟩; exact ⟨⟨p.le, q.le⟩, r.le⟩
    · rintro ⟨⟨p, q⟩, r⟩; exact ⟨lt_of_le_of_ne p a, lt_of_le_of_ne q b, lt_of_le_of_ne r c⟩
  have e12 := measureReal_union_add_inter (μ := stdGaussian E4)
    (s := {x : E4 | 0 < inner ℝ w1 x}) (mA w2)
  have e123 := measureReal_union_add_inter (μ := stdGaussian E4)
    (s := {x : E4 | 0 < inner ℝ w1 x} ∪ {x : E4 | 0 < inner ℝ w2 x}) (mA w3)
  have e1323 := measureReal_union_add_inter (μ := stdGaussian E4)
    (s := {x : E4 | 0 < inner ℝ w1 x} ∩ {x : E4 | 0 < inner ℝ w3 x})
    ((mA w2).inter (mA w3))
  have s1 : ({x : E4 | 0 < inner ℝ w1 x} ∪ {x : E4 | 0 < inner ℝ w2 x}) ∩
      {x : E4 | 0 < inner ℝ w3 x} = ({x : E4 | 0 < inner ℝ w1 x} ∩ {x : E4 | 0 < inner ℝ w3 x}) ∪
        ({x : E4 | 0 < inner ℝ w2 x} ∩ {x : E4 | 0 < inner ℝ w3 x}) := Set.union_inter_distrib_right _ _ _
  have s2 : ({x : E4 | 0 < inner ℝ w1 x} ∩ {x : E4 | 0 < inner ℝ w3 x}) ∩
      ({x : E4 | 0 < inner ℝ w2 x} ∩ {x : E4 | 0 < inner ℝ w3 x}) =
      {x : E4 | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} := by
    ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [s1] at e123
  rw [s2] at e1323
  have p1 := half w1 h1
  have p2 := half w2 h2
  have p3 := half w3 h3
  have i12 : {x : E4 | 0 < inner ℝ w1 x} ∩ {x : E4 | 0 < inner ℝ w2 x} =
      {x : E4 | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w2 x} := rfl
  have i13 : {x : E4 | 0 < inner ℝ w1 x} ∩ {x : E4 | 0 < inner ℝ w3 x} =
      {x : E4 | 0 < inner ℝ w1 x ∧ 0 < inner ℝ w3 x} := rfl
  have i23 : {x : E4 | 0 < inner ℝ w2 x} ∩ {x : E4 | 0 < inner ℝ w3 x} =
      {x : E4 | 0 < inner ℝ w2 x ∧ 0 < inner ℝ w3 x} := rfl
  rw [i12] at e12
  rw [i13, i23] at e1323 e123
  rw [hT'] at hC
  linarith

def vz (k i : Fin 4) : ℤ := (if i < k then 4 else 0) - (k.val : ℤ)

def Gz (a b : Fin 4) : ℤ := vz a 0 * vz b 0 + vz a 1 * vz b 1 + vz a 2 * vz b 2 + vz a 3 * vz b 3

def ipz (a b c d : Fin 4) : ℤ := Gz b d - Gz b c - Gz a d + Gz a c

def keyz (g n1 n2 : ℤ) : ℕ :=
  if g = 0 then 0 else if g * g * 9 = n1 * n2 then (if g < 0 then 1 else 2)
  else if g < 0 ∧ g * g * 3 = n1 * n2 then 3 else 4

def rk (a0 a1 a2 _a3 i : Fin 4) : Fin 4 :=
  if a0 = i then 0 else if a1 = i then 1 else if a2 = i then 2 else 3

abbrev ascR (a0 a1 a2 a3 i : Fin 4) : Prop := rk a0 a1 a2 a3 i < rk a0 a1 a2 a3 (i + 1)

def cnt (a0 a1 a2 a3 : Fin 4) : ℕ :=
  (if ascR a0 a1 a2 a3 0 then 1 else 0) + (if ascR a0 a1 a2 a3 1 then 1 else 0) +
    (if ascR a0 a1 a2 a3 2 then 1 else 0) + (if ascR a0 a1 a2 a3 3 then 1 else 0)

def kk12 (a0 a1 a2 _a3 : Fin 4) : ℕ :=
  keyz (ipz a0 a1 a1 a2) (ipz a0 a1 a0 a1) (ipz a1 a2 a1 a2)

def kk13 (a0 a1 a2 a3 : Fin 4) : ℕ :=
  keyz (ipz a0 a1 a2 a3) (ipz a0 a1 a0 a1) (ipz a2 a3 a2 a3)

def kk23 (_a0 a1 a2 a3 : Fin 4) : ℕ :=
  keyz (ipz a1 a2 a2 a3) (ipz a1 a2 a1 a2) (ipz a2 a3 a2 a3)

lemma cls_pos : ∀ a0 a1 a2 a3 : Fin 4, a0 ≠ a1 → a1 ≠ a2 → a2 ≠ a3 →
    (0 < ipz a0 a1 a0 a1 ∧ 0 < ipz a1 a2 a1 a2 ∧ 0 < ipz a2 a3 a2 a3) := by decide

lemma cls_A : ∀ a0 a1 a2 a3 : Fin 4, a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 →
    a2 ≠ a3 → ((cnt a0 a1 a2 a3 = 1 ∨ cnt a0 a1 a2 a3 = 3) →
      kk12 a0 a1 a2 a3 = 1 ∧ kk13 a0 a1 a2 a3 = 1 ∧ kk23 a0 a1 a2 a3 = 1) := by decide

lemma cls_C : ∀ a0 a1 a2 a3 : Fin 4, a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 →
    a2 ≠ a3 → (¬ (cnt a0 a1 a2 a3 = 1 ∨ cnt a0 a1 a2 a3 = 3) →
      (∀ i : Fin 4, ascR a0 a1 a2 a3 i ↔ ¬ ascR a0 a1 a2 a3 (i + 1)) →
      (kk12 a0 a1 a2 a3 = 0 ∧ kk13 a0 a1 a2 a3 = 3 ∧ kk23 a0 a1 a2 a3 = 3) ∨
        (kk12 a0 a1 a2 a3 = 3 ∧ kk13 a0 a1 a2 a3 = 0 ∧ kk23 a0 a1 a2 a3 = 3) ∨
        (kk12 a0 a1 a2 a3 = 3 ∧ kk13 a0 a1 a2 a3 = 3 ∧ kk23 a0 a1 a2 a3 = 0)) := by decide

lemma cls_B : ∀ a0 a1 a2 a3 : Fin 4, a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a1 ≠ a2 → a1 ≠ a3 →
    a2 ≠ a3 → (¬ (cnt a0 a1 a2 a3 = 1 ∨ cnt a0 a1 a2 a3 = 3) →
      ¬ (∀ i : Fin 4, ascR a0 a1 a2 a3 i ↔ ¬ ascR a0 a1 a2 a3 (i + 1)) →
      (kk12 a0 a1 a2 a3 = 2 ∧ kk13 a0 a1 a2 a3 = 3 ∧ kk23 a0 a1 a2 a3 = 3) ∨
        (kk12 a0 a1 a2 a3 = 3 ∧ kk13 a0 a1 a2 a3 = 2 ∧ kk23 a0 a1 a2 a3 = 3) ∨
        (kk12 a0 a1 a2 a3 = 3 ∧ kk13 a0 a1 a2 a3 = 3 ∧ kk23 a0 a1 a2 a3 = 2)) := by decide

noncomputable def Vv (k : Fin 4) : E4 := WithLp.toLp 2 (fun i : Fin 4 => (vz k i : ℝ) / 4)

noncomputable def Ww (a b : Fin 4) : E4 := Vv b - Vv a

lemma inner_Vv (k : Fin 4) (x : E4) : inner ℝ (Vv k) x = bridge x k := by
  simp only [Vv, PiLp.inner_apply, Fin.sum_univ_four, bridge, vz]
  fin_cases k <;> simp <;> ring

lemma inner_Vv_Vv (a b : Fin 4) : inner ℝ (Vv a) (Vv b) = (Gz a b : ℝ) / 16 := by
  simp only [Vv, PiLp.inner_apply, Fin.sum_univ_four, Gz]
  push_cast
  simp
  ring

lemma inner_Ww_x (a b : Fin 4) (x : E4) : inner ℝ (Ww a b) x = bridge x b - bridge x a := by
  rw [Ww, inner_sub_left, inner_Vv, inner_Vv]

lemma inner_Ww_Ww (a b c d : Fin 4) :
    inner ℝ (Ww a b) (Ww c d) = (ipz a b c d : ℝ) / 16 := by
  rw [Ww, Ww, inner_sub_left, inner_sub_right, inner_sub_right, inner_Vv_Vv, inner_Vv_Vv,
    inner_Vv_Vv, inner_Vv_Vv, ipz]
  push_cast
  ring

lemma t_pos : 0 < Real.arcsin (1 / 3) := Real.arcsin_pos.mpr (by norm_num)

lemma t_lt : Real.arcsin (1 / 3) < π / 2 := by
  have : Real.arcsin (1 / 3) < Real.arcsin 1 :=
    Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  simpa using this

lemma arccos_third : Real.arccos (1 / 3) = π / 2 - Real.arcsin (1 / 3) :=
  Real.arccos_eq_pi_div_two_sub_arcsin _

lemma arccos_neg_third : Real.arccos (-1 / 3) = π / 2 + Real.arcsin (1 / 3) := by
  have : (-1 / 3 : ℝ) = -(1 / 3) := by norm_num
  rw [this, Real.arccos_neg, arccos_third]; ring

lemma arccos_sqrt (c : ℝ) (hc : c < 0) (hc2 : c ^ 2 = 1 / 3) :
    Real.arccos c = 3 * π / 4 - Real.arcsin (1 / 3) / 2 := by
  set t := Real.arcsin (1 / 3) with ht
  have hy0 : π / 2 < 3 * π / 4 - t / 2 := by linarith [t_lt, Real.pi_pos]
  have hy1 : 3 * π / 4 - t / 2 < π := by linarith [t_pos, Real.pi_pos]
  have hcos_neg : cos (3 * π / 4 - t / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hy0 (by linarith)
  have hsin : sin t = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have h2 : cos (3 * π / 4 - t / 2) ^ 2 = 1 / 3 := by
    rw [Real.cos_sq]
    have : 2 * (3 * π / 4 - t / 2) = (π / 2 - t) + π := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two_sub, hsin]
    norm_num
  have heq : c = cos (3 * π / 4 - t / 2) := by
    have h3 : (c - cos (3 * π / 4 - t / 2)) * (c + cos (3 * π / 4 - t / 2)) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  rw [heq, Real.arccos_cos (by linarith) hy1.le]

lemma angle_eq (u v : E4) (p q r : ℝ) (hp : inner ℝ u u = p) (hq : inner ℝ v v = q)
    (hr : inner ℝ u v = r) :
    InnerProductGeometry.angle u v = Real.arccos (r / (√p * √q)) := by
  rw [InnerProductGeometry.angle, hr, norm_eq_sqrt_real_inner u, norm_eq_sqrt_real_inner v, hp, hq]

lemma cos_sq_eq (p q r : ℝ) (p0 : 0 < p) (q0 : 0 < q) :
    (r / (√p * √q)) ^ 2 = r ^ 2 / (p * q) := by
  rw [div_pow, mul_pow, Real.sq_sqrt p0.le, Real.sq_sqrt q0.le]

lemma abs_lt_of_sq (p q r : ℝ) (p0 : 0 < p) (q0 : 0 < q) (h : r ^ 2 < p * q) :
    |r| < √p * √q := by
  have : r ^ 2 < (√p * √q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt p0.le, Real.sq_sqrt q0.le]; exact h
  have h0 : 0 ≤ √p * √q := by positivity
  exact abs_lt_of_sq_lt_sq this h0

lemma ang0 (p q : ℝ) :
    Real.arccos (0 / (√p * √q)) = π / 2 := by
  simp

lemma ang1 (p q r : ℝ) (p0 : 0 < p) (q0 : 0 < q) (hr : r < 0) (h : 9 * r ^ 2 = p * q) :
    Real.arccos (r / (√p * √q)) = π / 2 + Real.arcsin (1 / 3) := by
  have hc : r / (√p * √q) = -1 / 3 := by
    have h2 := cos_sq_eq p q r p0 q0
    have hpq : 0 < p * q := mul_pos p0 q0
    have h3 : (r / (√p * √q)) ^ 2 = 1 / 9 := by
      rw [h2, div_eq_iff hpq.ne']; linarith
    have hneg : r / (√p * √q) < 0 := div_neg_of_neg_of_pos hr (by positivity)
    nlinarith
  rw [hc, arccos_neg_third]

lemma ang2 (p q r : ℝ) (p0 : 0 < p) (q0 : 0 < q) (hr : 0 < r) (h : 9 * r ^ 2 = p * q) :
    Real.arccos (r / (√p * √q)) = π / 2 - Real.arcsin (1 / 3) := by
  have hc : r / (√p * √q) = 1 / 3 := by
    have h2 := cos_sq_eq p q r p0 q0
    have hpq : 0 < p * q := mul_pos p0 q0
    have h3 : (r / (√p * √q)) ^ 2 = 1 / 9 := by
      rw [h2, div_eq_iff hpq.ne']; linarith
    have hpos : 0 < r / (√p * √q) := div_pos hr (by positivity)
    nlinarith
  rw [hc, arccos_third]

lemma ang3 (p q r : ℝ) (p0 : 0 < p) (q0 : 0 < q) (hr : r < 0) (h : 3 * r ^ 2 = p * q) :
    Real.arccos (r / (√p * √q)) = 3 * π / 4 - Real.arcsin (1 / 3) / 2 := by
  have h2 := cos_sq_eq p q r p0 q0
  have hpq : 0 < p * q := mul_pos p0 q0
  have h3 : (r / (√p * √q)) ^ 2 = 1 / 3 := by
    rw [h2, div_eq_iff hpq.ne']; linarith
  have hneg : r / (√p * √q) < 0 := div_neg_of_neg_of_pos hr (by positivity)
  exact arccos_sqrt _ hneg h3

lemma pair_real_gen (u v : E4) (p q r : ℝ) (hp : inner ℝ u u = p) (hq : inner ℝ v v = q)
    (hr : inner ℝ u v = r) (p0 : 0 < p) (q0 : 0 < q) (hlt : r ^ 2 < p * q) :
    (stdGaussian E4).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (π - Real.arccos (r / (√p * √q))) / (2 * π) := by
  have hu : u ≠ 0 := by
    rintro rfl; simp at hp; linarith
  have hv : v ≠ 0 := by
    rintro rfl; simp at hq; linarith
  have hab : |inner ℝ u v| < ‖u‖ * ‖v‖ := by
    rw [norm_eq_sqrt_real_inner u, norm_eq_sqrt_real_inner v, hp, hq, hr]
    exact abs_lt_of_sq p q r p0 q0 hlt
  have h := pair_prob u v hu hv hab
  rw [Measure.real, h, ENNReal.toReal_ofReal, angle_eq u v p q r hp hq hr]
  have hle := InnerProductGeometry.angle_le_pi u v
  have : 0 ≤ π - InnerProductGeometry.angle u v := by linarith
  positivity

noncomputable def thv (k : ℕ) : ℝ :=
  if k = 0 then π / 2 else if k = 1 then π / 2 + Real.arcsin (1 / 3)
  else if k = 2 then π / 2 - Real.arcsin (1 / 3) else 3 * π / 4 - Real.arcsin (1 / 3) / 2

lemma pair_core (u v : E4) (g n1 n2 : ℤ) (hup : inner ℝ u u = (n1 : ℝ) / 16)
    (hvq : inner ℝ v v = (n2 : ℝ) / 16) (huv : inner ℝ u v = (g : ℝ) / 16)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hk : keyz g n1 n2 ≤ 3) :
    (stdGaussian E4).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
      (π - thv (keyz g n1 n2)) / (2 * π) := by
  have hp : (0 : ℝ) < (n1 : ℝ) / 16 := by
    have : (0 : ℝ) < n1 := by exact_mod_cast hn1
    positivity
  have hq : (0 : ℝ) < (n2 : ℝ) / 16 := by
    have : (0 : ℝ) < n2 := by exact_mod_cast hn2
    positivity
  have hpq : (0 : ℝ) < (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := mul_pos hp hq
  have hbase : ((g : ℝ) / 16) ^ 2 < (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) →
      (stdGaussian E4).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x} =
        (π - Real.arccos (((g : ℝ) / 16) / (√((n1 : ℝ) / 16) * √((n2 : ℝ) / 16)))) / (2 * π) :=
    fun hlt => pair_real_gen u v _ _ _ hup hvq huv hp hq hlt
  by_cases h0 : g = 0
  · have hkey : keyz g n1 n2 = 0 := by simp [keyz, h0]
    rw [hkey]
    have hlt : ((g : ℝ) / 16) ^ 2 < (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := by
      rw [h0]; simpa using hpq
    rw [hbase hlt, h0]
    simp [thv]
  by_cases h1 : g * g * 9 = n1 * n2
  · have hr9 : 9 * ((g : ℝ) / 16) ^ 2 = (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := by
      have : (g : ℝ) * g * 9 = n1 * n2 := by exact_mod_cast h1
      nlinarith
    have hlt : ((g : ℝ) / 16) ^ 2 < (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := by
      have : 0 < ((g : ℝ) / 16) ^ 2 := by
        have : (g : ℝ) ≠ 0 := by exact_mod_cast h0
        positivity
      linarith
    by_cases hneg : g < 0
    · have hkey : keyz g n1 n2 = 1 := by simp [keyz, h0, h1, hneg]
      rw [hkey, hbase hlt, ang1 _ _ _ hp hq (by
        have : (g : ℝ) < 0 := by exact_mod_cast hneg
        linarith) hr9]
      simp [thv]
    · have hpos : 0 < g := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0)
      have hkey : keyz g n1 n2 = 2 := by simp [keyz, h0, h1, hneg]
      rw [hkey, hbase hlt, ang2 _ _ _ hp hq (by
        have : (0 : ℝ) < g := by exact_mod_cast hpos
        linarith) hr9]
      simp [thv]
  by_cases h3 : g < 0 ∧ g * g * 3 = n1 * n2
  · have hkey : keyz g n1 n2 = 3 := by simp [keyz, h0, h1, h3]
    have hr3 : 3 * ((g : ℝ) / 16) ^ 2 = (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := by
      have : (g : ℝ) * g * 3 = n1 * n2 := by exact_mod_cast h3.2
      nlinarith
    have hlt : ((g : ℝ) / 16) ^ 2 < (n1 : ℝ) / 16 * ((n2 : ℝ) / 16) := by
      have : 0 < ((g : ℝ) / 16) ^ 2 := by
        have : (g : ℝ) ≠ 0 := by exact_mod_cast h0
        positivity
      linarith
    have hgneg : (g : ℝ) / 16 < 0 := by
      have : (g : ℝ) < 0 := by exact_mod_cast h3.1
      linarith
    rw [hkey, hbase hlt, ang3 _ _ _ hp hq hgneg hr3]
    simp [thv]
  · exfalso
    have : keyz g n1 n2 = 4 := by simp [keyz, h0, h1, h3]
    omega

lemma inv_rk (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    σ⁻¹ i = rk (σ 0) (σ 1) (σ 2) (σ 3) i := by
  have key : ∀ j, σ j = i → σ⁻¹ i = j := fun j hj => by rw [← hj]; simp
  unfold rk
  split_ifs with h0 h1 h2
  · exact key 0 h0
  · exact key 1 h1
  · exact key 2 h2
  · have hj : σ (σ⁻¹ i) = i := by simp
    generalize σ⁻¹ i = j at hj ⊢
    fin_cases j <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_97875.main := by
  intro σ
  have hd01 : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
  have hd02 : σ 0 ≠ σ 2 := fun h => by simpa using σ.injective h
  have hd03 : σ 0 ≠ σ 3 := fun h => by simpa using σ.injective h
  have hd12 : σ 1 ≠ σ 2 := fun h => by simpa using σ.injective h
  have hd13 : σ 1 ≠ σ 3 := fun h => by simpa using σ.injective h
  have hd23 : σ 2 ≠ σ 3 := fun h => by simpa using σ.injective h
  have hasc : ∀ i, asc σ i ↔ ascR (σ 0) (σ 1) (σ 2) (σ 3) i := by
    intro i; simp only [asc, ascR, inv_rk]
  have hcard : (Finset.univ.filter (fun i => ascR (σ 0) (σ 1) (σ 2) (σ 3) i)).card =
      cnt (σ 0) (σ 1) (σ 2) (σ 3) := by
    simp only [Finset.card_filter, Fin.sum_univ_four, cnt]
  have hpos := cls_pos (σ 0) (σ 1) (σ 2) (σ 3) hd01 hd12 hd23
  have hev : {x : E4 | bridge x (σ 0) < bridge x (σ 1) ∧ bridge x (σ 1) < bridge x (σ 2) ∧
      bridge x (σ 2) < bridge x (σ 3)} =
      {x : E4 | 0 < inner ℝ (Ww (σ 0) (σ 1)) x ∧ 0 < inner ℝ (Ww (σ 1) (σ 2)) x ∧
        0 < inner ℝ (Ww (σ 2) (σ 3)) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, inner_Ww_x, sub_pos]
  have hne : ∀ a b : Fin 4, 0 < ipz a b a b → Ww a b ≠ 0 := by
    intro a b h hz
    have := inner_Ww_Ww a b a b
    rw [hz] at this
    simp at this
    have h' : (0 : ℝ) < ipz a b a b := by exact_mod_cast h
    linarith
  rw [hev, triple _ _ _ (hne _ _ hpos.1) (hne _ _ hpos.2.1) (hne _ _ hpos.2.2)]
  have p12 : kk12 (σ 0) (σ 1) (σ 2) (σ 3) ≤ 3 →
      (stdGaussian E4).real {x | 0 < inner ℝ (Ww (σ 0) (σ 1)) x ∧ 0 < inner ℝ (Ww (σ 1) (σ 2)) x} =
        (π - thv (kk12 (σ 0) (σ 1) (σ 2) (σ 3))) / (2 * π) := fun hk =>
    pair_core _ _ (ipz (σ 0) (σ 1) (σ 1) (σ 2)) (ipz (σ 0) (σ 1) (σ 0) (σ 1))
      (ipz (σ 1) (σ 2) (σ 1) (σ 2)) (inner_Ww_Ww _ _ _ _) (inner_Ww_Ww _ _ _ _)
      (inner_Ww_Ww _ _ _ _) hpos.1 hpos.2.1 hk
  have p13 : kk13 (σ 0) (σ 1) (σ 2) (σ 3) ≤ 3 →
      (stdGaussian E4).real {x | 0 < inner ℝ (Ww (σ 0) (σ 1)) x ∧ 0 < inner ℝ (Ww (σ 2) (σ 3)) x} =
        (π - thv (kk13 (σ 0) (σ 1) (σ 2) (σ 3))) / (2 * π) := fun hk =>
    pair_core _ _ (ipz (σ 0) (σ 1) (σ 2) (σ 3)) (ipz (σ 0) (σ 1) (σ 0) (σ 1))
      (ipz (σ 2) (σ 3) (σ 2) (σ 3)) (inner_Ww_Ww _ _ _ _) (inner_Ww_Ww _ _ _ _)
      (inner_Ww_Ww _ _ _ _) hpos.1 hpos.2.2 hk
  have p23 : kk23 (σ 0) (σ 1) (σ 2) (σ 3) ≤ 3 →
      (stdGaussian E4).real {x | 0 < inner ℝ (Ww (σ 1) (σ 2)) x ∧ 0 < inner ℝ (Ww (σ 2) (σ 3)) x} =
        (π - thv (kk23 (σ 0) (σ 1) (σ 2) (σ 3))) / (2 * π) := fun hk =>
    pair_core _ _ (ipz (σ 1) (σ 2) (σ 2) (σ 3)) (ipz (σ 1) (σ 2) (σ 1) (σ 2))
      (ipz (σ 2) (σ 3) (σ 2) (σ 3)) (inner_Ww_Ww _ _ _ _) (inner_Ww_Ww _ _ _ _)
      (inner_Ww_Ww _ _ _ _) hpos.2.1 hpos.2.2 hk
  have hpi : 0 < π := Real.pi_pos
  have ht := t_pos
  unfold prob
  simp only [hasc, hcard]
  by_cases hA : cnt (σ 0) (σ 1) (σ 2) (σ 3) = 1 ∨ cnt (σ 0) (σ 1) (σ 2) (σ 3) = 3
  · obtain ⟨k1, k2, k3⟩ := cls_A _ _ _ _ hd01 hd02 hd03 hd12 hd13 hd23 hA
    rw [if_pos hA, p12 (by omega), p13 (by omega), p23 (by omega), k1, k2, k3]
    simp only [thv]
    norm_num
    field_simp
    ring
  · rw [if_neg hA]
    by_cases hC : ∀ i : Fin 4, ascR (σ 0) (σ 1) (σ 2) (σ 3) i ↔ ¬ ascR (σ 0) (σ 1) (σ 2) (σ 3) (i + 1)
    · rw [if_pos hC]
      rcases cls_C _ _ _ _ hd01 hd02 hd03 hd12 hd13 hd23 hA hC with
        ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
      · rw [p12 (by omega), p13 (by omega), p23 (by omega), k1, k2, k3]
        simp only [thv]
        norm_num
        field_simp
        ring
    · rw [if_neg hC]
      rcases cls_B _ _ _ _ hd01 hd02 hd03 hd12 hd13 hd23 hA hC with
        ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
      · rw [p12 (by omega), p13 (by omega), p23 (by omega), k1, k2, k3]
        simp only [thv]
        norm_num
        field_simp
        ring
