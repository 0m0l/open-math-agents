import OMAStatements.S_mo_194664

open OMA.S_mo_194664
open Set Filter MeasureTheory FourierTransform TemperedDistribution
open scoped Topology Laplacian ContDiff SchwartzMap ENNReal LineDeriv Real

namespace OMA.P_mo_194664

/-! ### Discontinuous uniformly strongly elliptic viscosity -/

noncomputable def mu (s _r : ℝ) : ℝ :=
  if 0 < s then 2 else 1

lemma mu_bounds (s r : ℝ) : 1 ≤ mu s r ∧ mu s r ≤ 4 := by
  unfold mu
  split_ifs <;> norm_num

lemma mu_elliptic (s r : ℝ) (ξ η : Fin 2 → ℝ) :
    (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) ≤
      ∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor mu s r i j k l * ξ k * ξ l * η i * η j := by
  have hsum :
      (∑ i, ∑ j, ∑ k, ∑ l, viscosityTensor mu s r i j k l * ξ k * ξ l * η i * η j) =
        mu s r * ((ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2)) := by
    simp only [Fin.sum_univ_two, viscosityTensor]
    norm_num
    ring
  rw [hsum]
  have hmu : 1 ≤ mu s r := (mu_bounds s r).1
  have hnn : 0 ≤ (ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) := by positivity
  nlinarith

/-! ### Smooth compactly supported divergence-free initial data -/

noncomputable def bump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def psi (z : ℂ) : ℝ :=
  bump z * (-(z.re ^ 2 * z.im))

noncomputable def f0 (z : ℂ) : ℝ :=
  -axisD Complex.I psi z

noncomputable def g0 (z : ℂ) : ℝ :=
  axisD 1 psi z

lemma contDiff_psi : ContDiff ℝ ∞ psi := by
  unfold psi
  have hb : ContDiff ℝ ∞ (bump : ℂ → ℝ) := bump.contDiff
  have hp : ContDiff ℝ ∞ (fun z : ℂ => -(z.re ^ 2 * z.im)) := by
    have hre : ContDiff ℝ ∞ Complex.reCLM := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.imCLM := Complex.imCLM.contDiff
    exact ((hre.pow 2).mul him).neg
  exact hb.mul hp

lemma hasCompactSupport_psi : HasCompactSupport psi := by
  unfold psi
  exact bump.hasCompactSupport.mul_right

lemma contDiff_axisD {n : WithTop ℕ∞} {f : ℂ → ℝ} (hf : ContDiff ℝ (n + 1) f) (v : ℂ) :
    ContDiff ℝ n (axisD v f) := by
  unfold axisD
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right le_rfl)

lemma contDiff_f0 : ContDiff ℝ ∞ f0 := by
  unfold f0
  exact (contDiff_axisD contDiff_psi Complex.I).neg

lemma contDiff_g0 : ContDiff ℝ ∞ g0 := by
  unfold g0
  exact contDiff_axisD contDiff_psi 1

lemma hasCompactSupport_axisD {f : ℂ → ℝ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (axisD v f) :=
  HasCompactSupport.fderiv_apply (𝕜 := ℝ) hf v

lemma hasCompactSupport_f0 : HasCompactSupport f0 := by
  unfold f0
  exact (hasCompactSupport_axisD hasCompactSupport_psi Complex.I).neg

lemma hasCompactSupport_g0 : HasCompactSupport g0 := by
  unfold g0
  exact hasCompactSupport_axisD hasCompactSupport_psi 1

lemma bessel4_of_contDiff_compact {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcpt : HasCompactSupport f) :
    ∃ b : PlaneL2, Bessel4Representative f b := by
  have hcptC : HasCompactSupport (fun x : ℂ => (f x : ℂ)) :=
    hcpt.comp_left Complex.ofReal_zero
  have hfC : ContDiff ℝ ∞ (fun x : ℂ => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  let φ : 𝓢(ℂ, ℂ) := hcptC.toSchwartzMap hfC
  obtain ⟨b, hb⟩ := SchwartzMap.memSobolev (s := 4) (p := 2) φ
  refine ⟨b, φ.toLp 2 volume, ?_, ?_⟩
  · filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    simpa [φ] using hx
  · rw [Lp.toTemperedDistribution_toLp_eq]
    exact hb

lemma div_free_f0_g0 (x : ℂ) : axisD 1 f0 x + axisD Complex.I g0 x = 0 := by
  have hψ2 : ContDiff ℝ 2 psi := contDiff_psi.of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ : ContDiffAt ℝ 2 psi x := hψ2.contDiffAt
  have hsymm := hψ.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ psi) x :=
    (hψ2.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable one_ne_zero x
  have hfderiv : fderiv ℝ (fun z => fderiv ℝ psi z Complex.I) x 1 =
      fderiv ℝ (fderiv ℝ psi) x 1 Complex.I := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt.comp x hdiff.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L => L 1) hcomp.fderiv
  have hgderiv : fderiv ℝ (fun z => fderiv ℝ psi z 1) x Complex.I =
      fderiv ℝ (fderiv ℝ psi) x Complex.I 1 := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp x hdiff.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L => L Complex.I) hcomp.fderiv
  have hneg : axisD 1 f0 x = -fderiv ℝ (fun z => fderiv ℝ psi z Complex.I) x 1 := by
    unfold f0 axisD
    change fderiv ℝ (-(fun z => fderiv ℝ psi z Complex.I)) x 1 = _
    rw [fderiv_neg]
    simp
  have hg : axisD Complex.I g0 x = fderiv ℝ (fun z => fderiv ℝ psi z 1) x Complex.I := rfl
  rw [hneg, hg, hfderiv, hgderiv, hsymm.eq 1 Complex.I]
  ring

lemma f0_eventuallyEq_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f0 =ᶠ[𝓝 z] (fun w : ℂ => w.re ^ 2) := by
  have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  filter_upwards [hmem] with w hw
  have hpsi_ev : psi =ᶠ[𝓝 w] (fun u : ℂ => -(u.re ^ 2 * u.im)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
    have hb : bump u = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
    simp [psi, hb]
  have hd : fderiv ℝ psi w = fderiv ℝ (fun u : ℂ => -(u.re ^ 2 * u.im)) w :=
    hpsi_ev.fderiv_eq
  have hre : HasFDerivAt (fun u : ℂ => u.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun u : ℂ => u.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hsq : HasFDerivAt (fun u : ℂ => u.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
    simpa [mul_comm, pow_one] using hre.pow 2
  have hderiv_poly := (hsq.mul him).neg
  have hfd : fderiv ℝ (fun u : ℂ => -(u.re ^ 2 * u.im)) w =
      -(w.re ^ 2 • Complex.imCLM + w.im • (2 * w.re) • Complex.reCLM) :=
    hderiv_poly.fderiv
  unfold f0 axisD
  rw [hd, hfd]
  simp

lemma axisD_one_f0_on_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    axisD 1 f0 z = 2 * z.re := by
  have hev := f0_eventuallyEq_ball hz
  have hsq : HasFDerivAt (fun u : ℂ => u.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [mul_comm, pow_one] using Complex.reCLM.hasFDerivAt.pow 2
  unfold axisD
  rw [hev.fderiv_eq, hsq.fderiv]
  simp

lemma axisD_I_f0_on_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    axisD Complex.I f0 z = 0 := by
  have hev := f0_eventuallyEq_ball hz
  have hsq : HasFDerivAt (fun u : ℂ => u.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [mul_comm, pow_one] using Complex.reCLM.hasFDerivAt.pow 2
  unfold axisD
  rw [hev.fderiv_eq, hsq.fderiv]
  simp

/-! ### Integration by parts on ℂ for C² functions against C_c^∞ test functions -/

lemma hasDerivAt_comp_re {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (y x : ℝ) :
    HasDerivAt (fun s : ℝ => f (Complex.equivRealProdCLM.symm (s, y)))
      (axisD 1 f (Complex.equivRealProdCLM.symm (x, y))) x := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.equivRealProdCLM.symm (s, y)) 1 x := by
    have hpair : HasDerivAt (fun s : ℝ => (s, y)) (1, (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hclm := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x hpair
    change HasDerivAt (fun s => Complex.equivRealProdCLM.symm (s, y))
      (Complex.equivRealProdCLM.symm (1, (0 : ℝ))) x at hclm
    have hval : Complex.equivRealProdCLM.symm (1, (0 : ℝ)) = 1 := by
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [hval] at hclm
    exact hclm
  have h2 : HasFDerivAt f (fderiv ℝ f (Complex.equivRealProdCLM.symm (x, y)))
      (Complex.equivRealProdCLM.symm (x, y)) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  exact h2.comp_hasDerivAt x h1

lemma hasDerivAt_comp_im {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => f (Complex.equivRealProdCLM.symm (x, s)))
      (axisD Complex.I f (Complex.equivRealProdCLM.symm (x, y))) y := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.equivRealProdCLM.symm (x, s)) Complex.I y := by
    have hpair : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hclm := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y hpair
    change HasDerivAt (fun s => Complex.equivRealProdCLM.symm (x, s))
      (Complex.equivRealProdCLM.symm ((0 : ℝ), 1)) y at hclm
    have hval : Complex.equivRealProdCLM.symm ((0 : ℝ), 1) = Complex.I := by
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [hval] at hclm
    exact hclm
  have h2 : HasFDerivAt f (fderiv ℝ f (Complex.equivRealProdCLM.symm (x, y)))
      (Complex.equivRealProdCLM.symm (x, y)) :=
    (hf.differentiable one_ne_zero _).hasFDerivAt
  exact h2.comp_hasDerivAt y h1

lemma hasCompactSupport_slice_re {g : ℂ → ℝ} (hg : HasCompactSupport g) (y : ℝ) :
    HasCompactSupport (fun s : ℝ => g (Complex.equivRealProdCLM.symm (s, y))) := by
  have hiso : Isometry (fun s : ℝ => Complex.equivRealProdCLM.symm (s, y)) := by
    intro s₁ s₂
    have h1 : Complex.equivRealProdCLM.symm (s₁, y) - Complex.equivRealProdCLM.symm (s₂, y) =
        ((s₁ - s₂ : ℝ) : ℂ) := by
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, h1, Complex.norm_real, Real.norm_eq_abs]
  exact hg.comp_isClosedEmbedding hiso.isClosedEmbedding

lemma hasCompactSupport_slice_im {g : ℂ → ℝ} (hg : HasCompactSupport g) (x : ℝ) :
    HasCompactSupport (fun s : ℝ => g (Complex.equivRealProdCLM.symm (x, s))) := by
  have hiso : Isometry (fun s : ℝ => Complex.equivRealProdCLM.symm (x, s)) := by
    intro s₁ s₂
    have h1 : Complex.equivRealProdCLM.symm (x, s₁) - Complex.equivRealProdCLM.symm (x, s₂) =
        ((s₁ - s₂ : ℝ) : ℂ) * Complex.I := by
      simp [Complex.equivRealProdCLM_symm_apply]
      ring
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, h1, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  exact hg.comp_isClosedEmbedding hiso.isClosedEmbedding

lemma integral_axisD_one_eq_neg {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (hgcpt : HasCompactSupport g) :
    ∫ z : ℂ, g z * axisD 1 f z = - ∫ z : ℂ, axisD 1 g z * f z := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hLHS : (∫ z : ℂ, g z * axisD 1 f z) =
      ∫ p : ℝ × ℝ, g (Complex.equivRealProdCLM.symm p) *
        axisD 1 f (Complex.equivRealProdCLM.symm p) := by
    rw [← hmp.integral_comp']
    rfl
  have hRHS : (∫ z : ℂ, axisD 1 g z * f z) =
      ∫ p : ℝ × ℝ, axisD 1 g (Complex.equivRealProdCLM.symm p) *
        f (Complex.equivRealProdCLM.symm p) := by
    rw [← hmp.integral_comp']
    rfl
  rw [hLHS, hRHS]
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hint1 : Integrable (fun p : ℝ × ℝ =>
      g (Complex.equivRealProdCLM.symm p) * axisD 1 f (Complex.equivRealProdCLM.symm p))
      (volume.prod volume) := by
    have hcont : Continuous (fun z : ℂ => g z * axisD 1 f z) :=
      hg.continuous.mul (contDiff_axisD (n := 0) hf 1).continuous
    have hcpt : HasCompactSupport (fun z : ℂ => g z * axisD 1 f z) := hgcpt.mul_right
    have h1 : Integrable (fun z : ℂ => g z * axisD 1 f z) volume :=
      hcont.integrable_of_hasCompactSupport hcpt
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      axisD 1 g (Complex.equivRealProdCLM.symm p) * f (Complex.equivRealProdCLM.symm p))
      (volume.prod volume) := by
    have hcont : Continuous (fun z : ℂ => axisD 1 g z * f z) :=
      (contDiff_axisD (n := 0) hg1 1).continuous.mul hf.continuous
    have hcpt : HasCompactSupport (fun z : ℂ => axisD 1 g z * f z) :=
      (hasCompactSupport_axisD hgcpt 1).mul_right
    have h1 : Integrable (fun z : ℂ => axisD 1 g z * f z) volume :=
      hcont.integrable_of_hasCompactSupport hcpt
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint1,
    MeasureTheory.integral_prod_symm _ hint2, ← integral_neg]
  congr 1
  ext y
  have hslice_g : HasCompactSupport (fun s : ℝ => g (Complex.equivRealProdCLM.symm (s, y))) :=
    hasCompactSupport_slice_re hgcpt y
  have hslice_dg : HasCompactSupport
      (fun s : ℝ => axisD 1 g (Complex.equivRealProdCLM.symm (s, y))) :=
    hasCompactSupport_slice_re (hasCompactSupport_axisD hgcpt 1) y
  have hcont_embed : Continuous (fun s : ℝ => Complex.equivRealProdCLM.symm (s, y)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have h1 : Integrable (fun s : ℝ =>
      g (Complex.equivRealProdCLM.symm (s, y)) *
        axisD 1 f (Complex.equivRealProdCLM.symm (s, y))) :=
    ((hg.continuous.comp hcont_embed).mul
      ((contDiff_axisD (n := 0) hf 1).continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_g.mul_right
  have h2 : Integrable (fun s : ℝ =>
      axisD 1 g (Complex.equivRealProdCLM.symm (s, y)) *
        f (Complex.equivRealProdCLM.symm (s, y))) :=
    (((contDiff_axisD (n := 0) hg1 1).continuous.comp hcont_embed).mul
      (hf.continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_dg.mul_right
  have h3 : Integrable (fun s : ℝ =>
      g (Complex.equivRealProdCLM.symm (s, y)) *
        f (Complex.equivRealProdCLM.symm (s, y))) :=
    ((hg.continuous.comp hcont_embed).mul
      (hf.continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_g.mul_right
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => hasDerivAt_comp_re hg1 y s)
    (fun s _ => hasDerivAt_comp_re hf y s)
    h1 h2 h3

lemma integral_axisD_I_eq_neg {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ ∞ g) (hgcpt : HasCompactSupport g) :
    ∫ z : ℂ, g z * axisD Complex.I f z = - ∫ z : ℂ, axisD Complex.I g z * f z := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hLHS : (∫ z : ℂ, g z * axisD Complex.I f z) =
      ∫ p : ℝ × ℝ, g (Complex.equivRealProdCLM.symm p) *
        axisD Complex.I f (Complex.equivRealProdCLM.symm p) := by
    rw [← hmp.integral_comp']
    rfl
  have hRHS : (∫ z : ℂ, axisD Complex.I g z * f z) =
      ∫ p : ℝ × ℝ, axisD Complex.I g (Complex.equivRealProdCLM.symm p) *
        f (Complex.equivRealProdCLM.symm p) := by
    rw [← hmp.integral_comp']
    rfl
  rw [hLHS, hRHS]
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hint1 : Integrable (fun p : ℝ × ℝ =>
      g (Complex.equivRealProdCLM.symm p) * axisD Complex.I f (Complex.equivRealProdCLM.symm p))
      (volume.prod volume) := by
    have hcont : Continuous (fun z : ℂ => g z * axisD Complex.I f z) :=
      hg.continuous.mul (contDiff_axisD (n := 0) hf Complex.I).continuous
    have hcpt : HasCompactSupport (fun z : ℂ => g z * axisD Complex.I f z) := hgcpt.mul_right
    have h1 : Integrable (fun z : ℂ => g z * axisD Complex.I f z) volume :=
      hcont.integrable_of_hasCompactSupport hcpt
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      axisD Complex.I g (Complex.equivRealProdCLM.symm p) * f (Complex.equivRealProdCLM.symm p))
      (volume.prod volume) := by
    have hcont : Continuous (fun z : ℂ => axisD Complex.I g z * f z) :=
      (contDiff_axisD (n := 0) hg1 Complex.I).continuous.mul hf.continuous
    have hcpt : HasCompactSupport (fun z : ℂ => axisD Complex.I g z * f z) :=
      (hasCompactSupport_axisD hgcpt Complex.I).mul_right
    have h1 : Integrable (fun z : ℂ => axisD Complex.I g z * f z) volume :=
      hcont.integrable_of_hasCompactSupport hcpt
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h1
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint1,
    MeasureTheory.integral_prod _ hint2, ← integral_neg]
  congr 1
  ext x
  have hslice_g : HasCompactSupport (fun s : ℝ => g (Complex.equivRealProdCLM.symm (x, s))) :=
    hasCompactSupport_slice_im hgcpt x
  have hslice_dg : HasCompactSupport
      (fun s : ℝ => axisD Complex.I g (Complex.equivRealProdCLM.symm (x, s))) :=
    hasCompactSupport_slice_im (hasCompactSupport_axisD hgcpt Complex.I) x
  have hcont_embed : Continuous (fun s : ℝ => Complex.equivRealProdCLM.symm (x, s)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : Integrable (fun s : ℝ =>
      g (Complex.equivRealProdCLM.symm (x, s)) *
        axisD Complex.I f (Complex.equivRealProdCLM.symm (x, s))) :=
    ((hg.continuous.comp hcont_embed).mul
      ((contDiff_axisD (n := 0) hf Complex.I).continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_g.mul_right
  have h2 : Integrable (fun s : ℝ =>
      axisD Complex.I g (Complex.equivRealProdCLM.symm (x, s)) *
        f (Complex.equivRealProdCLM.symm (x, s))) :=
    (((contDiff_axisD (n := 0) hg1 Complex.I).continuous.comp hcont_embed).mul
      (hf.continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_dg.mul_right
  have h3 : Integrable (fun s : ℝ =>
      g (Complex.equivRealProdCLM.symm (x, s)) *
        f (Complex.equivRealProdCLM.symm (x, s))) :=
    ((hg.continuous.comp hcont_embed).mul
      (hf.continuous.comp hcont_embed)).integrable_of_hasCompactSupport
      hslice_g.mul_right
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => hasDerivAt_comp_im hg1 x s)
    (fun s _ => hasDerivAt_comp_im hf x s)
    h1 h2 h3

lemma laplacian_eq_axisD_sum {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    Δ f z = axisD 1 (axisD 1 f) z + axisD Complex.I (axisD Complex.I f) z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  have hstep : ∀ v : ℂ, iteratedFDeriv ℝ 2 f z ![v, v] = axisD v (axisD v f) z := by
    intro v
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable one_ne_zero z
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hdiff.hasFDerivAt
    have h1 : axisD v (axisD v f) z = fderiv ℝ (fderiv ℝ f) z v v := by
      unfold axisD
      simpa [Function.comp_def] using congrArg (fun L => L v) hcomp.fderiv
    rw [h1, iteratedFDeriv_succ_eq_comp_right]
    simp [Function.comp_def, iteratedFDeriv_one_apply, Fin.init]
  rw [hstep 1, hstep Complex.I]

lemma laplacian_f0_on_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Δ f0 z = 2 := by
  rw [laplacian_eq_axisD_sum (contDiff_f0.of_le (WithTop.coe_le_coe.mpr le_top)) z]
  have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have h1_ev : axisD 1 f0 =ᶠ[𝓝 z] (fun w : ℂ => 2 * w.re) := by
    filter_upwards [hmem] with w hw
    exact axisD_one_f0_on_ball hw
  have hI_ev : axisD Complex.I f0 =ᶠ[𝓝 z] (fun _ : ℂ => (0 : ℝ)) := by
    filter_upwards [hmem] with w hw
    exact axisD_I_f0_on_ball hw
  have hd1 : axisD 1 (axisD 1 f0) z = 2 := by
    have hder : HasFDerivAt (fun w : ℂ => 2 * w.re) ((2 : ℝ) • Complex.reCLM) z :=
      Complex.reCLM.hasFDerivAt.const_mul 2
    change fderiv ℝ (axisD 1 f0) z 1 = 2
    rw [h1_ev.fderiv_eq, hder.fderiv]
    simp
  have hdI : axisD Complex.I (axisD Complex.I f0) z = 0 := by
    change fderiv ℝ (axisD Complex.I f0) z Complex.I = 0
    rw [hI_ev.fderiv_eq, fderiv_const_apply]
    simp
  rw [hd1, hdI, add_zero]

lemma continuous_laplacian_of_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  have h1 : Δ f = fun z => axisD 1 (axisD 1 f) z + axisD Complex.I (axisD Complex.I f) z :=
    funext (laplacian_eq_axisD_sum hf)
  rw [h1]
  have h11 : ContDiff ℝ 0 (axisD 1 (axisD 1 f)) :=
    contDiff_axisD (n := 0) (contDiff_axisD (n := 1) hf 1) 1
  have h22 : ContDiff ℝ 0 (axisD Complex.I (axisD Complex.I f)) :=
    contDiff_axisD (n := 0) (contDiff_axisD (n := 1) hf Complex.I) Complex.I
  exact h11.continuous.add h22.continuous

lemma integral_laplacian_eq {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ ∞ g) (hgcpt : HasCompactSupport g) :
    ∫ z : ℂ, g z * Δ f z = ∫ z : ℂ, Δ g z * f z := by
  have hf1 : ContDiff ℝ 1 (axisD 1 f) := contDiff_axisD (n := 1) hf 1
  have hfI : ContDiff ℝ 1 (axisD Complex.I f) := contDiff_axisD (n := 1) hf Complex.I
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hL : (fun z => g z * Δ f z) =
      fun z => g z * axisD 1 (axisD 1 f) z + g z * axisD Complex.I (axisD Complex.I f) z := by
    ext z
    rw [laplacian_eq_axisD_sum hf z, mul_add]
  have hR : (fun z => Δ g z * f z) =
      fun z => axisD 1 (axisD 1 g) z * f z + axisD Complex.I (axisD Complex.I g) z * f z := by
    ext z
    rw [laplacian_eq_axisD_sum hg2 z, add_mul]
  rw [hL, hR]
  have hintL1 : Integrable (fun z => g z * axisD 1 (axisD 1 f) z) :=
    (hg.continuous.mul (contDiff_axisD (n := 0) hf1 1).continuous).integrable_of_hasCompactSupport
      hgcpt.mul_right
  have hintL2 : Integrable (fun z => g z * axisD Complex.I (axisD Complex.I f) z) :=
    (hg.continuous.mul (contDiff_axisD (n := 0) hfI Complex.I).continuous).integrable_of_hasCompactSupport
      hgcpt.mul_right
  have hintR1 : Integrable (fun z => axisD 1 (axisD 1 g) z * f z) :=
    ((contDiff_axisD (n := 0) (contDiff_axisD (n := 1) hg2 1) 1).continuous.mul
      hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_axisD (hasCompactSupport_axisD hgcpt 1) 1).mul_right
  have hintR2 : Integrable (fun z => axisD Complex.I (axisD Complex.I g) z * f z) :=
    ((contDiff_axisD (n := 0) (contDiff_axisD (n := 1) hg2 Complex.I) Complex.I).continuous.mul
      hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_axisD (hasCompactSupport_axisD hgcpt Complex.I) Complex.I).mul_right
  rw [integral_add hintL1 hintL2, integral_add hintR1 hintR2]
  have hterm1 : ∫ z, g z * axisD 1 (axisD 1 f) z = ∫ z, axisD 1 (axisD 1 g) z * f z := by
    rw [integral_axisD_one_eq_neg hf1 hg hgcpt,
      integral_axisD_one_eq_neg (hf.of_le (by simp)) (contDiff_axisD hg 1)
        (hasCompactSupport_axisD hgcpt 1),
      neg_neg]
  have hterm2 : ∫ z, g z * axisD Complex.I (axisD Complex.I f) z =
      ∫ z, axisD Complex.I (axisD Complex.I g) z * f z := by
    rw [integral_axisD_I_eq_neg hfI hg hgcpt,
      integral_axisD_I_eq_neg (hf.of_le (by simp)) (contDiff_axisD hg Complex.I)
        (hasCompactSupport_axisD hgcpt Complex.I),
      neg_neg]
  rw [hterm1, hterm2]

/-! ### Sobolev embedding H⁴(ℂ) → C²(ℂ) via L¹ inverse Fourier transform -/

noncomputable def m1 (ξ : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I) * (inner ℝ ξ (1 : ℂ) : ℂ) *
    (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)

noncomputable def m2 (ξ : ℂ) : ℂ :=
  (-(2 * Real.pi) ^ 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
    (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)

lemma hasTemperateGrowth_m1 : m1.HasTemperateGrowth := by
  unfold m1
  fun_prop

lemma hasTemperateGrowth_m2 : m2.HasTemperateGrowth := by
  unfold m2
  fun_prop

lemma memLp_rpow_neg_one : MemLp (fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) 2 (volume : Measure ℂ) := by
  have hs : Module.finrank ℝ ℂ < 2 * (2 : ℝ) := by
    simp [Complex.finrank_real_complex]
  have hmem : MemLp (fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2)) 2 (volume : Measure ℂ) := by
    constructor
    · have htg : (fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2)).HasTemperateGrowth := by fun_prop
      exact htg.1.continuous.aestronglyMeasurable
    · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have hpw : ∀ a : ℂ, ‖(1 + ‖a‖ ^ 2) ^ (-(2 : ℝ) / 2)‖ₑ ^ (2 : ℝ) =
          ‖(1 + ‖a‖ ^ 2) ^ (-(2 : ℝ))‖ₑ := by
        intro a
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← enorm_pow]
        congr 1
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1
        ring
      suffices h : ∫⁻ a : ℂ, ENNReal.ofReal ‖(1 + ‖a‖ ^ 2) ^ (-(2 : ℝ))‖ < ⊤ by
        simp_rw [ofReal_norm] at h
        refine lt_of_eq_of_lt ?_ h
        congr 1
        ext a
        simpa using hpw a
      apply ((integrable_rpow_neg_one_add_norm_sq hs).congr _).lintegral_lt_top
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_eq_self.mpr (by positivity)]
      congr 1
      ring
  convert hmem using 1
  ext ξ
  norm_num

lemma memLp_m1 : MemLp m1 2 (volume : Measure ℂ) := by
  refine (memLp_rpow_neg_one.const_mul (2 * Real.pi)).mono'
    hasTemperateGrowth_m1.1.continuous.aestronglyMeasurable ?_
  filter_upwards with ξ
  unfold m1
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hnorm_in : ‖(inner ℝ ξ (1 : ℂ) : ℂ)‖ ≤ ‖ξ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa using abs_real_inner_le_norm ξ (1 : ℂ)
  have h1 : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by
    nlinarith [norm_nonneg ξ]
  have hpow : (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hpow_le : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
    rw [hpow, sq, ← mul_assoc]
    have hle : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hpos]
      simpa using h1
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by positivity
    nlinarith
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc
    ‖(2 * Real.pi * Complex.I) * (inner ℝ ξ (1 : ℂ) : ℂ) *
        (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)‖
      = (2 * Real.pi) * ‖(inner ℝ ξ (1 : ℂ) : ℂ)‖ * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) := by
          simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_of_nonneg hpi, abs_of_nonneg (show 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) by positivity)]
          ring_nf
          simp only [abs_of_nonneg Real.pi_nonneg, Complex.norm_ofNat]
          ring
    _ ≤ (2 * Real.pi) * ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) := by
          gcongr
    _ = (2 * Real.pi) * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ)) := by ring
    _ ≤ (2 * Real.pi) * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by gcongr

lemma memLp_m2 : MemLp m2 2 (volume : Measure ℂ) := by
  refine (memLp_rpow_neg_one.const_mul ((2 * Real.pi) ^ 2)).mono'
    hasTemperateGrowth_m2.1.continuous.aestronglyMeasurable ?_
  filter_upwards with ξ
  unfold m2
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpow : (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hpow_le : ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by
    rw [hpow, pow_two ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)), ← mul_assoc]
    have hle : ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, mul_inv_le_iff₀ hpos]
      linarith
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by positivity
    nlinarith
  have hpi : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  calc
    ‖(-(2 * Real.pi) ^ 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)‖
      = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ)) := by
          simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 2 by positivity),
            abs_of_nonneg (show 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) by positivity)]
          rw [abs_of_nonneg Real.pi_nonneg]
          norm_num
          ring
    _ ≤ (2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) := by gcongr

lemma fourierInv_L1_pairing (v : Lp ℂ 1 (volume : Measure ℂ)) (φ : 𝓢(ℂ, ℂ)) :
    (𝓕⁻ (v : 𝓢'(ℂ, ℂ))) φ = ∫ x : ℂ, φ x * 𝓕⁻ (v : ℂ → ℂ) x := by
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have hv : Integrable (v : ℂ → ℂ) volume := L1.integrable_coeFn v
  have hφ : Integrable (φ : ℂ → ℂ) volume := φ.integrable
  have hL : Continuous (fun p : ℂ × ℂ => (-(innerₗ ℂ)) p.1 p.2) :=
    ((innerSL ℝ).continuous₂).neg
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ ℂ)) (μ := volume) (ν := volume)
    Real.continuous_fourierChar hL hφ hv
  have hflip : ∀ w : ℂ,
      VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ ℂ)).flip (v : ℂ → ℂ) w =
        𝓕⁻ (v : ℂ → ℂ) w := by
    intro w
    simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, LinearMap.neg_apply,
      innerₗ_apply_apply, neg_neg, Real.fourierInv_eq, real_inner_comm]
  have hleft : ∀ ξ : ℂ,
      VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ ℂ)) (φ : ℂ → ℂ) ξ =
        (𝓕⁻ φ) ξ := by
    intro ξ
    simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply,
      neg_neg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp_rw [hleft, hflip, smul_eq_mul] at hswap
  simpa [smul_eq_mul] using hswap

lemma continuous_fourierInv_L1 (v : Lp ℂ 1 (volume : Measure ℂ)) :
    Continuous (𝓕⁻ (v : ℂ → ℂ)) := by
  have hv : Integrable (v : ℂ → ℂ) volume := L1.integrable_coeFn v
  have hcont : Continuous (𝓕 (v : ℂ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hv
  have heq : 𝓕⁻ (v : ℂ → ℂ) = fun w => 𝓕 (v : ℂ → ℂ) (-w) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [heq]
  exact hcont.comp continuous_neg

lemma axisD_one_eq_fourierInv {f : ℂ → ℝ} {b : PlaneL2}
    (hf : ContDiff ℝ 2 f) (hb : Bessel4Representative f b) (x : ℂ) :
    (axisD 1 f x : ℂ) = 𝓕⁻ ((memLp_m1.toLp m1 • 𝓕 b : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x := by
  obtain ⟨raw, hraw_ae, hraw_b⟩ := hb
  set v : Lp ℂ 1 (volume : Measure ℂ) := memLp_m1.toLp m1 • 𝓕 b
  have hdist : ∂_{(1 : ℂ)} (raw : 𝓢'(ℂ, ℂ)) = 𝓕⁻ (v : 𝓢'(ℂ, ℂ)) := by
    have hraw_eq : (raw : 𝓢'(ℂ, ℂ)) = besselPotential ℂ ℂ (-4) (b : 𝓢'(ℂ, ℂ)) :=
      ((besselPotential_neg_apply_eq_iff 4 (b : 𝓢'(ℂ, ℂ)) (raw : 𝓢'(ℂ, ℂ))).2 hraw_b).symm
    have hFraw : 𝓕 (raw : 𝓢'(ℂ, ℂ)) =
        smulLeftCLM ℂ (fun ξ : ℂ => (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ))
          ((𝓕 b : PlaneL2) : 𝓢'(ℂ, ℂ)) := by
      rw [hraw_eq, fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq]
      congr 1
      ext ξ
      norm_num
    have hFderiv : 𝓕 (∂_{(1 : ℂ)} (raw : 𝓢'(ℂ, ℂ))) = (v : 𝓢'(ℂ, ℂ)) := by
      rw [fourier_lineDerivOp_eq, hFraw,
        smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
        ← ContinuousLinearMap.smul_apply, ← smulLeftCLM_smul (by fun_prop)]
      have hfun : (2 * Real.pi * Complex.I) •
          ((fun ξ : ℂ => (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)) *
            (fun ξ : ℂ => (inner ℝ ξ (1 : ℂ) : ℂ))) = m1 := by
        ext ξ
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, m1]
        ring
      rw [hfun]
      exact (MeasureTheory.Lp.toTemperedDistribution_smul_eq hasTemperateGrowth_m1 memLp_m1 (𝓕 b)).symm
    rw [← TemperedDistribution.instFourierPair.fourierInv_fourier_eq (∂_{(1 : ℂ)} (raw : 𝓢'(ℂ, ℂ))),
      hFderiv]
  have hzero : ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ z : ℂ, g z • ((axisD 1 f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) = 0 := by
    intro g hg hgcpt
    have hcptC : HasCompactSupport (fun z : ℂ => (g z : ℂ)) :=
      hgcpt.comp_left Complex.ofReal_zero
    have hgC : ContDiff ℝ ∞ (fun z : ℂ => (g z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    let φ : 𝓢(ℂ, ℂ) := hcptC.toSchwartzMap hgC
    have heval := congrArg (fun T : 𝓢'(ℂ, ℂ) => T φ) hdist
    have hLHS : (∂_{(1 : ℂ)} (raw : 𝓢'(ℂ, ℂ))) φ = ∫ z : ℂ, (g z : ℂ) * (axisD 1 f z : ℂ) := by
      rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply]
      have hderiv_φ : ∀ z : ℂ, (-∂_{(1 : ℂ)} φ) z = -((axisD 1 g z : ℂ)) := by
        intro z
        have hcoe : (φ : ℂ → ℂ) = Complex.ofRealCLM ∘ g := rfl
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z ((hg.differentiable (by simp) z).hasFDerivAt)
        have hfd : fderiv ℝ (φ : ℂ → ℂ) z = Complex.ofRealCLM.comp (fderiv ℝ g z) := by
          rw [hcoe, hcomp.fderiv]
        simp only [SchwartzMap.neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd,
          ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, axisD]
      have h1 : (∫ z : ℂ, (-∂_{(1 : ℂ)} φ) z • raw z) =
          -(((∫ z : ℂ, axisD 1 g z * f z : ℝ) : ℂ)) := by
        calc
          (∫ z : ℂ, (-∂_{(1 : ℂ)} φ) z • raw z)
            = ∫ z : ℂ, -((axisD 1 g z * f z : ℝ) : ℂ) := by
                apply integral_congr_ae
                filter_upwards [hraw_ae] with z hz
                rw [hderiv_φ z, hz]
                simp [smul_eq_mul]
          _ = -∫ z : ℂ, ((axisD 1 g z * f z : ℝ) : ℂ) := integral_neg _
          _ = -(((∫ z : ℂ, axisD 1 g z * f z : ℝ) : ℂ)) := by
                congr 1
                exact integral_ofReal
      rw [h1]
      have hibp := integral_axisD_one_eq_neg (hf.of_le (by simp)) hg hgcpt
      have h2 : (∫ z : ℂ, (g z : ℂ) * (axisD 1 f z : ℂ)) =
          ((∫ z : ℂ, g z * axisD 1 f z : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul]
        exact integral_ofReal
      rw [h2, hibp, Complex.ofReal_neg]
    have hRHS : (𝓕⁻ (v : 𝓢'(ℂ, ℂ))) φ = ∫ z : ℂ, (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      rw [fourierInv_L1_pairing]
      rfl
    have heq : (∫ z : ℂ, (g z : ℂ) * (axisD 1 f z : ℂ)) =
        ∫ z : ℂ, (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      rw [← hLHS, ← hRHS, heval]
    have hint1 : Integrable (fun z : ℂ => (g z : ℂ) * (axisD 1 f z : ℂ)) := by
      have hcont : Continuous (fun z : ℂ => (g z : ℂ) * (axisD 1 f z : ℂ)) :=
        hgC.continuous.mul (Complex.continuous_ofReal.comp (contDiff_axisD (n := 1) hf 1).continuous)
      exact hcont.integrable_of_hasCompactSupport hcptC.mul_right
    have hint2 : Integrable (fun z : ℂ => (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z) := by
      have hcont : Continuous (fun z : ℂ => (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z) :=
        hgC.continuous.mul (continuous_fourierInv_L1 v)
      exact hcont.integrable_of_hasCompactSupport hcptC.mul_right
    have hsub : (fun z : ℂ => g z • ((axisD 1 f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z)) =
        fun z : ℂ => (g z : ℂ) * (axisD 1 f z : ℂ) - (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      ext z
      simp [Complex.real_smul, mul_sub]
    rw [hsub, integral_sub hint1 hint2, heq, sub_self]
  have hcont_diff : Continuous (fun z : ℂ => (axisD 1 f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) :=
    (Complex.continuous_ofReal.comp (contDiff_axisD (n := 1) hf 1).continuous).sub
      (continuous_fourierInv_L1 v)
  have hae : (fun z : ℂ => (axisD 1 f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont_diff.locallyIntegrable hzero
  have hall : (fun z : ℂ => (axisD 1 f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) = 0 :=
    (hcont_diff.ae_eq_iff_eq volume continuous_const).mp hae
  exact sub_eq_zero.mp (congrFun hall x)

lemma laplacian_eq_fourierInv {f : ℂ → ℝ} {b : PlaneL2}
    (hf : ContDiff ℝ 2 f) (hb : Bessel4Representative f b) (x : ℂ) :
    (Δ f x : ℂ) = 𝓕⁻ ((memLp_m2.toLp m2 • 𝓕 b : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x := by
  obtain ⟨raw, hraw_ae, hraw_b⟩ := hb
  set v : Lp ℂ 1 (volume : Measure ℂ) := memLp_m2.toLp m2 • 𝓕 b
  have hdist : Δ (raw : 𝓢'(ℂ, ℂ)) = 𝓕⁻ (v : 𝓢'(ℂ, ℂ)) := by
    have hraw_eq : (raw : 𝓢'(ℂ, ℂ)) = besselPotential ℂ ℂ (-4) (b : 𝓢'(ℂ, ℂ)) :=
      ((besselPotential_neg_apply_eq_iff 4 (b : 𝓢'(ℂ, ℂ)) (raw : 𝓢'(ℂ, ℂ))).2 hraw_b).symm
    have hFraw : 𝓕 (raw : 𝓢'(ℂ, ℂ)) =
        smulLeftCLM ℂ (fun ξ : ℂ => (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ))
          ((𝓕 b : PlaneL2) : 𝓢'(ℂ, ℂ)) := by
      rw [hraw_eq, fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        Lp.fourier_toTemperedDistribution_eq]
      congr 1
      ext ξ
      norm_num
    have hFlap : 𝓕 (Δ (raw : 𝓢'(ℂ, ℂ))) = (v : 𝓢'(ℂ, ℂ)) := by
      rw [laplacian_eq_fourierMultiplierCLM, ← Complex.coe_smul (-(2 * Real.pi) ^ 2),
        fourier_smul, fourierMultiplierCLM_apply, fourier_fourierInv_eq, hFraw,
        smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
        ← ContinuousLinearMap.smul_apply, ← smulLeftCLM_smul (by fun_prop)]
      have hfun : ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) •
          ((fun ξ : ℂ => (((1 + ‖ξ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ)) *
            (fun ξ : ℂ => ((‖ξ‖ ^ 2 : ℝ) : ℂ))) = m2 := by
        ext ξ
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, m2]
        push_cast
        ring
      rw [hfun]
      exact (MeasureTheory.Lp.toTemperedDistribution_smul_eq hasTemperateGrowth_m2 memLp_m2 (𝓕 b)).symm
    rw [← TemperedDistribution.instFourierPair.fourierInv_fourier_eq (Δ (raw : 𝓢'(ℂ, ℂ))), hFlap]
  have hzero : ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ z : ℂ, g z • ((Δ f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) = 0 := by
    intro g hg hgcpt
    have hcptC : HasCompactSupport (fun z : ℂ => (g z : ℂ)) :=
      hgcpt.comp_left Complex.ofReal_zero
    have hgC : ContDiff ℝ ∞ (fun z : ℂ => (g z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    let φ : 𝓢(ℂ, ℂ) := hcptC.toSchwartzMap hgC
    have heval := congrArg (fun T : 𝓢'(ℂ, ℂ) => T φ) hdist
    have hLHS : (Δ (raw : 𝓢'(ℂ, ℂ))) φ = ∫ z : ℂ, (g z : ℂ) * (Δ f z : ℂ) := by
      rw [TemperedDistribution.laplacian_apply_apply, Lp.toTemperedDistribution_apply]
      have hlap_φ : ∀ z : ℂ, (Δ φ) z = (Δ g z : ℂ) := by
        intro z
        rw [SchwartzMap.laplacian_apply, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
          InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
        dsimp only
        have hcomp_eq : (φ : ℂ → ℂ) = Complex.ofRealCLM ∘ g := rfl
        have hgat : ContDiffAt ℝ 2 g z := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        rw [hcomp_eq,
          Complex.ofRealCLM.iteratedFDeriv_comp_left hgat le_rfl]
        simp
      have h1 : (∫ z : ℂ, (Δ φ) z • raw z) = ((∫ z : ℂ, Δ g z * f z : ℝ) : ℂ) := by
        calc
          (∫ z : ℂ, (Δ φ) z • raw z)
            = ∫ z : ℂ, ((Δ g z * f z : ℝ) : ℂ) := by
                apply integral_congr_ae
                filter_upwards [hraw_ae] with z hz
                rw [hlap_φ z, hz]
                simp [smul_eq_mul]
          _ = ((∫ z : ℂ, Δ g z * f z : ℝ) : ℂ) := integral_ofReal
      rw [h1]
      have hibp := integral_laplacian_eq hf hg hgcpt
      have h2 : (∫ z : ℂ, (g z : ℂ) * (Δ f z : ℂ)) = ((∫ z : ℂ, g z * Δ f z : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul]
        exact integral_ofReal
      rw [h2, hibp]
    have hRHS : (𝓕⁻ (v : 𝓢'(ℂ, ℂ))) φ = ∫ z : ℂ, (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      rw [fourierInv_L1_pairing]
      rfl
    have heq : (∫ z : ℂ, (g z : ℂ) * (Δ f z : ℂ)) =
        ∫ z : ℂ, (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      rw [← hLHS, ← hRHS, heval]
    have hint1 : Integrable (fun z : ℂ => (g z : ℂ) * (Δ f z : ℂ)) := by
      have hcont : Continuous (fun z : ℂ => (g z : ℂ) * (Δ f z : ℂ)) :=
        hgC.continuous.mul (Complex.continuous_ofReal.comp (continuous_laplacian_of_contDiff hf))
      exact hcont.integrable_of_hasCompactSupport hcptC.mul_right
    have hint2 : Integrable (fun z : ℂ => (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z) := by
      have hcont : Continuous (fun z : ℂ => (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z) :=
        hgC.continuous.mul (continuous_fourierInv_L1 v)
      exact hcont.integrable_of_hasCompactSupport hcptC.mul_right
    have hsub : (fun z : ℂ => g z • ((Δ f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z)) =
        fun z : ℂ => (g z : ℂ) * (Δ f z : ℂ) - (g z : ℂ) * 𝓕⁻ (v : ℂ → ℂ) z := by
      ext z
      simp [Complex.real_smul, mul_sub]
    rw [hsub, integral_sub hint1 hint2, heq, sub_self]
  have hcont_diff : Continuous (fun z : ℂ => (Δ f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) :=
    (Complex.continuous_ofReal.comp (continuous_laplacian_of_contDiff hf)).sub
      (continuous_fourierInv_L1 v)
  have hae : (fun z : ℂ => (Δ f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont_diff.locallyIntegrable hzero
  have hall : (fun z : ℂ => (Δ f z : ℂ) - 𝓕⁻ (v : ℂ → ℂ) z) = 0 :=
    (hcont_diff.ae_eq_iff_eq volume continuous_const).mp hae
  exact sub_eq_zero.mp (congrFun hall x)

lemma norm_fourierInv_sub_le (m : Lp ℂ 2 (volume : Measure ℂ)) (b₁ b₂ : PlaneL2) (x : ℂ) :
    ‖𝓕⁻ ((m • 𝓕 b₁ : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x -
      𝓕⁻ ((m • 𝓕 b₂ : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x‖ ≤
      ‖m‖ * ‖b₁ - b₂‖ := by
  set v₁ : Lp ℂ 1 (volume : Measure ℂ) := m • 𝓕 b₁
  set v₂ : Lp ℂ 1 (volume : Measure ℂ) := m • 𝓕 b₂
  have hint : ∀ w : Lp ℂ 1 (volume : Measure ℂ),
      Integrable (fun ξ : ℂ => Real.fourierChar (inner ℝ ξ x) • (w : ℂ → ℂ) ξ) volume := by
    intro w
    refine (L1.integrable_coeFn w).norm.mono' ?_ ?_
    · exact ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable w)
    · filter_upwards with ξ
      simp
  have hsub : 𝓕⁻ (v₁ : ℂ → ℂ) x - 𝓕⁻ (v₂ : ℂ → ℂ) x =
      𝓕⁻ ((v₁ : ℂ → ℂ) - (v₂ : ℂ → ℂ)) x := by
    simp only [Real.fourierInv_eq]
    rw [← integral_sub (hint v₁) (hint v₂)]
    congr 1
    ext ξ
    simp [smul_sub]
  rw [hsub]
  have hle1 : ‖𝓕⁻ ((v₁ : ℂ → ℂ) - (v₂ : ℂ → ℂ)) x‖ ≤ ∫ ξ : ℂ, ‖v₁ ξ - v₂ ξ‖ := by
    rw [Real.fourierInv_eq]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    ext ξ
    simp
  have hle2 : (∫ ξ : ℂ, ‖v₁ ξ - v₂ ξ‖) = ‖v₁ - v₂‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v₁ v₂] with ξ hξ
    rw [hξ]
    rfl
  have hle3 : ‖v₁ - v₂‖ ≤ ‖m‖ * ‖b₁ - b₂‖ := by
    have hsmul : v₁ - v₂ = m • 𝓕 (b₁ - b₂) := by
      apply sub_eq_of_eq_add
      have h1 : 𝓕 b₁ = 𝓕 (b₁ - b₂) + 𝓕 b₂ := by
        have hadd := (Lp.fourierTransformₗᵢ ℂ ℂ).map_add (b₁ - b₂) b₂
        rw [sub_add_cancel] at hadd
        exact hadd
      change m • 𝓕 b₁ = m • 𝓕 (b₁ - b₂) + m • 𝓕 b₂
      rw [h1]
      exact Lp.add_smul m (𝓕 (b₁ - b₂)) (𝓕 b₂)
    rw [hsmul]
    calc
      ‖m • 𝓕 (b₁ - b₂)‖ ≤ ‖m‖ * ‖𝓕 (b₁ - b₂)‖ := Lp.norm_smul_le m (𝓕 (b₁ - b₂))
      _ = ‖m‖ * ‖b₁ - b₂‖ := by rw [Lp.norm_fourier_eq]
  exact (hle1.trans_eq hle2).trans hle3

/-! ### Non-existence of any classical solution -/

lemma no_classical_solution (T : ℝ) (hT : 0 < T) (u v p : ℝ → ℂ → ℝ)
    (hsol : ClassicalSolution mu T f0 g0 u v p) : False := by
  obtain ⟨b, hb_cont, hb_rep⟩ := hsol.sobolevU
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let M1 : Lp ℂ 2 (volume : Measure ℂ) := memLp_m1.toLp m1
  let M2 : Lp ℂ 2 (volume : Measure ℂ) := memLp_m2.toLp m2
  let C : ℝ := max (‖M1‖ + 1) (‖M2‖ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hε_pos : 0 < (1 / 2) / C := div_pos (by norm_num) hC_pos
  have htend : Tendsto b (𝓝[Icc 0 T] 0) (𝓝 (b 0)) := hb_cont 0 h0_mem
  have hev : ∀ᶠ t in 𝓝[Icc 0 T] 0, ‖b t - b 0‖ < (1 / 2) / C := by
    rw [Metric.tendsto_nhds] at htend
    filter_upwards [htend ((1 / 2) / C) hε_pos] with t ht
    simpa [dist_eq_norm] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t : ℝ := min (T / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hT) (half_pos hδ_pos)
  have ht_lt_T : t < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  have ht_Ioo : t ∈ Ioo 0 T := ⟨ht_pos, ht_lt_T⟩
  have ht_Icc : t ∈ Icc 0 T := ⟨ht_pos.le, ht_lt_T.le⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hbt_close : ‖b t - b 0‖ < (1 / 2) / C := hδ ht_dist ht_Icc
  have hM1_le : ‖M1‖ ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hM2_le : ‖M2‖ ≤ C := le_trans (by linarith) (le_max_right _ _)
  have hrep0 : Bessel4Representative f0 (b 0) := by
    simpa [hsol.traceU] using hb_rep 0 h0_mem
  have hrept : Bessel4Representative (u t) (b t) := hb_rep t ht_Icc
  have hu_c2 : ContDiff ℝ 2 (u t) := hsol.spatialU t ht_Ioo
  have hf0_c2 : ContDiff ℝ 2 f0 := contDiff_f0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD1_close : ∀ x : ℂ, |axisD 1 (u t) x - axisD 1 f0 x| < 1 / 2 := by
    intro x
    have h1 := axisD_one_eq_fourierInv hu_c2 hrept x
    have h0 := axisD_one_eq_fourierInv hf0_c2 hrep0 x
    have hnorm : |axisD 1 (u t) x - axisD 1 f0 x| =
        ‖(axisD 1 (u t) x : ℂ) - (axisD 1 f0 x : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, h1, h0]
    calc
      ‖𝓕⁻ ((M1 • 𝓕 (b t) : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x -
          𝓕⁻ ((M1 • 𝓕 (b 0) : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x‖
        ≤ ‖M1‖ * ‖b t - b 0‖ := norm_fourierInv_sub_le M1 (b t) (b 0) x
      _ ≤ C * ‖b t - b 0‖ := by gcongr
      _ < C * ((1 / 2) / C) := by gcongr
      _ = 1 / 2 := mul_div_cancel₀ _ hC_pos.ne'
  have hLap_close : ∀ x : ℂ, |Δ (u t) x - Δ f0 x| < 1 / 2 := by
    intro x
    have h1 := laplacian_eq_fourierInv hu_c2 hrept x
    have h0 := laplacian_eq_fourierInv hf0_c2 hrep0 x
    have hnorm : |Δ (u t) x - Δ f0 x| = ‖(Δ (u t) x : ℂ) - (Δ f0 x : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, h1, h0]
    calc
      ‖𝓕⁻ ((M2 • 𝓕 (b t) : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x -
          𝓕⁻ ((M2 • 𝓕 (b 0) : Lp ℂ 1 (volume : Measure ℂ)) : ℂ → ℂ) x‖
        ≤ ‖M2‖ * ‖b t - b 0‖ := norm_fourierInv_sub_le M2 (b t) (b 0) x
      _ ≤ C * ‖b t - b 0‖ := by gcongr
      _ < C * ((1 / 2) / C) := by gcongr
      _ = 1 / 2 := mul_div_cancel₀ _ hC_pos.ne'
  have hball : ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hLap_pos : ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), 0 < Δ (u t) (s : ℂ) := by
    intro s hs
    have h0 : Δ f0 (s : ℂ) = 2 := laplacian_f0_on_ball (hball s hs)
    have hclose := hLap_close (s : ℂ)
    rw [h0, abs_lt] at hclose
    linarith
  have hpos_right : 0 < axisD 1 (u t) ((1 / 2 : ℝ) : ℂ) := by
    have h0 : axisD 1 f0 ((1 / 2 : ℝ) : ℂ) = 1 := by
      have := axisD_one_f0_on_ball (hball (1 / 2) ⟨by norm_num, le_rfl⟩)
      simpa using this
    have hclose := hD1_close ((1 / 2 : ℝ) : ℂ)
    rw [h0, abs_lt] at hclose
    linarith
  have hneg_left : axisD 1 (u t) ((-1 / 2 : ℝ) : ℂ) < 0 := by
    have h0 : axisD 1 f0 ((-1 / 2 : ℝ) : ℂ) = -1 := by
      have hval := axisD_one_f0_on_ball (hball (-1 / 2) ⟨le_rfl, by norm_num⟩)
      rw [hval]
      norm_num
    have hclose := hD1_close ((-1 / 2 : ℝ) : ℂ)
    rw [h0, abs_lt] at hclose
    linarith
  let lhs : ℂ → ℝ := fun x => materialDerivative u v u t x + axisD 1 (p t) x
  have hlhs_cont : Continuous lhs := by
    unfold lhs materialDerivative
    have htime : Continuous (fun x => deriv (fun τ => u τ x) t) := hsol.timeU t ht_Ioo
    have hu_cont : Continuous (u t) := hu_c2.continuous
    have hv_cont : Continuous (v t) := (hsol.spatialV t ht_Ioo).continuous
    have hdu1 : Continuous (axisD 1 (u t)) := (contDiff_axisD (n := 1) hu_c2 1).continuous
    have hduI : Continuous (axisD Complex.I (u t)) :=
      (contDiff_axisD (n := 1) hu_c2 Complex.I).continuous
    have hdp : Continuous (axisD 1 (p t)) :=
      (contDiff_axisD (n := 0) (hsol.spatialP t ht_Ioo) 1).continuous
    exact ((htime.add (hu_cont.mul hdu1)).add (hv_cont.mul hduI)).add hdp
  let q : ℝ → ℝ := fun s => lhs (s : ℂ) / Δ (u t) (s : ℂ)
  have hq_cont : ContinuousOn q (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    refine ContinuousOn.div
      (hlhs_cont.comp Complex.continuous_ofReal).continuousOn
      ((continuous_laplacian_of_contDiff hu_c2).comp Complex.continuous_ofReal).continuousOn
      (fun s hs => (hLap_pos s hs).ne')
  have hq_eq_mu : ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      q s = mu (axisD 1 (u t) (s : ℂ)) (strain12 (u t) (v t) (s : ℂ)) := by
    intro s hs
    have hmom := hsol.momentumU t ht_Ioo (s : ℂ)
    dsimp only [q, lhs]
    rw [hmom, mul_div_cancel_right₀ _ (hLap_pos s hs).ne']
  have hq_left : q (-1 / 2) = 1 := by
    rw [hq_eq_mu (-1 / 2) ⟨le_rfl, by norm_num⟩]
    unfold mu
    rw [if_neg (not_lt.mpr hneg_left.le)]
  have hq_right : q (1 / 2) = 2 := by
    rw [hq_eq_mu (1 / 2) ⟨by norm_num, le_rfl⟩]
    unfold mu
    rw [if_pos hpos_right]
  have hivt : (3 / 2 : ℝ) ∈ q '' Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    have hmem : (3 / 2 : ℝ) ∈ Icc (q (-1 / 2)) (q (1 / 2)) := by
      rw [hq_left, hq_right]
      constructor <;> norm_num
    exact intermediate_value_Icc (by norm_num) hq_cont hmem
  obtain ⟨s, hs_mem, hs_eq⟩ := hivt
  rw [hq_eq_mu s hs_mem] at hs_eq
  unfold mu at hs_eq
  split_ifs at hs_eq <;> norm_num at hs_eq

end OMA.P_mo_194664

theorem OMA.solution : type_of% @OMA.S_mo_194664.main := by
  refine ⟨OMA.P_mo_194664.mu, OMA.P_mo_194664.f0, OMA.P_mo_194664.g0,
    OMA.P_mo_194664.mu_bounds, OMA.P_mo_194664.mu_elliptic,
    OMA.P_mo_194664.contDiff_f0, OMA.P_mo_194664.contDiff_g0,
    OMA.P_mo_194664.hasCompactSupport_f0, OMA.P_mo_194664.hasCompactSupport_g0,
    OMA.P_mo_194664.bessel4_of_contDiff_compact OMA.P_mo_194664.contDiff_f0
      OMA.P_mo_194664.hasCompactSupport_f0,
    OMA.P_mo_194664.bessel4_of_contDiff_compact OMA.P_mo_194664.contDiff_g0
      OMA.P_mo_194664.hasCompactSupport_g0,
    OMA.P_mo_194664.div_free_f0_g0, ?_⟩
  intro T hT u v p hsol
  exact OMA.P_mo_194664.no_classical_solution T hT u v p hsol
