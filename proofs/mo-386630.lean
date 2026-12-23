import OMAStatements.S_mo_386630

open MeasureTheory Filter Topology Complex FourierTransform
open scoped BigOperators ENNReal NNReal ContDiff SchwartzMap LineDeriv

namespace OMA.P_mo_386630

open OMA.S_mo_386630

/-! ### Section 1: $L^2(\mathbb{R}^3, \mathbb{C})$ Multiplication Operators, Fourier Multipliers, and Cauchy–Schwarz -/

private abbrev L2 : Type := Lp (α := R3) ℂ 2

private abbrev H : Type := L2 × L2

private noncomputable def eVec (j : Fin 3) : R3 :=
  EuclideanSpace.single j (1 : ℝ)

private lemma eVec_eq_basisFun (j : Fin 3) :
    eVec j = EuclideanSpace.basisFun (Fin 3) ℝ j := by
  simp [eVec, EuclideanSpace.basisFun_apply]

private lemma memLp_two_of_aestronglyMeasurable_of_sq_integrable {f : R3 → ℂ}
    (hm : AEStronglyMeasurable f volume) (hsq : Integrable (fun x => ‖f x‖ ^ 2) volume) :
    MemLp f 2 volume := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have heq : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = fun x => ‖‖f x‖ ^ 2‖ₑ := by
    ext x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
      ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  rw [heq]
  exact hsq.hasFiniteIntegral

private lemma integrable_norm_sq_of_memLp_two {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun x => ‖f x‖ ^ 2) volume := by
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hf.2
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at hlt
  refine ⟨hf.aestronglyMeasurable.norm.pow 2, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x => ‖‖f x‖ ^ 2‖ₑ) = fun x => ‖f x‖ₑ ^ (2 : ℝ) := by
    ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rwa [heq]

private lemma integrable_mul_of_memLp_two {f g : R3 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  have hdom : Integrable (fun x => (1 / 2 : ℝ) * (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) volume :=
    ((integrable_norm_sq_of_memLp_two hf).add (integrable_norm_sq_of_memLp_two hg)).const_mul _
  refine hdom.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma norm_L2_eq_sqrt_integral {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x : R3, ‖f x‖ ^ 2) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have heq : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = fun x => ENNReal.ofReal (‖f x‖ ^ 2) := by
    ext x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_of_memLp_two hf)
    (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ← Real.sqrt_eq_rpow]

private lemma norm_integral_mul_le_L2 {f g : R3 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ x : R3, f x * g x‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hfc : MemLp (fun x => starRingEnd ℂ (f x)) 2 volume := by
    refine hf.mono (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp
  have hinner : @inner ℂ L2 _ (hfc.toLp (fun x => starRingEnd ℂ (f x))) (hg.toLp g) =
      ∫ x : R3, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfc.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    simp [mul_comm]
  have hnorm_c : ‖hfc.toLp (fun x => starRingEnd ℂ (f x))‖ = ‖hf.toLp f‖ := by
    rw [norm_L2_eq_sqrt_integral hfc, norm_L2_eq_sqrt_integral hf]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_); simp
  rw [← hinner, ← hnorm_c]
  exact norm_inner_le_norm _ _

private lemma memLp_mul_of_bdd {m f : R3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable m volume) (hbd : ∀ x, ‖m x‖ ≤ C) (hf : MemLp f 2 volume) :
    MemLp (fun x => m x * f x) 2 volume := by
  refine (hf.const_mul (C : ℂ)).mono (hm.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

private lemma norm_toLp_mul_le {m f : R3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable m volume) (hbd : ∀ x, ‖m x‖ ≤ C) (hf : MemLp f 2 volume) :
    ‖(memLp_mul_of_bdd hC hm hbd hf).toLp (fun x => m x * f x)‖ ≤ C * ‖hf.toLp f‖ := by
  rw [norm_L2_eq_sqrt_integral, norm_L2_eq_sqrt_integral]
  have hle : ∫ x : R3, ‖m x * f x‖ ^ 2 ≤ C ^ 2 * ∫ x : R3, ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_norm_sq_of_memLp_two (memLp_mul_of_bdd hC hm hbd hf))
      ((integrable_norm_sq_of_memLp_two hf).const_mul (C ^ 2)) fun x => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2) (sq_nonneg _)
  calc
    Real.sqrt (∫ x : R3, ‖m x * f x‖ ^ 2) ≤ Real.sqrt (C ^ 2 * ∫ x : R3, ‖f x‖ ^ 2) :=
      Real.sqrt_le_sqrt hle
    _ = C * Real.sqrt (∫ x : R3, ‖f x‖ ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

private noncomputable def mulOp (m : R3 → ℂ) (hm : AEStronglyMeasurable m volume)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖m x‖ ≤ C) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_mul_of_bdd hC hm hbd (Lp.memLp u)).toLp (fun x => m x * u x)
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bdd hC hm hbd (Lp.memLp (u + v))).coeFn_toLp,
          Lp.coeFn_add (memLp_mul_of_bdd hC hm hbd (Lp.memLp u) |>.toLp _)
            (memLp_mul_of_bdd hC hm hbd (Lp.memLp v) |>.toLp _),
          (memLp_mul_of_bdd hC hm hbd (Lp.memLp u)).coeFn_toLp,
          (memLp_mul_of_bdd hC hm hbd (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [(memLp_mul_of_bdd hC hm hbd (Lp.memLp (c • u))).coeFn_toLp,
          Lp.coeFn_smul c (memLp_mul_of_bdd hC hm hbd (Lp.memLp u) |>.toLp _),
          (memLp_mul_of_bdd hC hm hbd (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C
    (fun u => by
      have h := norm_toLp_mul_le hC hm hbd (Lp.memLp u)
      simpa [Lp.toLp_coeFn] using h)

private lemma coeFn_mulOp (m : R3 → ℂ) (hm : AEStronglyMeasurable m volume)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖m x‖ ≤ C) (u : L2) :
    (mulOp m hm hC hbd u : R3 → ℂ) =ᵐ[volume] fun x => m x * u x :=
  (memLp_mul_of_bdd hC hm hbd (Lp.memLp u)).coeFn_toLp

private lemma norm_mulOp_le (m : R3 → ℂ) (hm : AEStronglyMeasurable m volume)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖m x‖ ≤ C) :
    ‖mulOp m hm hC hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private noncomputable def fourierCLM : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def fourierInvCLM : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma fourierCLM_apply (u : L2) : fourierCLM u = 𝓕 u := rfl
private lemma fourierInvCLM_apply (u : L2) : fourierInvCLM u = 𝓕⁻ u := rfl

private lemma norm_fourierCLM_apply (u : L2) : ‖fourierCLM u‖ = ‖u‖ :=
  Lp.norm_fourier_eq u

private lemma norm_fourierInvCLM_apply (u : L2) : ‖fourierInvCLM u‖ = ‖u‖ :=
  (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map u

private lemma fourierInvCLM_fourierCLM (u : L2) : fourierInvCLM (fourierCLM u) = u :=
  (Lp.fourierTransformₗᵢ R3 ℂ).symm_apply_apply u

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2) :
    ((∑ i ∈ s, f i : L2) : R3 → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, (f i : R3 → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (μ := (volume : Measure R3))] with x hx
    exact hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private noncomputable def fmOp (m : R3 → ℂ) (hm : AEStronglyMeasurable m volume)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖m x‖ ≤ C) : L2 →L[ℂ] L2 :=
  fourierInvCLM.comp ((mulOp m hm hC hbd).comp fourierCLM)

private lemma norm_fmOp_le (m : R3 → ℂ) (hm : AEStronglyMeasurable m volume)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, ‖m x‖ ≤ C) :
    ‖fmOp m hm hC hbd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  change ‖fourierInvCLM (mulOp m hm hC hbd (fourierCLM u))‖ ≤ C * ‖u‖
  rw [norm_fourierInvCLM_apply]
  calc
    ‖mulOp m hm hC hbd (fourierCLM u)‖ ≤ ‖mulOp m hm hC hbd‖ * ‖fourierCLM u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖u‖ := by
      rw [norm_fourierCLM_apply]
      exact mul_le_mul_of_nonneg_right (norm_mulOp_le m hm hC hbd) (norm_nonneg _)

/-! ### Section 2: Schwartz-Test Vanishing Lemma & Fourier Characterization of `MemH2WithLap` -/

private lemma ae_eq_zero_of_forall_schwartz {w : R3 → ℂ}
    (hw_loc : ∀ R : ℝ, 0 < R → MemLp ((Metric.ball (0 : R3) R).indicator w) 2 volume)
    (h0 : ∀ g : 𝓢(R3, ℂ), ∫ x : R3, g x * w x = 0) :
    w =ᵐ[volume] 0 := by
  have hball : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : R3) ((k : ℝ) + 1) → w x = 0 := by
    intro k
    let b : ContDiffBump (0 : R3) :=
      { rIn := (k : ℝ) + 1
        rOut := (k : ℝ) + 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (b x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff (n := (⊤ : ℕ∞)))
    have hb_cs : HasCompactSupport (fun x : R3 => (b x : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) ((k : ℝ) + 2)) fun x hx => ?_
      rw [Metric.mem_closedBall]
      by_contra hlt
      push Not at hlt
      exact hx (by simp [b.zero_of_le_dist hlt.le])
    let bw : R3 → ℂ := fun x => (b x : ℂ) * w x
    have hbw_mem : MemLp bw 2 volume := by
      have hres := hw_loc ((k : ℝ) + 2) (by positivity)
      have heq : bw = fun x => (b x : ℂ) * (Metric.ball (0 : R3) ((k : ℝ) + 2)).indicator w x := by
        ext x
        by_cases hx : x ∈ Metric.ball (0 : R3) ((k : ℝ) + 2)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, mul_zero]
          have hge : (k : ℝ) + 2 ≤ dist x 0 := by simpa [Metric.mem_ball] using hx
          simp [bw, b.zero_of_le_dist hge]
      rw [heq]
      refine memLp_mul_of_bdd zero_le_one hb_cd.continuous.aestronglyMeasurable (fun x => ?_) hres
      rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
      exact b.le_one
    have hbwc_mem : MemLp (fun x => starRingEnd ℂ (bw x)) 2 volume :=
      hbw_mem.mono (continuous_conj.comp_aestronglyMeasurable hbw_mem.aestronglyMeasurable)
        (ae_of_all _ fun x => by simp)
    let u : L2 := hbwc_mem.toLp (fun x => starRingEnd ℂ (bw x))
    have hinner_zero : ∀ ζ : 𝓢(R3, ℂ), @inner ℂ L2 _ u (ζ.toLp 2) = 0 := by
      intro ζ
      rw [L2.inner_def]
      have hcongr : (∫ x : R3, inner ℂ (u x) ((ζ.toLp 2 : L2) x)) =
          ∫ x : R3, ((b x : ℂ) * ζ x) * w x := by
        refine integral_congr_ae ?_
        filter_upwards [hbwc_mem.coeFn_toLp, ζ.coeFn_toLp 2 volume] with x h1 h2
        rw [h1, h2, RCLike.inner_apply]
        simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, bw]
        ring
      rw [hcongr]
      have hcs_bζ : HasCompactSupport (fun x : R3 => (b x : ℂ) * ζ x) := hb_cs.mul_right
      have hcd_bζ : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (b x : ℂ) * ζ x) := hb_cd.mul (ζ.smooth ⊤)
      exact h0 (hcs_bζ.toSchwartzMap hcd_bζ)
    have hu_zero : u = 0 := by
      have hcl : ∀ v : L2, @inner ℂ L2 _ u v = 0 := by
        intro v
        refine DenseRange.induction_on (p := fun v : L2 => @inner ℂ L2 _ u v = 0)
          (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
          v (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun ζ => ?_
        exact hinner_zero ζ
      have h00 := hcl u
      exact inner_self_eq_zero.mp h00
    have hbw_ae : bw =ᵐ[volume] 0 := by
      have h1 : (u : R3 → ℂ) =ᵐ[volume] 0 := by rw [hu_zero]; exact Lp.coeFn_zero ℂ 2 volume
      filter_upwards [hbwc_mem.coeFn_toLp, h1] with x hx1 hx2
      have : starRingEnd ℂ (bw x) = 0 := hx1.symm.trans hx2
      simpa using congrArg (starRingEnd ℂ) this
    filter_upwards [hbw_ae] with x hx hmem
    have hbx : b x = 1 := b.one_of_mem_closedBall hmem
    simpa [bw, hbx] using hx
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact hx k (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)

private lemma hasWeakPartial_schwartz {f g : R3 → ℂ} {j : Fin 3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hwp : HasWeakPartial f g j)
    (ψ : 𝓢(R3, ℂ)) :
    ∫ x : R3, g x * ψ x = - ∫ x : R3, f x * fderiv ℝ ψ x (eVec j) := by
  let b : ContDiffBump (0 : R3) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := by norm_num }
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff (n := (⊤ : ℕ∞))
  have hb_cs : HasCompactSupport b := b.hasCompactSupport
  have hdb_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => fderiv ℝ b x (eVec j)) :=
    (hb_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdb_cs : HasCompactSupport (fun x : R3 => fderiv ℝ b x (eVec j)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2) fun x hx => ?_
    rw [Metric.mem_closedBall]
    by_contra hlt; push Not at hlt
    have h0 : (b : R3 → ℝ) =ᶠ[𝓝 x] 0 := by
      have hop : IsOpen { y : R3 | 2 < dist y 0 } := isOpen_lt continuous_const (continuous_id.dist continuous_const)
      filter_upwards [hop.mem_nhds hlt] with y hy
      exact b.zero_of_le_dist hy.le
    have hfd0 : fderiv ℝ b x = 0 := by
      rw [h0.fderiv_eq]; simp
    exact hx (by simp [hfd0])
  obtain ⟨Mb0, hMb0⟩ := hdb_cs.exists_bound_of_continuousOn hdb_cd.continuous.continuousOn
  let Mb : ℝ := max Mb0 0
  have hMb_bd : ∀ x : R3, ‖fderiv ℝ b x (eVec j)‖ ≤ Mb := fun x => by
    by_cases hx : x ∈ tsupport (fun y : R3 => fderiv ℝ b y (eVec j))
    · exact (hMb0 x hx).trans (le_max_left _ _)
    · have h0 : fderiv ℝ b x (eVec j) = 0 := by by_contra hne; exact hx (subset_tsupport _ hne)
      rw [h0, norm_zero]; exact le_max_right _ _
  let χ : ℕ → R3 → ℝ := fun n x => b (((n : ℝ) + 1)⁻¹ • x)
  let ψn : ℕ → R3 → ℂ := fun n x => (χ n x : ℂ) * ψ x
  have hψn_tf : ∀ n : ℕ, IsTestFun (ψn n) := fun n => by
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (χ n) := hb_cd.comp (contDiff_id.const_smul (((n : ℝ) + 1)⁻¹))
    have hχ_cs : HasCompactSupport (χ n) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R3) (2 * ((n : ℝ) + 1))) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      have hge : 2 ≤ dist (((n : ℝ) + 1)⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      exact hx (b.zero_of_le_dist hge)
    refine ⟨(Complex.ofRealCLM.contDiff.comp hχ_cd).mul (ψ.smooth ⊤), ?_⟩
    exact (hχ_cs.comp_left Complex.ofReal_zero).mul_right
  have hfd_ψn : ∀ (n : ℕ) (x : R3),
      fderiv ℝ (ψn n) x (eVec j) =
        ((((n : ℝ) + 1)⁻¹ * fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (eVec j) : ℝ) : ℂ) * ψ x +
        (χ n x : ℂ) * fderiv ℝ ψ x (eVec j) := fun n x => by
    have hscale : HasFDerivAt (fun y : R3 => ((n : ℝ) + 1)⁻¹ • y)
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
      (hasFDerivAt_id x).const_smul (((n : ℝ) + 1)⁻¹)
    have hb_fd : HasFDerivAt (χ n)
        ((fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R3)) x :=
      (hb_cd.differentiable (by simp) _).hasFDerivAt.comp x hscale
    have hχc_fd : HasFDerivAt (fun y => (χ n y : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R3))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hb_fd
    have hmul : HasFDerivAt (ψn n) _ x := hχc_fd.mul ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
    have hval := congrArg (fun L : R3 →L[ℝ] ℂ => L (eVec j)) hmul.fderiv
    simpa [χ, Complex.ofReal_mul, smul_eq_mul, mul_comm, add_comm] using hval
  have hχ_lim : ∀ x : R3, Tendsto (fun n : ℕ => χ n x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, div_le_one (by positivity)]
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hψ_mem : MemLp (ψ : R3 → ℂ) 2 volume := ψ.memLp 2 volume
  have hdψ_mem : MemLp (fun x => fderiv ℝ ψ x (eVec j)) 2 volume := by
    have h1 := ((∂_{eVec j} ψ : 𝓢(R3, ℂ))).memLp 2 volume
    have heq : ((∂_{eVec j} ψ : 𝓢(R3, ℂ)) : R3 → ℂ) = fun x => fderiv ℝ ψ x (eVec j) := by
      ext x; exact SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec j) ψ x
    rwa [heq] at h1
  have hlim_L : Tendsto (fun n => ∫ x : R3, g x * ψn n x) atTop (𝓝 (∫ x : R3, g x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x * ψ x‖)
      (fun n => hg.aestronglyMeasurable.mul (hψn_tf n).1.continuous.aestronglyMeasurable)
      (integrable_mul_of_memLp_two hg hψ_mem).norm
      (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
      have h1 : b (((n : ℝ) + 1)⁻¹ • x) * ‖ψ x‖ ≤ 1 * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · simpa [ψn] using tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hχ_lim x)).mul tendsto_const_nhds)
  have hlim_R : Tendsto (fun n => - ∫ x : R3, f x * fderiv ℝ (ψn n) x (eVec j)) atTop
      (𝓝 (- ∫ x : R3, f x * fderiv ℝ ψ x (eVec j))) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x => Mb * ‖f x * ψ x‖ + ‖f x * fderiv ℝ ψ x (eVec j)‖)
      (fun n => hf.aestronglyMeasurable.mul
        (((hψn_tf n).1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.aestronglyMeasurable)
      (((integrable_mul_of_memLp_two hf hψ_mem).norm.const_mul Mb).add
        (integrable_mul_of_memLp_two hf hdψ_mem).norm)
      (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [hfd_ψn n x, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹)]
        have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h1 : ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (eVec j)‖ ≤ Mb := by
          calc
            ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (eVec j)‖
              ≤ 1 * Mb := mul_le_mul hinv1 (hMb_bd _) (norm_nonneg _) zero_le_one
            _ = Mb := one_mul _
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg (ψ x))) (norm_nonneg (f x))
        rw [norm_mul]; linarith
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg b.nonneg, norm_mul]
        have h1 : b (((n : ℝ) + 1)⁻¹ • x) * ‖fderiv ℝ ψ x (eVec j)‖ ≤ 1 * ‖fderiv ℝ ψ x (eVec j)‖ :=
          mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · simp_rw [hfd_ψn _ x]
      have hterm1 : Tendsto (fun n : ℕ =>
          ((((n : ℝ) + 1)⁻¹ * fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (eVec j) : ℝ) : ℂ) * ψ x) atTop (𝓝 0) := by
        have hinv_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Mb) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const Mb
        have hsq : Tendsto (fun n : ℕ =>
            ((((n : ℝ) + 1)⁻¹ * fderiv ℝ b (((n : ℝ) + 1)⁻¹ • x) (eVec j) : ℝ) : ℂ)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n => ?_) hinv_lim
          rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hMb_bd _) (by positivity)
        simpa using hsq.mul tendsto_const_nhds
      have hterm2 : Tendsto (fun n : ℕ => (χ n x : ℂ) * fderiv ℝ ψ x (eVec j)) atTop
          (𝓝 (fderiv ℝ ψ x (eVec j))) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (hχ_lim x)).mul tendsto_const_nhds
      have htot := hterm1.add hterm2
      rw [zero_add] at htot
      exact tendsto_const_nhds.mul htot
  have heq_n : (fun n => ∫ x : R3, g x * ψn n x) = fun n => - ∫ x : R3, f x * fderiv ℝ (ψn n) x (eVec j) :=
    funext fun n => hwp (ψn n) (hψn_tf n)
  rw [heq_n] at hlim_L
  exact tendsto_nhds_unique hlim_L hlim_R

private lemma tempered_lineDerivOp_eq_of_hasWeakPartial {f g : R3 → ℂ} {j : Fin 3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hwp : HasWeakPartial f g j) :
    ∂_{eVec j} (hf.toLp f : 𝓢'(R3, ℂ)) = (hg.toLp g : 𝓢'(R3, ℂ)) := by
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have h1 : (∫ x : R3, (-∂_{eVec j} ψ) x • (hf.toLp f : R3 → ℂ) x) =
      - ∫ x : R3, f x * fderiv ℝ ψ x (eVec j) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    ring
  have h2 : (∫ x : R3, ψ x • (hg.toLp g : R3 → ℂ) x) = ∫ x : R3, g x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  rw [h1, h2, hasWeakPartial_schwartz hf hg hwp ψ]

private lemma memLp_lap_of_memH2 {f lap : R3 → ℂ} (h : MemH2WithLap f lap) :
    MemLp lap 2 volume := by
  rcases h with ⟨_, g, h2, _, hh, hlap⟩
  have hsum : MemLp (fun x => ∑ j : Fin 3, h2 j j x) 2 volume :=
    memLp_finsetSum Finset.univ fun j _ => (hh j j).1
  exact hsum.ae_eq hlap.symm

private lemma fourier_laplacian_ae_eq {f lap : R3 → ℂ} (h : MemH2WithLap f lap) :
    ∀ᵐ ξ ∂volume, (fourierCLM ((memLp_lap_of_memH2 h).toLp lap) : R3 → ℂ) ξ =
      -((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (h.1.toLp f) : R3 → ℂ) ξ := by
  rcases h with ⟨hf, g, h2, hg, hh, hlap⟩
  have hlap_mem : MemLp lap 2 volume := by
    have hsum : MemLp (fun x => ∑ j : Fin 3, h2 j j x) 2 volume :=
      memLp_finsetSum Finset.univ fun j _ => (hh j j).1
    exact hsum.ae_eq hlap.symm
  have h_dist_j : ∀ j : Fin 3, ∀ ψ : 𝓢(R3, ℂ),
      ∫ ξ : R3, ψ ξ * (fourierCLM ((hh j j).1.toLp (h2 j j)) : R3 → ℂ) ξ =
      ∫ ξ : R3, ψ ξ * (-((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by
    intro j ψ
    have h1 : ∂_{eVec j} (hf.toLp f : 𝓢'(R3, ℂ)) = ((hg j).1.toLp (g j) : 𝓢'(R3, ℂ)) :=
      tempered_lineDerivOp_eq_of_hasWeakPartial hf (hg j).1 (hg j).2
    have h2' : ∂_{eVec j} ((hg j).1.toLp (g j) : 𝓢'(R3, ℂ)) = ((hh j j).1.toLp (h2 j j) : 𝓢'(R3, ℂ)) :=
      tempered_lineDerivOp_eq_of_hasWeakPartial (hg j).1 (hh j j).1 (hh j j).2
    have hF1 : 𝓕 ((hg j).1.toLp (g j) : 𝓢'(R3, ℂ)) =
        (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (inner ℝ · (eVec j))
          (𝓕 (hf.toLp f : 𝓢'(R3, ℂ))) := by
      rw [← h1, TemperedDistribution.fourier_lineDerivOp_eq]
    have hF2 : 𝓕 ((hh j j).1.toLp (h2 j j) : 𝓢'(R3, ℂ)) =
        (2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (inner ℝ · (eVec j))
          ((2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ (inner ℝ · (eVec j))
            (𝓕 (hf.toLp f : 𝓢'(R3, ℂ)))) := by
      rw [← h2', TemperedDistribution.fourier_lineDerivOp_eq, hF1]
    have hval := congrArg (fun T : 𝓢'(R3, ℂ) => T ψ) hF2
    rw [Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq] at hval
    have hlin : (inner ℝ · (eVec j) : R3 → ℝ).HasTemperateGrowth := by fun_prop
    have htg : (fun x : R3 => (inner ℝ x (eVec j) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hlin
    simp only [Lp.toTemperedDistribution_apply, smul_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, map_smul, smul_eq_mul] at hval
    have hR : (2 * ↑Real.pi * I) * ((2 * ↑Real.pi * I) *
        ∫ ξ : R3, (SchwartzMap.smulLeftCLM ℂ (fun x => (inner ℝ x (eVec j) : ℂ))
          (SchwartzMap.smulLeftCLM ℂ (fun x => (inner ℝ x (eVec j) : ℂ)) ψ)) ξ * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) =
        ∫ ξ : R3, ψ ξ * (-((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
      rw [eVec_eq_basisFun, EuclideanSpace.inner_basisFun_real]
      push_cast
      have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
      calc
        2 * ↑Real.pi * I * (2 * ↑Real.pi * I * (↑(ξ j) * (↑(ξ j) * ψ ξ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ))
          = 4 * (↑Real.pi) ^ 2 * I ^ 2 * (↑(ξ j)) ^ 2 * ψ ξ * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ := by ring
        _ = ψ ξ * (-(4 * (↑Real.pi) ^ 2 * (↑(ξ j)) ^ 2) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by rw [hI2]; ring
    exact hval.trans hR
  let w : R3 → ℂ := fun ξ =>
    (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) ξ + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ
  have hw_loc : ∀ R : ℝ, 0 < R → MemLp ((Metric.ball (0 : R3) R).indicator w) 2 volume := by
    intro R hR
    have h1 : MemLp ((Metric.ball (0 : R3) R).indicator (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ)) 2 volume :=
      (Lp.memLp (fourierCLM (hlap_mem.toLp lap))).indicator (Metric.isOpen_ball.measurableSet)
    have h2 : MemLp ((Metric.ball (0 : R3) R).indicator
        (fun ξ => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ)) 2 volume := by
      have heq : (Metric.ball (0 : R3) R).indicator
          (fun ξ => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) =
          fun ξ => (Metric.ball (0 : R3) R).indicator (fun y : R3 => ((4 * Real.pi ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ)) ξ *
            (fourierCLM (hf.toLp f) : R3 → ℂ) ξ := by
        ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : R3) R <;> simp [hξ]
      rw [heq]
      refine memLp_mul_of_bdd (by positivity : 0 ≤ 4 * Real.pi ^ 2 * R ^ 2)
        ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable.indicator
          Metric.isOpen_ball.measurableSet)
        (fun ξ => ?_) (Lp.memLp (fourierCLM (hf.toLp f)))
      by_cases hξ : ξ ∈ Metric.ball (0 : R3) R
      · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlt : ‖ξ‖ < R := by simpa [Metric.mem_ball] using hξ
        have hsq : ‖ξ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ξ]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      · rw [Set.indicator_of_notMem hξ, norm_zero]; positivity
    have hsum : (Metric.ball (0 : R3) R).indicator w =
        (Metric.ball (0 : R3) R).indicator (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) +
        (Metric.ball (0 : R3) R).indicator (fun ξ => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by
      ext ξ; by_cases hξ : ξ ∈ Metric.ball (0 : R3) R <;> simp [w, hξ]
    rw [hsum]; exact h1.add h2
  have hw_orth : ∀ ψ : 𝓢(R3, ℂ), ∫ ξ : R3, ψ ξ * w ξ = 0 := by
    intro ψ
    have hlap_eq_sum : hlap_mem.toLp lap = ∑ j : Fin 3, (hh j j).1.toLp (h2 j j) := by
      refine Lp.ext ?_
      have hsum_coe : ((∑ j : Fin 3, (hh j j).1.toLp (h2 j j) : L2) : R3 → ℂ) =ᵐ[volume]
          fun x => ∑ j : Fin 3, h2 j j x := by
        have h1 := coeFn_finset_sum (Finset.univ : Finset (Fin 3)) (fun j => (hh j j).1.toLp (h2 j j))
        have h2a : ∀ j : Fin 3, ((hh j j).1.toLp (h2 j j) : R3 → ℂ) =ᵐ[volume] h2 j j :=
          fun j => (hh j j).1.coeFn_toLp
        filter_upwards [h1, ae_all_iff.mpr h2a] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun j _ => hx2 j
      exact (hlap_mem.coeFn_toLp.trans hlap).trans hsum_coe.symm
    have hFlap : fourierCLM (hlap_mem.toLp lap) = ∑ j : Fin 3, fourierCLM ((hh j j).1.toLp (h2 j j)) := by
      rw [hlap_eq_sum, map_sum fourierCLM]
    have hL : (∫ ξ : R3, ψ ξ * (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) ξ) =
        ∑ j : Fin 3, ∫ ξ : R3, ψ ξ * (fourierCLM ((hh j j).1.toLp (h2 j j)) : R3 → ℂ) ξ := by
      rw [← integral_finsetSum Finset.univ fun j _ =>
        integrable_mul_of_memLp_two (ψ.memLp 2 volume) (Lp.memLp (fourierCLM ((hh j j).1.toLp (h2 j j))))]
      refine integral_congr_ae ?_
      have h1 : (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) =ᵐ[volume]
          fun ξ => ∑ j : Fin 3, (fourierCLM ((hh j j).1.toLp (h2 j j)) : R3 → ℂ) ξ := by
        rw [hFlap]
        exact coeFn_finset_sum (Finset.univ : Finset (Fin 3))
          (fun j => fourierCLM ((hh j j).1.toLp (h2 j j)))
      filter_upwards [h1] with ξ hξ
      rw [hξ, Finset.mul_sum]
    have htg_sq : (fun ξ : R3 => ‖ξ‖ ^ 2).HasTemperateGrowth := by
      have h : (fun ξ : R3 => ‖ξ‖ ^ 2) = fun ξ : R3 => ∑ j : Fin 3, (inner ℝ ξ (eVec j)) ^ 2 := by
        ext ξ
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by
          rw [eVec_eq_basisFun, EuclideanSpace.inner_basisFun_real, Real.norm_eq_abs, sq_abs]
      rw [h]
      refine Function.HasTemperateGrowth.sum fun j _ => ?_
      have hlin : (inner ℝ · (eVec j) : R3 → ℝ).HasTemperateGrowth := by fun_prop
      have hmul : (fun ξ : R3 => inner ℝ ξ (eVec j) * inner ℝ ξ (eVec j)).HasTemperateGrowth := hlin.mul hlin
      simpa [sq] using hmul
    have hR_int : Integrable (fun ξ : R3 =>
        ψ ξ * (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ)) volume := by
      have hψ2 : MemLp (fun ξ : R3 => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ ξ) 2 volume := by
        have h1 := ((4 * Real.pi ^ 2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun ξ : R3 => ‖ξ‖ ^ 2) ψ).memLp 2 volume
        have heq : ⇑((4 * Real.pi ^ 2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun ξ : R3 => ‖ξ‖ ^ 2) ψ) =
            fun ξ => ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ ξ := by
          ext ξ
          rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg_sq, Complex.real_smul, smul_eq_mul]
          push_cast; ring
        rwa [heq] at h1
      have hi := integrable_mul_of_memLp_two hψ2 (Lp.memLp (fourierCLM (hf.toLp f)))
      refine hi.congr (ae_of_all _ fun ξ => by ring)
    have hL_int : Integrable (fun ξ : R3 => ψ ξ * (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) ξ) volume :=
      integrable_mul_of_memLp_two (ψ.memLp 2 volume) (Lp.memLp (fourierCLM (hlap_mem.toLp lap)))
    have hsplit : (fun ξ => ψ ξ * w ξ) =
        fun ξ => ψ ξ * (fourierCLM (hlap_mem.toLp lap) : R3 → ℂ) ξ +
          ψ ξ * (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by
      ext ξ; dsimp [w]; ring
    rw [hsplit, integral_add hL_int hR_int, hL]
    simp_rw [h_dist_j _ ψ]
    have hR_sum : (∑ j : Fin 3, ∫ ξ : R3, ψ ξ * (-((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ)) =
        - ∫ ξ : R3, ψ ξ * (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ) := by
      have hi_j : ∀ j : Fin 3, Integrable (fun ξ : R3 =>
          ψ ξ * (-((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * (fourierCLM (hf.toLp f) : R3 → ℂ) ξ)) volume := fun j => by
        have hlin : (inner ℝ · (eVec j) : R3 → ℝ).HasTemperateGrowth := by fun_prop
        have hsq : (fun ξ : R3 => (ξ j) ^ 2).HasTemperateGrowth := by
          have : (fun ξ : R3 => (ξ j) ^ 2) = fun ξ => (inner ℝ ξ (eVec j)) * (inner ℝ ξ (eVec j)) := by
            ext ξ; rw [eVec_eq_basisFun, EuclideanSpace.inner_basisFun_real, sq]
          rw [this]; exact hlin.mul hlin
        have hψj : MemLp (fun ξ : R3 => -((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * ψ ξ) 2 volume := by
          have h1 := ((-(4 * Real.pi ^ 2 : ℂ)) • SchwartzMap.smulLeftCLM ℂ (fun ξ : R3 => (ξ j) ^ 2) ψ).memLp 2 volume
          have heq : ⇑((-(4 * Real.pi ^ 2 : ℂ)) • SchwartzMap.smulLeftCLM ℂ (fun ξ : R3 => (ξ j) ^ 2) ψ) =
              fun ξ => -((4 * Real.pi ^ 2 * (ξ j) ^ 2 : ℝ) : ℂ) * ψ ξ := by
            ext ξ
            rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hsq, Complex.real_smul, smul_eq_mul]
            push_cast; ring
          rwa [heq] at h1
        exact (integrable_mul_of_memLp_two hψj (Lp.memLp (fourierCLM (hf.toLp f)))).congr (ae_of_all _ fun ξ => by ring)
      rw [← integral_finsetSum Finset.univ fun j _ => hi_j j, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      have hnorm : (‖ξ‖ ^ 2 : ℝ) = ∑ j : Fin 3, (ξ j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hR_sum, neg_add_cancel]
  filter_upwards [ae_eq_zero_of_forall_schwartz hw_loc hw_orth] with ξ hξ
  dsimp [w] at hξ
  have h1 := eq_neg_of_add_eq_zero_left hξ
  rwa [← neg_mul] at h1

/-! ### Section 3: Free Resolvent $R_0(z)$, Operator $K(z) = V R_0(z)$, and Analyticity on $\{|\operatorname{Re} z| < 1\}$ -/

private def stripΩ : Set ℂ := { z : ℂ | |z.re| < 1 }

private lemma isOpen_stripΩ : IsOpen stripΩ :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

private lemma convex_stripΩ : Convex ℝ stripΩ := by
  intro x hx y hy a b ha hb hab
  change |(a • x + b • y).re| < 1
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  rw [hre]
  calc
    |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
    _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp; exact hy
      · have h1 : a * |x.re| < a * 1 := mul_lt_mul_of_pos_left hx hapos
        have h2 : b * |y.re| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
        linarith
    _ = 1 := by linarith

private lemma isPreconnected_stripΩ : IsPreconnected stripΩ :=
  convex_stripΩ.isPreconnected

private noncomputable def m1 (z : ℂ) (ξ : R3) : ℂ :=
  (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)⁻¹

private noncomputable def m2 (z : ℂ) (ξ : R3) : ℂ :=
  -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)⁻¹

private lemma denom1_norm_ge {z : ℂ} (hz : z ∈ stripΩ) (ξ : R3) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (1 - |z.re|) ≤
      ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)‖ := by
  have hre_pos : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (1 - |z.re|) := by
    have : |z.re| < 1 := hz; positivity
  have hre : ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)).re =
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 - z.re := by rw [Complex.sub_re, Complex.ofReal_re]
  calc
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (1 - |z.re|)
      ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 - z.re := by linarith [le_abs_self z.re]
    _ = ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)).re := hre.symm
    _ ≤ |((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)).re| := le_abs_self _
    _ ≤ ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)‖ := Complex.abs_re_le_norm _

private lemma denom2_norm_ge {z : ℂ} (_hz : z ∈ stripΩ) (ξ : R3) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (1 - |z.re|) ≤
      ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)‖ := by
  have hre : ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)).re =
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 + z.re := by rw [Complex.add_re, Complex.ofReal_re]
  calc
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (1 - |z.re|)
      ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 + z.re := by linarith [neg_le_abs z.re]
    _ = ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)).re := hre.symm
    _ ≤ |((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)).re| := le_abs_self _
    _ ≤ ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)‖ := Complex.abs_re_le_norm _

private lemma norm_m1_le {z : ℂ} (hz : z ∈ stripΩ) (ξ : R3) :
    ‖m1 z ξ‖ ≤ (1 - |z.re|)⁻¹ := by
  dsimp [m1]; rw [norm_inv]
  have hpos : 0 < 1 - |z.re| := by change |z.re| < 1 at hz; linarith
  exact inv_anti₀ hpos (le_trans (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (sq_nonneg ‖ξ‖)])
    (denom1_norm_ge hz ξ))

private lemma norm_m2_le {z : ℂ} (hz : z ∈ stripΩ) (ξ : R3) :
    ‖m2 z ξ‖ ≤ (1 - |z.re|)⁻¹ := by
  dsimp [m2]; rw [norm_neg, norm_inv]
  have hpos : 0 < 1 - |z.re| := by change |z.re| < 1 at hz; linarith
  exact inv_anti₀ hpos (le_trans (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (sq_nonneg ‖ξ‖)])
    (denom2_norm_ge hz ξ))

private lemma continuous_m1 {z : ℂ} (hz : z ∈ stripΩ) : Continuous (m1 z) := by
  refine Continuous.inv₀ (by fun_prop) fun ξ => ?_
  intro h0
  have hge := denom1_norm_ge hz ξ
  rw [h0, norm_zero] at hge
  have : |z.re| < 1 := hz
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]

private lemma continuous_m2 {z : ℂ} (hz : z ∈ stripΩ) : Continuous (m2 z) := by
  refine Continuous.neg (Continuous.inv₀ (by fun_prop) fun ξ => ?_)
  intro h0
  have hge := denom2_norm_ge hz ξ
  rw [h0, norm_zero] at hge
  have : |z.re| < 1 := hz
  nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]

open Classical in
private noncomputable def R0_1 (z : ℂ) : L2 →L[ℂ] L2 :=
  if hz : z ∈ stripΩ then
    fmOp (m1 z) (continuous_m1 hz).aestronglyMeasurable
      (C := (1 - |z.re|)⁻¹) (by have : |z.re| < 1 := hz; positivity) (norm_m1_le hz)
  else 0

open Classical in
private noncomputable def R0_2 (z : ℂ) : L2 →L[ℂ] L2 :=
  if hz : z ∈ stripΩ then
    fmOp (m2 z) (continuous_m2 hz).aestronglyMeasurable
      (C := (1 - |z.re|)⁻¹) (by have : |z.re| < 1 := hz; positivity) (norm_m2_le hz)
  else 0

private noncomputable def R0 (z : ℂ) : H →L[ℂ] H :=
  (R0_1 z).prodMap (R0_2 z)

private lemma hasDerivAt_R0_1 {z : ℂ} (hz : z ∈ stripΩ) :
    HasDerivAt R0_1
      (fmOp (fun ξ => (m1 z ξ) ^ 2) ((continuous_m1 hz).pow 2).aestronglyMeasurable
        (C := (1 - |z.re|)⁻¹ ^ 2) (by have : |z.re| < 1 := hz; positivity)
        (fun ξ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_m1_le hz ξ) 2))
      z := by
  let δ : ℝ := 1 - |z.re|
  have hδ : 0 < δ := by change |z.re| < 1 at hz; dsimp [δ]; linarith
  let D : L2 →L[ℂ] L2 :=
    fmOp (fun ξ => (m1 z ξ) ^ 2) ((continuous_m1 hz).pow 2).aestronglyMeasurable
      (C := (1 - |z.re|)⁻¹ ^ 2) (by positivity)
      (fun ξ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_m1_le hz ξ) 2)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have hbound : Tendsto (fun t : ℂ => ‖t‖ * (2 / δ) ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℂ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    simpa using h1.mul_const ((2 / δ) ^ 3)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ))] with t ht_ne ht_ball
  have ht_lt : ‖t‖ < δ / 2 := by simpa [Metric.mem_ball] using ht_ball
  have hzt : z + t ∈ stripΩ := by
    change |(z + t).re| < 1
    have h1 : |(z + t).re| ≤ |z.re| + |t.re| := by simpa using abs_add_le z.re t.re
    have h2 : |t.re| ≤ ‖t‖ := Complex.abs_re_le_norm t
    dsimp [δ] at ht_lt; linarith
  have hδt : δ / 2 ≤ 1 - |(z + t).re| := by
    have h1 : |(z + t).re| ≤ |z.re| + |t.re| := by simpa using abs_add_le z.re t.re
    have h2 : |t.re| ≤ ‖t‖ := Complex.abs_re_le_norm t
    dsimp [δ] at *; linarith
  have hnorm_t : ∀ ξ : R3, ‖m1 (z + t) ξ‖ ≤ 2 / δ := fun ξ =>
    (norm_m1_le hzt ξ).trans (by
      rw [show (2 : ℝ) / δ = (δ / 2)⁻¹ by field_simp [hδ.ne']]
      exact inv_anti₀ (half_pos hδ) hδt)
  have hnorm_z : ∀ ξ : R3, ‖m1 z ξ‖ ≤ 2 / δ := fun ξ =>
    (norm_m1_le hz ξ).trans (by
      rw [show (2 : ℝ) / δ = (δ / 2)⁻¹ by field_simp [hδ.ne']]
      exact inv_anti₀ (half_pos hδ) (by linarith))
  have hdiff_pt : ∀ ξ : R3,
      t⁻¹ * (m1 (z + t) ξ - m1 z ξ) - (m1 z ξ) ^ 2 = t * m1 (z + t) ξ * (m1 z ξ) ^ 2 := fun ξ => by
    have ha1 : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z) ≠ 0 := by
      intro h0; have := denom1_norm_ge hz ξ; rw [h0, norm_zero] at this
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
    have ha2 : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - (z + t)) ≠ 0 := by
      intro h0; have := denom1_norm_ge hzt ξ; rw [h0, norm_zero] at this
      have : |(z + t).re| < 1 := hzt
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
    dsimp [m1]
    have ht0 : t ≠ 0 := ht_ne
    field_simp [ht0, ha1, ha2]
    ring
  have hop_eq : t⁻¹ • (R0_1 (z + t) - R0_1 z) - D =
      fmOp (fun ξ => t * m1 (z + t) ξ * (m1 z ξ) ^ 2)
        ((continuous_const.mul (continuous_m1 hzt)).mul ((continuous_m1 hz).pow 2)).aestronglyMeasurable
        (by positivity : 0 ≤ ‖t‖ * (2 / δ) ^ 3)
        (fun ξ => by
          rw [norm_mul, norm_mul, norm_pow]
          calc
            ‖t‖ * ‖m1 (z + t) ξ‖ * ‖m1 z ξ‖ ^ 2 ≤ ‖t‖ * (2 / δ) * (2 / δ) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_t ξ) (norm_nonneg t))
                (pow_le_pow_left₀ (norm_nonneg _) (hnorm_z ξ) 2) (sq_nonneg _) (by positivity)
            _ = ‖t‖ * (2 / δ) ^ 3 := by ring) := by
    ext1 u
    simp only [R0_1, D, dif_pos hz, dif_pos hzt, sub_apply, smul_apply, fmOp,
      ContinuousLinearMap.comp_apply]
    rw [← map_sub fourierInvCLM, ← map_smul fourierInvCLM, ← map_sub fourierInvCLM]
    congr 1
    refine Lp.ext ?_
    filter_upwards [
      Lp.coeFn_sub (t⁻¹ • (mulOp (m1 (z + t)) _ _ _ (fourierCLM u) - mulOp (m1 z) _ _ _ (fourierCLM u)))
        (mulOp (fun ξ => (m1 z ξ) ^ 2) _ _ _ (fourierCLM u)),
      Lp.coeFn_smul t⁻¹ (mulOp (m1 (z + t)) _ _ _ (fourierCLM u) - mulOp (m1 z) _ _ _ (fourierCLM u)),
      Lp.coeFn_sub (mulOp (m1 (z + t)) _ _ _ (fourierCLM u)) (mulOp (m1 z) _ _ _ (fourierCLM u)),
      coeFn_mulOp (m1 (z + t)) _ _ _ (fourierCLM u),
      coeFn_mulOp (m1 z) _ _ _ (fourierCLM u),
      coeFn_mulOp (fun ξ => (m1 z ξ) ^ 2) _ _ _ (fourierCLM u),
      coeFn_mulOp (fun ξ => t * m1 (z + t) ξ * (m1 z ξ) ^ 2) _ _ _ (fourierCLM u)]
      with ξ h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7, smul_eq_mul]
    rw [← hdiff_pt ξ]; ring
  rw [hop_eq]
  exact norm_fmOp_le _ _ _ _

private lemma hasDerivAt_R0_2 {z : ℂ} (hz : z ∈ stripΩ) :
    HasDerivAt R0_2
      (fmOp (fun ξ => (m2 z ξ) ^ 2) ((continuous_m2 hz).pow 2).aestronglyMeasurable
        (C := (1 - |z.re|)⁻¹ ^ 2) (by have : |z.re| < 1 := hz; positivity)
        (fun ξ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_m2_le hz ξ) 2))
      z := by
  let δ : ℝ := 1 - |z.re|
  have hδ : 0 < δ := by change |z.re| < 1 at hz; dsimp [δ]; linarith
  let D : L2 →L[ℂ] L2 :=
    fmOp (fun ξ => (m2 z ξ) ^ 2) ((continuous_m2 hz).pow 2).aestronglyMeasurable
      (C := (1 - |z.re|)⁻¹ ^ 2) (by positivity)
      (fun ξ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_m2_le hz ξ) 2)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have hbound : Tendsto (fun t : ℂ => ‖t‖ * (2 / δ) ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℂ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    simpa using h1.mul_const ((2 / δ) ^ 3)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (half_pos hδ))] with t ht_ne ht_ball
  have ht_lt : ‖t‖ < δ / 2 := by simpa [Metric.mem_ball] using ht_ball
  have hzt : z + t ∈ stripΩ := by
    change |(z + t).re| < 1
    have h1 : |(z + t).re| ≤ |z.re| + |t.re| := by simpa using abs_add_le z.re t.re
    have h2 : |t.re| ≤ ‖t‖ := Complex.abs_re_le_norm t
    dsimp [δ] at ht_lt; linarith
  have hδt : δ / 2 ≤ 1 - |(z + t).re| := by
    have h1 : |(z + t).re| ≤ |z.re| + |t.re| := by simpa using abs_add_le z.re t.re
    have h2 : |t.re| ≤ ‖t‖ := Complex.abs_re_le_norm t
    dsimp [δ] at *; linarith
  have hnorm_t : ∀ ξ : R3, ‖m2 (z + t) ξ‖ ≤ 2 / δ := fun ξ =>
    (norm_m2_le hzt ξ).trans (by
      rw [show (2 : ℝ) / δ = (δ / 2)⁻¹ by field_simp [hδ.ne']]
      exact inv_anti₀ (half_pos hδ) hδt)
  have hnorm_z : ∀ ξ : R3, ‖m2 z ξ‖ ≤ 2 / δ := fun ξ =>
    (norm_m2_le hz ξ).trans (by
      rw [show (2 : ℝ) / δ = (δ / 2)⁻¹ by field_simp [hδ.ne']]
      exact inv_anti₀ (half_pos hδ) (by linarith))
  have hdiff_pt : ∀ ξ : R3,
      t⁻¹ * (m2 (z + t) ξ - m2 z ξ) - (m2 z ξ) ^ 2 = t * m2 (z + t) ξ * (m2 z ξ) ^ 2 := fun ξ => by
    have ha1 : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z) ≠ 0 := by
      intro h0; have := denom2_norm_ge hz ξ; rw [h0, norm_zero] at this
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
    have ha2 : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + (z + t)) ≠ 0 := by
      intro h0; have := denom2_norm_ge hzt ξ; rw [h0, norm_zero] at this
      have : |(z + t).re| < 1 := hzt
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
    dsimp [m2]
    have ht0 : t ≠ 0 := ht_ne
    field_simp [ht0, ha1, ha2]
    ring
  have hop_eq : t⁻¹ • (R0_2 (z + t) - R0_2 z) - D =
      fmOp (fun ξ => t * m2 (z + t) ξ * (m2 z ξ) ^ 2)
        ((continuous_const.mul (continuous_m2 hzt)).mul ((continuous_m2 hz).pow 2)).aestronglyMeasurable
        (by positivity : 0 ≤ ‖t‖ * (2 / δ) ^ 3)
        (fun ξ => by
          rw [norm_mul, norm_mul, norm_pow]
          calc
            ‖t‖ * ‖m2 (z + t) ξ‖ * ‖m2 z ξ‖ ^ 2 ≤ ‖t‖ * (2 / δ) * (2 / δ) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_t ξ) (norm_nonneg t))
                (pow_le_pow_left₀ (norm_nonneg _) (hnorm_z ξ) 2) (sq_nonneg _) (by positivity)
            _ = ‖t‖ * (2 / δ) ^ 3 := by ring) := by
    ext1 u
    simp only [R0_2, D, dif_pos hz, dif_pos hzt, sub_apply, smul_apply, fmOp,
      ContinuousLinearMap.comp_apply]
    rw [← map_sub fourierInvCLM, ← map_smul fourierInvCLM, ← map_sub fourierInvCLM]
    congr 1
    refine Lp.ext ?_
    filter_upwards [
      Lp.coeFn_sub (t⁻¹ • (mulOp (m2 (z + t)) _ _ _ (fourierCLM u) - mulOp (m2 z) _ _ _ (fourierCLM u)))
        (mulOp (fun ξ => (m2 z ξ) ^ 2) _ _ _ (fourierCLM u)),
      Lp.coeFn_smul t⁻¹ (mulOp (m2 (z + t)) _ _ _ (fourierCLM u) - mulOp (m2 z) _ _ _ (fourierCLM u)),
      Lp.coeFn_sub (mulOp (m2 (z + t)) _ _ _ (fourierCLM u)) (mulOp (m2 z) _ _ _ (fourierCLM u)),
      coeFn_mulOp (m2 (z + t)) _ _ _ (fourierCLM u),
      coeFn_mulOp (m2 z) _ _ _ (fourierCLM u),
      coeFn_mulOp (fun ξ => (m2 z ξ) ^ 2) _ _ _ (fourierCLM u),
      coeFn_mulOp (fun ξ => t * m2 (z + t) ξ * (m2 z ξ) ^ 2) _ _ _ (fourierCLM u)]
      with ξ h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7, smul_eq_mul]
    rw [← hdiff_pt ξ]; ring
  rw [hop_eq]
  exact norm_fmOp_le _ _ _ _

private lemma differentiableOn_R0 : DifferentiableOn ℂ R0 stripΩ := by
  intro z hz
  have h1 := (hasDerivAt_R0_1 hz).differentiableAt
  have h2 := (hasDerivAt_R0_2 hz).differentiableAt
  have hprod : R0 = fun w =>
      (ContinuousLinearMap.inl ℂ L2 L2).comp ((R0_1 w).comp (ContinuousLinearMap.fst ℂ L2 L2)) +
      (ContinuousLinearMap.inr ℂ L2 L2).comp ((R0_2 w).comp (ContinuousLinearMap.snd ℂ L2 L2)) := by
    ext w u <;> simp [R0]
  rw [hprod]
  have hd1 : DifferentiableAt ℂ (fun w =>
      (ContinuousLinearMap.inl ℂ L2 L2).comp ((R0_1 w).comp (ContinuousLinearMap.fst ℂ L2 L2))) z :=
    ((ContinuousLinearMap.compL ℂ H L2 H (ContinuousLinearMap.inl ℂ L2 L2)).differentiableAt.comp z
      (((ContinuousLinearMap.compL ℂ H L2 L2).flip (ContinuousLinearMap.fst ℂ L2 L2)).differentiableAt.comp z h1))
  have hd2 : DifferentiableAt ℂ (fun w =>
      (ContinuousLinearMap.inr ℂ L2 L2).comp ((R0_2 w).comp (ContinuousLinearMap.snd ℂ L2 L2))) z :=
    ((ContinuousLinearMap.compL ℂ H L2 H (ContinuousLinearMap.inr ℂ L2 L2)).differentiableAt.comp z
      (((ContinuousLinearMap.compL ℂ H L2 L2).flip (ContinuousLinearMap.snd ℂ L2 L2)).differentiableAt.comp z h2))
  exact (hd1.add hd2).differentiableWithinAt

private noncomputable def phiSqOp (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) : L2 →L[ℂ] L2 :=
  mulOp (fun x => ((φ x : ℂ) ^ 2)) ((Complex.continuous_ofReal.comp hφ_c).pow 2).aestronglyMeasurable
    (sq_nonneg C) (fun x => by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2)

private lemma coeFn_phiSqOp (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) (u : L2) :
    (phiSqOp φ hφ_c hbd u : R3 → ℂ) =ᵐ[volume] fun x => ((φ x : ℂ) ^ 2) * u x :=
  coeFn_mulOp _ _ _ _ u

private noncomputable def VOp (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) : H →L[ℂ] H :=
  let P := phiSqOp φ hφ_c hbd
  (ContinuousLinearMap.inl ℂ L2 L2).comp
      (((-2 : ℂ) • P).comp (ContinuousLinearMap.fst ℂ L2 L2) +
       ((-1 : ℂ) • P).comp (ContinuousLinearMap.snd ℂ L2 L2)) +
  (ContinuousLinearMap.inr ℂ L2 L2).comp
      (P.comp (ContinuousLinearMap.fst ℂ L2 L2) +
       ((2 : ℂ) • P).comp (ContinuousLinearMap.snd ℂ L2 L2))

private lemma norm_VOp_le (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) :
    ‖VOp φ hφ_c hbd‖ ≤ 3 * C ^ 2 := by
  let P := phiSqOp φ hφ_c hbd
  have hP : ‖P‖ ≤ C ^ 2 := norm_mulOp_le _ _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hV : VOp φ hφ_c hbd u =
      (((-2 : ℂ) • P u.1) + ((-1 : ℂ) • P u.2), P u.1 + ((2 : ℂ) • P u.2)) := by
    ext1 <;> simp [VOp, P]
  rw [hV, Prod.norm_def, Prod.norm_def]
  have h1 : ‖((-2 : ℂ) • P u.1) + ((-1 : ℂ) • P u.2)‖ ≤ 3 * C ^ 2 * max ‖u.1‖ ‖u.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, norm_neg, norm_one, one_mul]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    have ha : ‖P u.1‖ ≤ C ^ 2 * max ‖u.1‖ ‖u.2‖ :=
      (P.le_opNorm u.1).trans (mul_le_mul hP (le_max_left _ _) (norm_nonneg _) (sq_nonneg C))
    have hb : ‖P u.2‖ ≤ C ^ 2 * max ‖u.1‖ ‖u.2‖ :=
      (P.le_opNorm u.2).trans (mul_le_mul hP (le_max_right _ _) (norm_nonneg _) (sq_nonneg C))
    linarith
  have h2 : ‖P u.1 + ((2 : ℂ) • P u.2)‖ ≤ 3 * C ^ 2 * max ‖u.1‖ ‖u.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    have ha : ‖P u.1‖ ≤ C ^ 2 * max ‖u.1‖ ‖u.2‖ :=
      (P.le_opNorm u.1).trans (mul_le_mul hP (le_max_left _ _) (norm_nonneg _) (sq_nonneg C))
    have hb : ‖P u.2‖ ≤ C ^ 2 * max ‖u.1‖ ‖u.2‖ :=
      (P.le_opNorm u.2).trans (mul_le_mul hP (le_max_right _ _) (norm_nonneg _) (sq_nonneg C))
    linarith
  exact max_le h1 h2

private noncomputable def KOp (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) (z : ℂ) : H →L[ℂ] H :=
  (VOp φ hφ_c hbd).comp (R0 z)

private lemma differentiableOn_KOp (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) :
    DifferentiableOn ℂ (KOp φ hφ_c hbd) stripΩ := fun z hz =>
  (ContinuousLinearMap.compL ℂ H H H (VOp φ hφ_c hbd)).differentiableAt.comp_differentiableWithinAt z
    (differentiableOn_R0 z hz)

private lemma norm_R0_imag_le (σ : ℝ) :
    ‖R0 (I * (σ : ℂ))‖ ≤ (Real.sqrt (1 + σ ^ 2))⁻¹ := by
  have hz : I * (σ : ℂ) ∈ stripΩ := by change |(I * (σ : ℂ)).re| < 1; simp
  have hsqrt_pos : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm1_bd : ∀ ξ : R3, ‖m1 (I * (σ : ℂ)) ξ‖ ≤ (Real.sqrt (1 + σ ^ 2))⁻¹ := fun ξ => by
    dsimp [m1]; rw [norm_inv]
    refine inv_anti₀ hsqrt_pos ?_
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      zero_mul, one_mul, sub_zero, zero_add, sub_self]
    have ha : (1 : ℝ) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (sq_nonneg ‖ξ‖)]
    nlinarith
  have hm2_bd : ∀ ξ : R3, ‖m2 (I * (σ : ℂ)) ξ‖ ≤ (Real.sqrt (1 + σ ^ 2))⁻¹ := fun ξ => by
    dsimp [m2]; rw [norm_neg, norm_inv]
    refine inv_anti₀ hsqrt_pos ?_
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      zero_mul, one_mul, sub_zero, zero_add, add_zero]
    have ha : (1 : ℝ) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2) (sq_nonneg ‖ξ‖)]
    nlinarith
  have h1_le : ‖R0_1 (I * (σ : ℂ))‖ ≤ (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    have heq : R0_1 (I * (σ : ℂ)) = fmOp (m1 (I * (σ : ℂ))) (continuous_m1 hz).aestronglyMeasurable
        (inv_nonneg.mpr hsqrt_pos.le) hm1_bd := by
      ext1 u; simp only [R0_1, dif_pos hz, fmOp, ContinuousLinearMap.comp_apply]
      congr 1
    rw [heq]; exact norm_fmOp_le _ _ _ _
  have h2_le : ‖R0_2 (I * (σ : ℂ))‖ ≤ (Real.sqrt (1 + σ ^ 2))⁻¹ := by
    have heq : R0_2 (I * (σ : ℂ)) = fmOp (m2 (I * (σ : ℂ))) (continuous_m2 hz).aestronglyMeasurable
        (inv_nonneg.mpr hsqrt_pos.le) hm2_bd := by
      ext1 u; simp only [R0_2, dif_pos hz, fmOp, ContinuousLinearMap.comp_apply]
      congr 1
    rw [heq]; exact norm_fmOp_le _ _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsqrt_pos.le) fun u => ?_
  have hR0u : R0 (I * (σ : ℂ)) u = (R0_1 (I * (σ : ℂ)) u.1, R0_2 (I * (σ : ℂ)) u.2) := by
    ext1 <;> simp [R0]
  rw [hR0u, Prod.norm_def, Prod.norm_def]
  exact max_le
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1_le (le_max_left _ _) (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h2_le (le_max_right _ _) (norm_nonneg _) (by positivity)))

private lemma norm_KOp_imag_le (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) (σ : ℝ) :
    ‖KOp φ hφ_c hbd (I * (σ : ℂ))‖ ≤ (3 * C ^ 2) * (Real.sqrt (1 + σ ^ 2))⁻¹ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_VOp_le φ hφ_c hbd) (norm_R0_imag_le σ) (norm_nonneg _) (by positivity))

private lemma imagEigenvalue_imp_not_injective (φ : R3 → ℝ) (hφ_c : Continuous φ) {C : ℝ}
    (hbd : ∀ x, |φ x| ≤ C) {σ : ℝ} (heig : IsImagEigenvalue φ σ) :
    ¬ Function.Injective (ContinuousLinearMap.id ℂ H + KOp φ hφ_c hbd (I * (σ : ℂ))) := by
  rcases heig with ⟨f₁, f₂, lap₁, lap₂, h1, h2, hnz, heq1, heq2⟩
  have hf1 : MemLp f₁ 2 volume := h1.1
  have hf2 : MemLp f₂ 2 volume := h2.1
  have hl1 : MemLp lap₁ 2 volume := memLp_lap_of_memH2 h1
  have hl2 : MemLp lap₂ 2 volume := memLp_lap_of_memH2 h2
  let f1L : L2 := hf1.toLp f₁
  let f2L : L2 := hf2.toLp f₂
  let fL : H := (f1L, f2L)
  let gL : H := - VOp φ hφ_c hbd fL
  have hfL_ne : fL ≠ 0 := by
    intro h0
    have h01 : f1L = 0 := congrArg Prod.fst h0
    have h02 : f2L = 0 := congrArg Prod.snd h0
    apply hnz
    refine ⟨?_, ?_⟩
    · refine hf1.coeFn_toLp.symm.trans ?_
      change (f1L : R3 → ℂ) =ᵐ[volume] 0
      rw [h01]; exact Lp.coeFn_zero ℂ 2 volume
    · refine hf2.coeFn_toLp.symm.trans ?_
      change (f2L : R3 → ℂ) =ᵐ[volume] 0
      rw [h02]; exact Lp.coeFn_zero ℂ 2 volume
  have hz : I * (σ : ℂ) ∈ stripΩ := by change |(I * (σ : ℂ)).re| < 1; simp
  have hR0_g1 : R0_1 (I * (σ : ℂ)) gL.1 = f1L := by
    have hg1_eq : gL.1 = -(hl1.toLp lap₁) + ((1 - I * (σ : ℂ)) • f1L) := by
      refine Lp.ext ?_
      let P := phiSqOp φ hφ_c hbd
      have hg1_def : gL.1 = -(((-2 : ℂ) • P f1L) + ((-1 : ℂ) • P f2L)) := by
        simp [gL, VOp, P, fL]
      rw [hg1_def]
      filter_upwards [
        Lp.coeFn_neg (((-2 : ℂ) • P f1L) + ((-1 : ℂ) • P f2L)),
        Lp.coeFn_add ((-2 : ℂ) • P f1L) ((-1 : ℂ) • P f2L),
        Lp.coeFn_smul (-2 : ℂ) (P f1L), Lp.coeFn_smul (-1 : ℂ) (P f2L),
        coeFn_phiSqOp φ hφ_c hbd f1L, coeFn_phiSqOp φ hφ_c hbd f2L,
        Lp.coeFn_add (-(hl1.toLp lap₁)) ((1 - I * (σ : ℂ)) • f1L),
        Lp.coeFn_neg (hl1.toLp lap₁), Lp.coeFn_smul (1 - I * (σ : ℂ)) f1L,
        hf1.coeFn_toLp, hf2.coeFn_toLp, hl1.coeFn_toLp, heq1]
        with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hx
      rw [a1, Pi.neg_apply, a2, Pi.add_apply, a3, Pi.smul_apply, a4, Pi.smul_apply,
        a5, a6, a7, Pi.add_apply, a8, Pi.neg_apply, a9, Pi.smul_apply, a10, a11, a12]
      simp only [smul_eq_mul]
      linear_combination -hx
    have hFg1 : (fourierCLM gL.1 : R3 → ℂ) =ᵐ[volume]
        fun ξ => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - I * (σ : ℂ)) * (fourierCLM f1L : R3 → ℂ) ξ := by
      rw [hg1_eq, map_add fourierCLM, map_neg fourierCLM, map_smul fourierCLM]
      filter_upwards [Lp.coeFn_add (-fourierCLM (hl1.toLp lap₁)) ((1 - I * (σ : ℂ)) • fourierCLM f1L),
        Lp.coeFn_neg (fourierCLM (hl1.toLp lap₁)), Lp.coeFn_smul (1 - I * (σ : ℂ)) (fourierCLM f1L),
        fourier_laplacian_ae_eq h1] with ξ b1 b2 b3 b4
      rw [b1, Pi.add_apply, b2, Pi.neg_apply, b3, Pi.smul_apply, smul_eq_mul, b4]
      push_cast; ring
    have hmul_eq : mulOp (m1 (I * (σ : ℂ))) (continuous_m1 hz).aestronglyMeasurable
        (by have : |(I * (σ : ℂ)).re| < 1 := hz; positivity) (norm_m1_le hz) (fourierCLM gL.1) = fourierCLM f1L := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulOp (m1 (I * (σ : ℂ))) _ _ _ (fourierCLM gL.1), hFg1] with ξ c1 c2
      rw [c1, c2]
      have hne : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - I * (σ : ℂ)) ≠ 0 := by
        intro h0; have := denom1_norm_ge hz ξ; rw [h0, norm_zero] at this
        have : |(I * (σ : ℂ)).re| < 1 := hz; nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
      dsimp [m1]; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    simp only [R0_1, dif_pos hz, fmOp, ContinuousLinearMap.comp_apply]
    rw [hmul_eq, fourierInvCLM_fourierCLM]
  have hR0_g2 : R0_2 (I * (σ : ℂ)) gL.2 = f2L := by
    have hg2_eq : gL.2 = hl2.toLp lap₂ + ((-1 - I * (σ : ℂ)) • f2L) := by
      refine Lp.ext ?_
      let P := phiSqOp φ hφ_c hbd
      have hg2_def : gL.2 = -(P f1L + ((2 : ℂ) • P f2L)) := by
        simp [gL, VOp, P, fL]
      rw [hg2_def]
      filter_upwards [
        Lp.coeFn_neg (P f1L + ((2 : ℂ) • P f2L)),
        Lp.coeFn_add (P f1L) ((2 : ℂ) • P f2L),
        Lp.coeFn_smul (2 : ℂ) (P f2L),
        coeFn_phiSqOp φ hφ_c hbd f1L, coeFn_phiSqOp φ hφ_c hbd f2L,
        Lp.coeFn_add (hl2.toLp lap₂) ((-1 - I * (σ : ℂ)) • f2L),
        Lp.coeFn_smul (-1 - I * (σ : ℂ)) f2L,
        hf1.coeFn_toLp, hf2.coeFn_toLp, hl2.coeFn_toLp, heq2]
        with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hx
      rw [a1, Pi.neg_apply, a2, Pi.add_apply, a3, Pi.smul_apply, a4, a5,
        a6, Pi.add_apply, a7, Pi.smul_apply, a8, a9, a10]
      simp only [smul_eq_mul]
      linear_combination -hx
    have hFg2 : (fourierCLM gL.2 : R3 → ℂ) =ᵐ[volume]
        fun ξ => -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + I * (σ : ℂ)) * (fourierCLM f2L : R3 → ℂ) ξ := by
      rw [hg2_eq, map_add fourierCLM, map_smul fourierCLM]
      filter_upwards [Lp.coeFn_add (fourierCLM (hl2.toLp lap₂)) ((-1 - I * (σ : ℂ)) • fourierCLM f2L),
        Lp.coeFn_smul (-1 - I * (σ : ℂ)) (fourierCLM f2L),
        fourier_laplacian_ae_eq h2] with ξ b1 b2 b3
      rw [b1, Pi.add_apply, b2, Pi.smul_apply, smul_eq_mul, b3]
      push_cast; ring
    have hmul_eq : mulOp (m2 (I * (σ : ℂ))) (continuous_m2 hz).aestronglyMeasurable
        (by have : |(I * (σ : ℂ)).re| < 1 := hz; positivity) (norm_m2_le hz) (fourierCLM gL.2) = fourierCLM f2L := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulOp (m2 (I * (σ : ℂ))) _ _ _ (fourierCLM gL.2), hFg2] with ξ c1 c2
      rw [c1, c2]
      have hne : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + I * (σ : ℂ)) ≠ 0 := by
        intro h0; have := denom2_norm_ge hz ξ; rw [h0, norm_zero] at this
        have : |(I * (σ : ℂ)).re| < 1 := hz; nlinarith [sq_nonneg ‖ξ‖, sq_nonneg Real.pi]
      dsimp [m2]; field_simp [hne]
    simp only [R0_2, dif_pos hz, fmOp, ContinuousLinearMap.comp_apply]
    rw [hmul_eq, fourierInvCLM_fourierCLM]
  have hR0_g : R0 (I * (σ : ℂ)) gL = fL := Prod.ext hR0_g1 hR0_g2
  have hgL_ne : gL ≠ 0 := by
    intro hg0; apply hfL_ne; rw [← hR0_g, hg0, map_zero]
  have hker : (ContinuousLinearMap.id ℂ H + KOp φ hφ_c hbd (I * (σ : ℂ))) gL = 0 := by
    simp only [add_apply, ContinuousLinearMap.id_apply, KOp,
      ContinuousLinearMap.comp_apply, hR0_g]
    dsimp [gL]; exact neg_add_cancel _
  intro hinj
  exact hgL_ne (hinj (hker.trans (map_zero _).symm))

/-! ### Section 4: Finite-Rank Norm Approximation of $K(z)$ via Exponential Taylor Polynomials -/

private lemma fourierInv_L2_eq_integral {v : R3 → ℂ} (hv1 : Integrable v volume) (hv2 : MemLp v 2 volume) :
    (fourierInvCLM (hv2.toLp v) : R3 → ℂ) =ᵐ[volume]
      fun x => ∫ ξ : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * v ξ := by
  let F : R3 → ℂ := fun x => ∫ ξ : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * v ξ
  have hF_bd : ∀ x : R3, ‖F x‖ ≤ ∫ ξ : R3, ‖v ξ‖ := fun x => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (2 * Real.pi * I * inner ℝ ξ x)‖ = 1 := by
      have : (2 * ↑Real.pi * I * ↑(inner ℝ ξ x) : ℂ) = ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]
  have hF_meas : AEStronglyMeasurable F volume := by
    have hcont : Continuous F := by
      refine continuous_of_dominated (bound := fun ξ => ‖v ξ‖) ?_ ?_ hv1.norm ?_
      · intro x
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
          hv1.aestronglyMeasurable
      · intro x; refine ae_of_all _ fun ξ => ?_
        rw [norm_mul]
        have : (2 * ↑Real.pi * I * ↑(inner ℝ ξ x) : ℂ) = ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
      · refine ae_of_all _ fun ξ => ?_
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const
    exact hcont.aestronglyMeasurable
  let w : R3 → ℂ := fun x => (fourierInvCLM (hv2.toLp v) : R3 → ℂ) x - F x
  have hw_loc : ∀ R : ℝ, 0 < R → MemLp ((Metric.ball (0 : R3) R).indicator w) 2 volume := by
    intro R _
    have h1 : MemLp ((Metric.ball (0 : R3) R).indicator (fourierInvCLM (hv2.toLp v) : R3 → ℂ)) 2 volume :=
      (Lp.memLp _).indicator Metric.isOpen_ball.measurableSet
    have h2 : MemLp ((Metric.ball (0 : R3) R).indicator F) 2 volume := by
      have hfin : volume (Metric.ball (0 : R3) R) < ⊤ := MeasureTheory.measure_ball_lt_top
      have hconst : MemLp ((Metric.ball (0 : R3) R).indicator (fun _ : R3 => ((∫ ξ : R3, ‖v ξ‖ : ℝ) : ℂ))) 2 volume :=
        memLp_indicator_const 2 Metric.isOpen_ball.measurableSet _ (Or.inr hfin.ne)
      refine hconst.mono (hF_meas.indicator Metric.isOpen_ball.measurableSet) (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : R3) R
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hF_bd x
      · simp [hx]
    have hsub : (Metric.ball (0 : R3) R).indicator w =
        (Metric.ball (0 : R3) R).indicator (fourierInvCLM (hv2.toLp v) : R3 → ℂ) -
        (Metric.ball (0 : R3) R).indicator F := by
      ext x; by_cases hx : x ∈ Metric.ball (0 : R3) R <;> simp [w, hx]
    rw [hsub]; exact h1.sub h2
  have hw_orth : ∀ g : 𝓢(R3, ℂ), ∫ x : R3, g x * w x = 0 := by
    intro g
    have hi1 : Integrable (fun x : R3 => g x * (fourierInvCLM (hv2.toLp v) : R3 → ℂ) x) volume :=
      integrable_mul_of_memLp_two (g.memLp 2 volume) (Lp.memLp _)
    have hi2 : Integrable (fun x : R3 => g x * F x) volume :=
      (g.integrable.norm.const_mul (∫ ξ : R3, ‖v ξ‖)).mono'
        (g.continuous.aestronglyMeasurable.mul hF_meas)
        (ae_of_all _ fun x => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hF_bd x) (norm_nonneg _))
    have hsplit : (fun x => g x * w x) =
        fun x => g x * (fourierInvCLM (hv2.toLp v) : R3 → ℂ) x - g x * F x := by
      ext x; dsimp [w]; ring
    rw [hsplit, integral_sub hi1 hi2]
    have hL : (∫ x : R3, g x * (fourierInvCLM (hv2.toLp v) : R3 → ℂ) x) =
        ∫ ξ : R3, (𝓕⁻ g) ξ * v ξ := by
      have h1 : (∫ x : R3, g x * (fourierInvCLM (hv2.toLp v) : R3 → ℂ) x) =
          ((fourierInvCLM (hv2.toLp v) : L2) : 𝓢'(R3, ℂ)) g := by
        rw [Lp.toTemperedDistribution_apply]; rfl
      rw [h1, fourierInvCLM_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
        TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hv2.coeFn_toLp] with ξ hξ
      rw [hξ, smul_eq_mul]
    have hR : (∫ ξ : R3, (𝓕⁻ g) ξ * v ξ) = ∫ x : R3, g x * F x := by
      have hprod_int : Integrable (fun p : R3 × R3 =>
          Complex.exp (2 * Real.pi * I * inner ℝ p.1 p.2) * (g p.2 * v p.1)) (volume.prod volume) := by
        have hdom : Integrable (fun p : R3 × R3 => ‖v p.1‖ * ‖g p.2‖) (volume.prod volume) :=
          hv1.norm.mul_prod g.integrable.norm
        have hmeas : AEStronglyMeasurable (fun p : R3 × R3 =>
            Complex.exp (2 * Real.pi * I * inner ℝ p.1 p.2) * (g p.2 * v p.1)) (volume.prod volume) :=
          ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))).aestronglyMeasurable.mul
            ((g.continuous.comp continuous_snd).aestronglyMeasurable.mul hv1.aestronglyMeasurable.comp_fst))
        refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
        rw [norm_mul, norm_mul]
        have : (2 * ↑Real.pi * I * ↑(inner ℝ p.1 p.2) : ℂ) = ((2 * Real.pi * inner ℝ p.1 p.2 : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      have h1 : (∫ ξ : R3, (𝓕⁻ g) ξ * v ξ) =
          ∫ ξ : R3, ∫ x : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * (g x * v ξ) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_comm]
        push_cast; ring
      have h2 : (∫ x : R3, g x * F x) =
          ∫ x : R3, ∫ ξ : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * (g x * v ξ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp [F]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
      rw [h1, h2, integral_integral_swap hprod_int]
    rw [hL, hR, sub_self]
  filter_upwards [ae_eq_zero_of_forall_schwartz hw_loc hw_orth] with x hx
  exact sub_eq_zero.mp hx

private lemma approx_mul_fmOp_finRank
    {g h : R3 → ℂ} {Mg Mh : ℝ} (hMg : 0 ≤ Mg) (hMh : 0 ≤ Mh)
    (hg_m : AEStronglyMeasurable g volume) (hh_m : AEStronglyMeasurable h volume)
    (hg_bd : ∀ x, ‖g x‖ ≤ Mg) (hh_bd : ∀ ξ, ‖h ξ‖ ≤ Mh)
    (hg_van : ∀ δ > 0, ∃ R > 0, ∀ x : R3, R ≤ ‖x‖ → ‖g x‖ ≤ δ)
    (hh_van : ∀ δ > 0, ∃ S > 0, ∀ ξ : R3, S ≤ ‖ξ‖ → ‖h ξ‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → L2) (w : Fin N → (L2 →L[ℂ] ℂ)),
      ‖(mulOp g hg_m hMg hg_bd).comp (fmOp h hh_m hMh hh_bd) -
        ∑ j : Fin N, (w j).smulRight (v j)‖ < ε := by
  let T : L2 →L[ℂ] L2 := (mulOp g hg_m hMg hg_bd).comp (fmOp h hh_m hMh hh_bd)
  obtain ⟨R, hR_pos, hR_bd⟩ := hg_van (ε / (4 * (Mh + 1))) (by positivity)
  obtain ⟨S, hS_pos, hS_bd⟩ := hh_van (ε / (4 * (Mg + 1))) (by positivity)
  let gR : R3 → ℂ := (Metric.ball (0 : R3) R).indicator g
  let hS : R3 → ℂ := (Metric.ball (0 : R3) S).indicator h
  have hgR_m : AEStronglyMeasurable gR volume := hg_m.indicator Metric.isOpen_ball.measurableSet
  have hhS_m : AEStronglyMeasurable hS volume := hh_m.indicator Metric.isOpen_ball.measurableSet
  have hgR_bd : ∀ x, ‖gR x‖ ≤ Mg := fun x => by
    dsimp only [gR]
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · rw [Set.indicator_of_mem hx]; exact hg_bd x
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hMg
  have hhS_bd : ∀ ξ, ‖hS ξ‖ ≤ Mh := fun ξ => by
    dsimp only [hS]
    by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
    · rw [Set.indicator_of_mem hξ]; exact hh_bd ξ
    · rw [Set.indicator_of_notMem hξ, norm_zero]; exact hMh
  let T1 : L2 →L[ℂ] L2 := (mulOp gR hgR_m hMg hgR_bd).comp (fmOp h hh_m hMh hh_bd)
  let T2 : L2 →L[ℂ] L2 := (mulOp gR hgR_m hMg hgR_bd).comp (fmOp hS hhS_m hMh hhS_bd)
  have hT_T1 : ‖T - T1‖ ≤ ε / 4 := by
    have hdiff_eq : T - T1 = (mulOp (g - gR) (hg_m.sub hgR_m) (by positivity : 0 ≤ ε / (4 * (Mh + 1)))
        (fun x => by
          by_cases hx : x ∈ Metric.ball (0 : R3) R
          · simp [gR, hx]; positivity
          · simp only [Pi.sub_apply, gR, Set.indicator_of_notMem hx, sub_zero]
            exact hR_bd x (by simpa [Metric.mem_ball] using hx))).comp (fmOp h hh_m hMh hh_bd) := by
      ext1 u
      simp only [T, T1, sub_apply, ContinuousLinearMap.comp_apply]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (mulOp g hg_m hMg hg_bd (fmOp h hh_m hMh hh_bd u))
          (mulOp gR hgR_m hMg hgR_bd (fmOp h hh_m hMh hh_bd u)),
        coeFn_mulOp g hg_m hMg hg_bd _, coeFn_mulOp gR hgR_m hMg hgR_bd _,
        coeFn_mulOp (g - gR) _ _ _ _] with x a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a3, a4, Pi.sub_apply]; ring
    rw [hdiff_eq]
    calc
      ‖_‖ ≤ (ε / (4 * (Mh + 1))) * Mh :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_mulOp_le _ _ _ _) (norm_fmOp_le _ _ _ _) (norm_nonneg _) (by positivity))
      _ ≤ (ε / (4 * (Mh + 1))) * (Mh + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [(by linarith : Mh + 1 ≠ 0)]
  have hT1_T2 : ‖T1 - T2‖ ≤ ε / 4 := by
    have hdiff_eq : T1 - T2 = (mulOp gR hgR_m hMg hgR_bd).comp
        (fmOp (h - hS) (hh_m.sub hhS_m) (by positivity : 0 ≤ ε / (4 * (Mg + 1)))
          (fun ξ => by
            by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
            · simp [hS, hξ]; positivity
            · simp only [Pi.sub_apply, hS, Set.indicator_of_notMem hξ, sub_zero]
              exact hS_bd ξ (by simpa [Metric.mem_ball] using hξ))) := by
      ext1 u
      simp only [T1, T2, sub_apply, ContinuousLinearMap.comp_apply, fmOp]
      rw [← map_sub (mulOp gR hgR_m hMg hgR_bd), ← map_sub fourierInvCLM]
      congr 2; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (mulOp h hh_m hMh hh_bd (fourierCLM u))
          (mulOp hS hhS_m hMh hhS_bd (fourierCLM u)),
        coeFn_mulOp h hh_m hMh hh_bd _, coeFn_mulOp hS hhS_m hMh hhS_bd _,
        coeFn_mulOp (h - hS) _ _ _ _] with ξ a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a3, a4, Pi.sub_apply]; ring
    rw [hdiff_eq]
    calc
      ‖_‖ ≤ Mg * (ε / (4 * (Mg + 1))) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_mulOp_le _ _ _ _) (norm_fmOp_le _ _ _ _) (norm_nonneg _) hMg)
      _ ≤ (Mg + 1) * (ε / (4 * (Mg + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp [(by linarith : Mg + 1 ≠ 0)]
  -- Approximate T2 via the K-th Taylor polynomial of exp(2πi ⟨ξ, x⟩) on B(0, R) × B(0, S)
  let A : ℝ := 2 * Real.pi * R * S
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hvolR_fin : volume (Metric.ball (0 : R3) R) < ⊤ := MeasureTheory.measure_ball_lt_top
  have hvolS_fin : volume (Metric.ball (0 : R3) S) < ⊤ := MeasureTheory.measure_ball_lt_top
  let vR : ℝ := Real.sqrt (volume (Metric.ball (0 : R3) R)).toReal
  let vS : ℝ := Real.sqrt (volume (Metric.ball (0 : R3) S)).toReal
  let C_fac : ℝ := (Mg * vR) * (Mh * vS) + 1
  have hCfac_pos : 0 < C_fac := by dsimp [C_fac, vR, vS]; positivity
  have hlim_tay : Tendsto (fun K : ℕ => A ^ K / (K.factorial : ℝ) * 2 * C_fac) atTop (𝓝 0) := by
    simpa using ((Real.summable_pow_div_factorial A).tendsto_atTop_zero.mul_const 2).mul_const C_fac
  obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hlim_tay (ε / 4) (by positivity))
  obtain ⟨K2, hK2⟩ := exists_nat_gt (2 * A)
  let K : ℕ := max K1 K2
  have hK_half : A / ((K.succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 2 * A < (K : ℝ) := lt_of_lt_of_le hK2 (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : (K : ℝ) ≤ ((K.succ : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ K)
    linarith
  have hK_err : A ^ K / (K.factorial : ℝ) * 2 * C_fac < ε / 4 := by
    have h := hK1 K (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let Idx : Type := Σ m : Fin K, (Fin m.1 → Fin 3)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let vFn : Idx → R3 → ℂ := fun p x =>
    ((2 * Real.pi * I) ^ p.1.1 / (p.1.1.factorial : ℂ)) * gR x * ∏ t : Fin p.1.1, (x (p.2 t) : ℂ)
  have hv_mem : ∀ p : Idx, MemLp (vFn p) 2 volume := fun p => by
    have hconst : MemLp ((Metric.ball (0 : R3) R).indicator
        (fun _ : R3 => (((2 * Real.pi) ^ p.1.1 / (p.1.1.factorial : ℝ) * Mg * R ^ p.1.1 : ℝ) : ℂ))) 2 volume :=
      memLp_indicator_const 2 Metric.isOpen_ball.measurableSet _ (Or.inr hvolR_fin.ne)
    have hmeas : AEStronglyMeasurable (vFn p) volume :=
      (aestronglyMeasurable_const.mul hgR_m).mul
        (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ =>
          (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (p.2 t)).continuous)).aestronglyMeasurable)
    refine hconst.mono hmeas (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      dsimp [vFn]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_prod,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_natCast]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]
      have hprod_le : ∏ t : Fin p.1.1, ‖(x (p.2 t) : ℂ)‖ ≤ R ^ p.1.1 := by
        calc
          ∏ t : Fin p.1.1, ‖(x (p.2 t) : ℂ)‖ ≤ ∏ _t : Fin p.1.1, R :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => by
              rw [Complex.norm_real]
              have hlt : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
              exact (PiLp.norm_apply_le x (p.2 t)).trans hlt.le
          _ = R ^ p.1.1 := by simp
      have h1 : (2 * Real.pi) ^ p.1.1 / (p.1.1.factorial : ℝ) * ‖gR x‖ ≤
          (2 * Real.pi) ^ p.1.1 / (p.1.1.factorial : ℝ) * Mg :=
        mul_le_mul_of_nonneg_left (hgR_bd x) (by positivity)
      exact mul_le_mul h1 hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    · simp [vFn, gR, hx]
  let wFn : Idx → R3 → ℂ := fun p ξ => hS ξ * ∏ t : Fin p.1.1, (ξ (p.2 t) : ℂ)
  have hw_mem : ∀ p : Idx, MemLp (wFn p) 2 volume := fun p => by
    have hconst : MemLp ((Metric.ball (0 : R3) S).indicator (fun _ : R3 => ((Mh * S ^ p.1.1 : ℝ) : ℂ))) 2 volume :=
      memLp_indicator_const 2 Metric.isOpen_ball.measurableSet _ (Or.inr hvolS_fin.ne)
    have hmeas : AEStronglyMeasurable (wFn p) volume :=
      hhS_m.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ =>
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (p.2 t)).continuous)).aestronglyMeasurable)
    refine hconst.mono hmeas (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
    · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      dsimp [wFn]; rw [norm_mul, norm_prod]
      have hprod_le : ∏ t : Fin p.1.1, ‖(ξ (p.2 t) : ℂ)‖ ≤ S ^ p.1.1 := by
        calc
          ∏ t : Fin p.1.1, ‖(ξ (p.2 t) : ℂ)‖ ≤ ∏ _t : Fin p.1.1, S :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => by
              rw [Complex.norm_real]
              have hlt : ‖ξ‖ < S := by simpa [Metric.mem_ball] using hξ
              exact (PiLp.norm_apply_le ξ (p.2 t)).trans hlt.le
          _ = S ^ p.1.1 := by simp
      exact mul_le_mul (hhS_bd ξ) hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMh
    · simp [wFn, hS, hξ]
  let wCLM : Idx → (L2 →L[ℂ] ℂ) := fun p =>
    LinearMap.mkContinuous
      { toFun := fun u => ∫ ξ : R3, wFn p ξ * (fourierCLM u : R3 → ℂ) ξ
        map_add' := fun u1 u2 => by
          rw [map_add fourierCLM]
          have h1 := integrable_mul_of_memLp_two (hw_mem p) (Lp.memLp (fourierCLM u1))
          have h2 := integrable_mul_of_memLp_two (hw_mem p) (Lp.memLp (fourierCLM u2))
          rw [← integral_add h1 h2]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (fourierCLM u1) (fourierCLM u2)] with ξ hξ
          rw [hξ, Pi.add_apply, mul_add]
        map_smul' := fun c u => by
          rw [map_smul fourierCLM, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c (fourierCLM u)] with ξ hξ
          rw [hξ, Pi.smul_apply, smul_eq_mul]; ring }
      ‖(hw_mem p).toLp (wFn p)‖
      (fun u => by
        have h := norm_integral_mul_le_L2 (hw_mem p) (Lp.memLp (fourierCLM u))
        simpa [Lp.toLp_coeFn, norm_fourierCLM_apply] using h)
  let vVec : Fin (Fintype.card Idx) → L2 := fun j => (hv_mem (eIdx.symm j)).toLp (vFn (eIdx.symm j))
  let wVec : Fin (Fintype.card Idx) → (L2 →L[ℂ] ℂ) := fun j => wCLM (eIdx.symm j)
  let Fop : L2 →L[ℂ] L2 := ∑ j : Fin (Fintype.card Idx), (wVec j).smulRight (vVec j)
  have hT2_F : ‖T2 - Fop‖ < ε / 4 := by
    have hle : ‖T2 - Fop‖ ≤ A ^ K / (K.factorial : ℝ) * 2 * C_fac := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      let hFu : R3 → ℂ := fun ξ => hS ξ * (fourierCLM u : R3 → ℂ) ξ
      have hhFu_mem2 : MemLp hFu 2 volume := memLp_mul_of_bdd hMh hhS_m hhS_bd (Lp.memLp (fourierCLM u))
      have hhS_mem2 : MemLp hS 2 volume := by
        have hconst : MemLp ((Metric.ball (0 : R3) S).indicator (fun _ : R3 => (Mh : ℂ))) 2 volume :=
          memLp_indicator_const 2 Metric.isOpen_ball.measurableSet _ (Or.inr hvolS_fin.ne)
        refine hconst.mono hhS_m (ae_of_all _ fun ξ => ?_)
        by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
        · rw [Set.indicator_of_mem hξ, Complex.norm_real, Real.norm_of_nonneg hMh]; exact hhS_bd ξ
        · simp [hS, hξ]
      have hhFu_int : Integrable hFu volume := integrable_mul_of_memLp_two hhS_mem2 (Lp.memLp (fourierCLM u))
      have hT2u_ae : (T2 u : R3 → ℂ) =ᵐ[volume]
          fun x => gR x * ∫ ξ : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ := by
        have hinv : (fourierInvCLM (mulOp hS hhS_m hMh hhS_bd (fourierCLM u)) : R3 → ℂ) =ᵐ[volume]
            fun x => ∫ ξ : R3, Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ := by
          have heq : mulOp hS hhS_m hMh hhS_bd (fourierCLM u) = hhFu_mem2.toLp hFu := rfl
          rw [heq]; exact fourierInv_L2_eq_integral hhFu_int hhFu_mem2
        filter_upwards [coeFn_mulOp gR hgR_m hMg hgR_bd _, hinv] with x h1 h2
        change (mulOp gR hgR_m hMg hgR_bd (fourierInvCLM (mulOp hS hhS_m hMh hhS_bd (fourierCLM u))) : R3 → ℂ) x = _
        rw [h1, h2]
      let P_tay : R3 → R3 → ℂ := fun x ξ =>
        ∑ m ∈ Finset.range K, (2 * Real.pi * I * (inner ℝ ξ x : ℂ)) ^ m / (m.factorial : ℂ)
      have hFopu_ae : (Fop u : R3 → ℂ) =ᵐ[volume]
          fun x => gR x * ∫ ξ : R3, P_tay x ξ * hFu ξ := by
        have hsum1 : (Fop u : R3 → ℂ) =ᵐ[volume]
            fun x => ∑ p : Idx, wCLM p u * vFn p x := by
          have h1 : Fop u = ∑ p : Idx, (wCLM p u) • (hv_mem p).toLp (vFn p) := by
            dsimp [Fop, vVec, wVec]
            rw [FunLike.coe_sum, Finset.sum_apply]
            exact Fintype.sum_equiv eIdx.symm _ _ fun j => rfl
          rw [h1]
          have hae_all : ∀ p : Idx, (((wCLM p u) • (hv_mem p).toLp (vFn p) : L2) : R3 → ℂ) =ᵐ[volume]
              fun x => wCLM p u * vFn p x := fun p => by
            filter_upwards [Lp.coeFn_smul (wCLM p u) ((hv_mem p).toLp (vFn p)), (hv_mem p).coeFn_toLp] with x a1 a2
            rw [a1, Pi.smul_apply, a2, smul_eq_mul]
          filter_upwards [coeFn_finset_sum Finset.univ (fun p : Idx => (wCLM p u) • (hv_mem p).toLp (vFn p)),
            ae_all_iff.mpr hae_all] with x hx1 hx2
          rw [hx1]
          exact Finset.sum_congr rfl fun p _ => hx2 p
        filter_upwards [hsum1] with x hx
        rw [hx]
        have hP_exp : ∀ ξ : R3, P_tay x ξ * hFu ξ =
            ∑ p : Idx, (((2 * Real.pi * I) ^ p.1.1 / (p.1.1.factorial : ℂ)) *
              (∏ t : Fin p.1.1, (x (p.2 t) : ℂ))) * (wFn p ξ * (fourierCLM u : R3 → ℂ) ξ) := fun ξ => by
          dsimp [P_tay]
          rw [Finset.sum_mul, (Fin.sum_univ_eq_sum_range (fun m =>
            (2 * Real.pi * I * (inner ℝ ξ x : ℂ)) ^ m / (m.factorial : ℂ) * hFu ξ) K).symm,
            Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hinner_eq : (inner ℝ ξ x : ℂ) = ∑ j : Fin 3, (ξ j : ℂ) * (x j : ℂ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, mul_comm]
          rw [mul_pow, hinner_eq, Fintype.sum_pow, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.prod_mul_distrib]
          dsimp [wFn, hFu]; ring
        have hi_p : ∀ p : Idx, Integrable (fun ξ : R3 =>
            (((2 * Real.pi * I) ^ p.1.1 / (p.1.1.factorial : ℂ)) *
              (∏ t : Fin p.1.1, (x (p.2 t) : ℂ))) * (wFn p ξ * (fourierCLM u : R3 → ℂ) ξ)) volume := fun p =>
          (integrable_mul_of_memLp_two (hw_mem p) (Lp.memLp (fourierCLM u))).const_mul _
        simp_rw [hP_exp]
        rw [integral_finsetSum Finset.univ fun p _ => hi_p p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_const_mul]
        dsimp [wCLM, vFn]; ring
      have hdiff_pt : ∀ᵐ x ∂volume,
          ‖((T2 - Fop) u : R3 → ℂ) x‖ ≤
            (A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖) * ‖gR x‖ := by
        filter_upwards [Lp.coeFn_sub (T2 u) (Fop u), hT2u_ae, hFopu_ae] with x hsub h1 h2
        change ‖(T2 u - Fop u : L2) x‖ ≤ _
        rw [hsub, Pi.sub_apply, h1, h2]
        by_cases hx : x ∈ Metric.ball (0 : R3) R
        · have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
          rw [← mul_sub, norm_mul]
          have hi_exp : Integrable (fun ξ : R3 => Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ) volume := by
            refine hhFu_int.norm.mono'
              ((Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
                hhFu_int.aestronglyMeasurable)
              (ae_of_all _ fun ξ => ?_)
            rw [norm_mul]
            have : (2 * ↑Real.pi * I * ↑(inner ℝ ξ x) : ℂ) = ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hi_P : Integrable (fun ξ : R3 => P_tay x ξ * hFu ξ) volume := by
            have h1' : Integrable (fun ξ : R3 => ∑ m ∈ Finset.range K,
                ((2 * Real.pi * I * (inner ℝ ξ x : ℂ)) ^ m / (m.factorial : ℂ)) * hFu ξ) volume := by
              refine integrable_finsetSum _ fun m _ => ?_
              have hP_bd : ∀ ξ : R3, ‖((2 * Real.pi * I * (inner ℝ ξ x : ℂ)) ^ m / (m.factorial : ℂ)) * hFu ξ‖ ≤
                  (A ^ m / (m.factorial : ℝ)) * ‖hFu ξ‖ := fun ξ => by
                by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
                · have hξ_lt : ‖ξ‖ < S := by simpa [Metric.mem_ball] using hξ
                  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
                  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ m)
                    (Nat.cast_nonneg _)) (norm_nonneg _)
                  have h2π : ‖(2 : ℂ) * ↑Real.pi * I * ↑(inner ℝ ξ x)‖ = 2 * Real.pi * |inner ℝ ξ x| := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]; norm_num
                  rw [h2π]
                  have hcs : |inner ℝ ξ x| ≤ R * S :=
                    (abs_real_inner_le_norm ξ x).trans (by nlinarith [norm_nonneg ξ, norm_nonneg x])
                  dsimp [A]; nlinarith [Real.pi_pos]
                · simp [hFu, hS, hξ]
              exact (hhFu_int.norm.const_mul (A ^ m / (m.factorial : ℝ))).mono'
                ((((continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const))).pow m).div_const _).aestronglyMeasurable.mul
                  hhFu_int.aestronglyMeasurable)
                (ae_of_all _ hP_bd)
            exact h1'.congr (ae_of_all _ fun ξ => by dsimp [P_tay]; rw [Finset.sum_mul])
          rw [← integral_sub hi_exp hi_P]
          have hint_le : ‖∫ ξ : R3, (Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ - P_tay x ξ * hFu ξ)‖ ≤
              A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖ := by
            have hrem_int : Integrable (fun ξ : R3 =>
                (A ^ K / (K.factorial : ℝ) * 2) * (‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖)) volume :=
              (hhFu_int.norm.congr (ae_of_all _ fun ξ => by dsimp [hFu]; exact norm_mul _ _)).const_mul _
            have h1' : ‖∫ ξ : R3, (Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ - P_tay x ξ * hFu ξ)‖ ≤
                ∫ ξ : R3, (A ^ K / (K.factorial : ℝ) * 2) * (‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖) := by
              refine (norm_integral_le_integral_norm _).trans (integral_mono (hi_exp.sub hi_P).norm hrem_int fun ξ => ?_)
              rw [← sub_mul, norm_mul]
              by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
              · have hξ_lt : ‖ξ‖ < S := by simpa [Metric.mem_ball] using hξ
                have hz_le : ‖(2 * ↑Real.pi * I * (inner ℝ ξ x : ℂ) : ℂ)‖ ≤ A := by
                  have h2π : ‖(2 : ℂ) * ↑Real.pi * I * ↑(inner ℝ ξ x)‖ = 2 * Real.pi * |inner ℝ ξ x| := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]; norm_num
                  rw [h2π]
                  have hcs : |inner ℝ ξ x| ≤ R * S :=
                    (abs_real_inner_le_norm ξ x).trans (by nlinarith [norm_nonneg ξ, norm_nonneg x])
                  dsimp [A]; nlinarith [Real.pi_pos]
                have hhalf : ‖(2 * ↑Real.pi * I * (inner ℝ ξ x : ℂ) : ℂ)‖ / ((K.succ : ℕ) : ℝ) ≤ 1 / 2 :=
                  (div_le_div_of_nonneg_right hz_le (by positivity)).trans hK_half
                have htb := Complex.exp_bound' hhalf
                have htb' : ‖Complex.exp (2 * ↑Real.pi * I * (inner ℝ ξ x : ℂ)) - P_tay x ξ‖ ≤
                    A ^ K / (K.factorial : ℝ) * 2 :=
                  htb.trans (mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz_le K) (Nat.cast_nonneg _))
                    (by norm_num))
                dsimp [hFu]; rw [norm_mul]
                exact mul_le_mul_of_nonneg_right htb' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              · simp [hFu, hS, hξ]
            rw [integral_const_mul] at h1'
            have hcs_u : ∫ ξ : R3, ‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖ ≤ (Mh * vS) * ‖u‖ := by
              have hS_norm : ‖hhS_mem2.toLp hS‖ ≤ Mh * vS := by
                rw [norm_L2_eq_sqrt_integral hhS_mem2]
                have hle_s : ∫ ξ : R3, ‖hS ξ‖ ^ 2 ≤ Mh ^ 2 * (volume (Metric.ball (0 : R3) S)).toReal := by
                  have h1s : ∫ ξ : R3, ‖hS ξ‖ ^ 2 ≤
                      ∫ ξ : R3, (Metric.ball (0 : R3) S).indicator (fun _ : R3 => Mh ^ 2) ξ := by
                    refine integral_mono (integrable_norm_sq_of_memLp_two hhS_mem2)
                      ((integrableOn_const hvolS_fin.ne).integrable_indicator Metric.isOpen_ball.measurableSet) fun ξ => ?_
                    by_cases hξ : ξ ∈ Metric.ball (0 : R3) S
                    · rw [Set.indicator_of_mem hξ]; exact pow_le_pow_left₀ (norm_nonneg _) (hhS_bd ξ) 2
                    · simp [hS, hξ]
                  rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul] at h1s
                  have : (volume.real (Metric.ball (0 : R3) S)) * Mh ^ 2 = Mh ^ 2 * (volume (Metric.ball (0 : R3) S)).toReal := by
                    rw [Measure.real, mul_comm]
                  linarith
                calc
                  Real.sqrt (∫ ξ : R3, ‖hS ξ‖ ^ 2) ≤ Real.sqrt (Mh ^ 2 * (volume (Metric.ball (0 : R3) S)).toReal) :=
                    Real.sqrt_le_sqrt hle_s
                  _ = Mh * vS := by rw [Real.sqrt_mul (sq_nonneg Mh), Real.sqrt_sq hMh]
              have hnhS : MemLp (fun ξ : R3 => (‖hS ξ‖ : ℂ)) 2 volume :=
                hhS_mem2.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hhS_mem2.aestronglyMeasurable.norm)
                  (ae_of_all _ fun ξ => by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
              have hnhFu : MemLp (fun ξ : R3 => (‖(fourierCLM u : R3 → ℂ) ξ‖ : ℂ)) 2 volume :=
                (Lp.memLp (fourierCLM u)).mono
                  (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp (fourierCLM u)).aestronglyMeasurable.norm)
                  (ae_of_all _ fun ξ => by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
              have hcs' := norm_integral_mul_le_L2 hnhS hnhFu
              have hint_real : Integrable (fun ξ : R3 => ‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖) volume :=
                hhFu_int.norm.congr (ae_of_all _ fun ξ => by dsimp [hFu]; exact norm_mul _ _)
              have heq_int : ‖∫ ξ : R3, (‖hS ξ‖ : ℂ) * (‖(fourierCLM u : R3 → ℂ) ξ‖ : ℂ)‖ =
                  ∫ ξ : R3, ‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖ := by
                have hfun : (fun ξ : R3 => (‖hS ξ‖ : ℂ) * (‖(fourierCLM u : R3 → ℂ) ξ‖ : ℂ)) =
                    fun ξ : R3 => Complex.ofRealCLM (‖hS ξ‖ * ‖(fourierCLM u : R3 → ℂ) ξ‖) := by
                  ext ξ; simp
                rw [hfun, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real]
                simp [Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              rw [heq_int] at hcs'
              have hn1 : ‖hnhS.toLp (fun ξ : R3 => (‖hS ξ‖ : ℂ))‖ = ‖hhS_mem2.toLp hS‖ := by
                rw [norm_L2_eq_sqrt_integral, norm_L2_eq_sqrt_integral]; congr 1
                refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
                dsimp only
                rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              have hn2 : ‖hnhFu.toLp (fun ξ : R3 => (‖(fourierCLM u : R3 → ℂ) ξ‖ : ℂ))‖ = ‖u‖ := by
                have hu_eq : ‖fourierCLM u‖ = Real.sqrt (∫ ξ : R3, ‖(fourierCLM u : R3 → ℂ) ξ‖ ^ 2) := by
                  have h1 := norm_L2_eq_sqrt_integral (Lp.memLp (fourierCLM u))
                  rwa [Lp.toLp_coeFn] at h1
                rw [norm_L2_eq_sqrt_integral, ← norm_fourierCLM_apply u, hu_eq]
                congr 1
                refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
                dsimp only
                rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              rw [hn1, hn2] at hcs'
              exact hcs'.trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg u))
            calc
              _ ≤ (A ^ K / (K.factorial : ℝ) * 2) * ((Mh * vS) * ‖u‖) :=
                h1'.trans (mul_le_mul_of_nonneg_left hcs_u (by positivity))
              _ = A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖ := by ring
          calc
            ‖gR x‖ * ‖∫ ξ : R3, (Complex.exp (2 * Real.pi * I * inner ℝ ξ x) * hFu ξ - P_tay x ξ * hFu ξ)‖
              ≤ ‖gR x‖ * (A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖) :=
                mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
            _ = (A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖) * ‖gR x‖ := mul_comm _ _
        · simp [gR, hx]
      have hgR_mem2 : MemLp gR 2 volume := by
        have hconst : MemLp ((Metric.ball (0 : R3) R).indicator (fun _ : R3 => (Mg : ℂ))) 2 volume :=
          memLp_indicator_const 2 Metric.isOpen_ball.measurableSet _ (Or.inr hvolR_fin.ne)
        refine hconst.mono hgR_m (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Metric.ball (0 : R3) R
        · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg hMg]; exact hgR_bd x
        · simp [gR, hx]
      have hgR_norm : ‖hgR_mem2.toLp gR‖ ≤ Mg * vR := by
        rw [norm_L2_eq_sqrt_integral hgR_mem2]
        have hle_r : ∫ x : R3, ‖gR x‖ ^ 2 ≤ Mg ^ 2 * (volume (Metric.ball (0 : R3) R)).toReal := by
          have h1r : ∫ x : R3, ‖gR x‖ ^ 2 ≤
              ∫ x : R3, (Metric.ball (0 : R3) R).indicator (fun _ : R3 => Mg ^ 2) x := by
            refine integral_mono (integrable_norm_sq_of_memLp_two hgR_mem2)
              ((integrableOn_const hvolR_fin.ne).integrable_indicator Metric.isOpen_ball.measurableSet) fun x => ?_
            by_cases hx : x ∈ Metric.ball (0 : R3) R
            · rw [Set.indicator_of_mem hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hgR_bd x) 2
            · simp [gR, hx]
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul] at h1r
          have : (volume.real (Metric.ball (0 : R3) R)) * Mg ^ 2 = Mg ^ 2 * (volume (Metric.ball (0 : R3) R)).toReal := by
            rw [Measure.real, mul_comm]
          linarith
        calc
          Real.sqrt (∫ x : R3, ‖gR x‖ ^ 2) ≤ Real.sqrt (Mg ^ 2 * (volume (Metric.ball (0 : R3) R)).toReal) :=
            Real.sqrt_le_sqrt hle_r
          _ = Mg * vR := by rw [Real.sqrt_mul (sq_nonneg Mg), Real.sqrt_sq hMg]
      let c_err : ℝ := A ^ K / (K.factorial : ℝ) * 2 * (Mh * vS) * ‖u‖
      have hc_nn : 0 ≤ c_err := by dsimp [c_err, vS]; positivity
      have hsq_le : ∫ x : R3, ‖((T2 - Fop) u : R3 → ℂ) x‖ ^ 2 ≤ c_err ^ 2 * ∫ x : R3, ‖gR x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae (integrable_norm_sq_of_memLp_two (Lp.memLp _))
          ((integrable_norm_sq_of_memLp_two hgR_mem2).const_mul (c_err ^ 2)) ?_
        filter_upwards [hdiff_pt] with x hx
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
        rwa [mul_pow] at hsq
      have hn_eq : ‖(T2 - Fop) u‖ = Real.sqrt (∫ x : R3, ‖((T2 - Fop) u : R3 → ℂ) x‖ ^ 2) := by
        have h1 := norm_L2_eq_sqrt_integral (Lp.memLp ((T2 - Fop) u))
        rwa [Lp.toLp_coeFn] at h1
      rw [hn_eq]
      calc
        Real.sqrt (∫ x : R3, ‖((T2 - Fop) u : R3 → ℂ) x‖ ^ 2)
          ≤ Real.sqrt (c_err ^ 2 * ∫ x : R3, ‖gR x‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = c_err * ‖hgR_mem2.toLp gR‖ := by
            rw [Real.sqrt_mul (sq_nonneg c_err), Real.sqrt_sq hc_nn, norm_L2_eq_sqrt_integral hgR_mem2]
        _ ≤ c_err * (Mg * vR) := mul_le_mul_of_nonneg_left hgR_norm hc_nn
        _ = A ^ K / (K.factorial : ℝ) * 2 * ((Mg * vR) * (Mh * vS)) * ‖u‖ := by dsimp [c_err]; ring
        _ ≤ A ^ K / (K.factorial : ℝ) * 2 * C_fac * ‖u‖ := by
            have h1 : (Mg * vR) * (Mh * vS) ≤ C_fac := by dsimp [C_fac]; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg u)
    exact hle.trans_lt hK_err
  refine ⟨Fintype.card Idx, vVec, wVec, ?_⟩
  have htri : T - Fop = (T - T1) + (T1 - T2) + (T2 - Fop) := by abel
  have h1 : ‖(T - T1) + (T1 - T2) + (T2 - Fop)‖ ≤ ‖T - T1‖ + ‖T1 - T2‖ + ‖T2 - Fop‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change ‖T - Fop‖ < ε
  rw [htri]
  linarith

private lemma approx_KOp_finRank {φ : R3 → ℝ} (hφ_c : Continuous φ)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hdec : ∀ x : R3, |φ x| ≤ C * Real.exp (-c * ‖x‖))
    {z : ℂ} (hz : z ∈ stripΩ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → H) (w : Fin N → (H →L[ℂ] ℂ)),
      ‖KOp φ hφ_c (fun x => (hdec x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])))) z -
        ∑ j : Fin N, (w j).smulRight (v j)‖ < ε := by
  have hφ_bd : ∀ x : R3, |φ x| ≤ C := fun x =>
    (hdec x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])))
  have hg_van : ∀ δ > 0, ∃ R > 0, ∀ x : R3, R ≤ ‖x‖ → ‖((φ x : ℂ) ^ 2)‖ ≤ δ := fun δ hδ => by
    have hlim : Tendsto (fun R : ℝ => C ^ 2 * Real.exp (-(2 * c) * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => -(2 * c) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C ^ 2)
    obtain ⟨R0, hR0⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨max R0 1, by positivity, fun x hx => ?_⟩
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdec x) 2
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    have h2 : Real.exp ((2 : ℕ) * (-c * ‖x‖)) ≤ Real.exp (-(2 * c) * max R0 1) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith [le_max_left R0 1])
    have h3 := hR0 (max R0 1) (le_max_left _ _)
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg C)).trans h3.le)
  have hm1_van : ∀ δ > 0, ∃ S > 0, ∀ ξ : R3, S ≤ ‖ξ‖ → ‖m1 z ξ‖ ≤ δ := fun δ hδ => by
    refine ⟨Real.sqrt (1 / (4 * Real.pi ^ 2 * δ)) + 1, by positivity, fun ξ hξ => ?_⟩
    dsimp [m1]; rw [norm_inv]
    have hpos_d : 0 < 1 - |z.re| := by change |z.re| < 1 at hz; linarith
    have hsq : 1 / (4 * Real.pi ^ 2 * δ) ≤ ‖ξ‖ ^ 2 := by
      have h1 : Real.sqrt (1 / (4 * Real.pi ^ 2 * δ)) ≤ ‖ξ‖ := by linarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hge : δ⁻¹ ≤ ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) - z)‖ := by
      refine le_trans ?_ (denom1_norm_ge hz ξ)
      have hmul : 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * δ)) = δ⁻¹ := by
        field_simp [Real.pi_pos.ne', hδ.ne']
      have h4 : 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * δ)) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have := inv_anti₀ (inv_pos.mpr hδ) hge
    rwa [inv_inv] at this
  have hm2_van : ∀ δ > 0, ∃ S > 0, ∀ ξ : R3, S ≤ ‖ξ‖ → ‖m2 z ξ‖ ≤ δ := fun δ hδ => by
    refine ⟨Real.sqrt (1 / (4 * Real.pi ^ 2 * δ)) + 1, by positivity, fun ξ hξ => ?_⟩
    dsimp [m2]; rw [norm_neg, norm_inv]
    have hpos_d : 0 < 1 - |z.re| := by change |z.re| < 1 at hz; linarith
    have hsq : 1 / (4 * Real.pi ^ 2 * δ) ≤ ‖ξ‖ ^ 2 := by
      have h1 : Real.sqrt (1 / (4 * Real.pi ^ 2 * δ)) ≤ ‖ξ‖ := by linarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hge : δ⁻¹ ≤ ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) + z)‖ := by
      refine le_trans ?_ (denom2_norm_ge hz ξ)
      have hmul : 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * δ)) = δ⁻¹ := by
        field_simp [Real.pi_pos.ne', hδ.ne']
      have h4 : 4 * Real.pi ^ 2 * (1 / (4 * Real.pi ^ 2 * δ)) ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have := inv_anti₀ (inv_pos.mpr hδ) hge
    rwa [inv_inv] at this
  obtain ⟨N1, v1, w1, hF1⟩ := approx_mul_fmOp_finRank (g := fun x => ((φ x : ℂ) ^ 2)) (h := m1 z)
    (sq_nonneg C) (by have : |z.re| < 1 := hz; positivity)
    ((Complex.continuous_ofReal.comp hφ_c).pow 2).aestronglyMeasurable
    (continuous_m1 hz).aestronglyMeasurable
    (fun x => by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd x) 2)
    (norm_m1_le hz) hg_van hm1_van (by positivity : 0 < ε / 6)
  obtain ⟨N2, v2, w2, hF2⟩ := approx_mul_fmOp_finRank (g := fun x => ((φ x : ℂ) ^ 2)) (h := m2 z)
    (sq_nonneg C) (by have : |z.re| < 1 := hz; positivity)
    ((Complex.continuous_ofReal.comp hφ_c).pow 2).aestronglyMeasurable
    (continuous_m2 hz).aestronglyMeasurable
    (fun x => by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd x) 2)
    (norm_m2_le hz) hg_van hm2_van (by positivity : 0 < ε / 6)
  let eSum : Fin N1 ⊕ Fin N2 ≃ Fin (N1 + N2) := finSumFinEquiv
  let vH : Fin (N1 + N2) → H := fun j =>
    match eSum.symm j with
    | Sum.inl i => ((-2 : ℂ) • v1 i, v1 i)
    | Sum.inr i => (-(v2 i), (2 : ℂ) • v2 i)
  let wH : Fin (N1 + N2) → (H →L[ℂ] ℂ) := fun j =>
    match eSum.symm j with
    | Sum.inl i => (w1 i).comp (ContinuousLinearMap.fst ℂ L2 L2)
    | Sum.inr i => (w2 i).comp (ContinuousLinearMap.snd ℂ L2 L2)
  refine ⟨N1 + N2, vH, wH, ?_⟩
  let P := phiSqOp φ hφ_c hφ_bd
  let A1 : L2 →L[ℂ] L2 := P.comp (R0_1 z) - ∑ i : Fin N1, (w1 i).smulRight (v1 i)
  let A2 : L2 →L[ℂ] L2 := P.comp (R0_2 z) - ∑ i : Fin N2, (w2 i).smulRight (v2 i)
  have hA1 : ‖A1‖ < ε / 6 := by simpa [A1, P, phiSqOp, R0_1, dif_pos hz] using hF1
  have hA2 : ‖A2‖ < ε / 6 := by simpa [A2, P, phiSqOp, R0_2, dif_pos hz] using hF2
  have hle : ‖KOp φ hφ_c hφ_bd z - ∑ j : Fin (N1 + N2), (wH j).smulRight (vH j)‖ ≤
      2 * ‖A1‖ + 2 * ‖A2‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hF_eval : (∑ j : Fin (N1 + N2), (wH j).smulRight (vH j)) u =
        ((-2 : ℂ) • (∑ i : Fin N1, (w1 i u.1) • v1 i) + (-1 : ℂ) • (∑ i : Fin N2, (w2 i u.2) • v2 i),
         (∑ i : Fin N1, (w1 i u.1) • v1 i) + (2 : ℂ) • (∑ i : Fin N2, (w2 i u.2) • v2 i)) := by
      rw [FunLike.coe_sum, Finset.sum_apply,
        Fintype.sum_equiv eSum.symm _ (fun s : Fin N1 ⊕ Fin N2 =>
          match s with
          | Sum.inl i => ((w1 i u.1) • ((-2 : ℂ) • v1 i, v1 i) : H)
          | Sum.inr i => ((w2 i u.2) • (-(v2 i), (2 : ℂ) • v2 i) : H)) (fun j => by
          cases h : eSum.symm j <;> simp [wH, vH, h]),
        Fintype.sum_sum_type]
      ext1
      · simp [Prod.fst_sum, Finset.smul_sum, smul_smul, mul_comm]
      · simp [Prod.snd_sum, Finset.smul_sum, smul_smul, mul_comm]
    have hK_eval : KOp φ hφ_c hφ_bd z u =
        ((-2 : ℂ) • P (R0_1 z u.1) + (-1 : ℂ) • P (R0_2 z u.2),
         P (R0_1 z u.1) + (2 : ℂ) • P (R0_2 z u.2)) := by
      ext1 <;> simp [KOp, VOp, R0, P]
    have hA1_eval : A1 u.1 = P (R0_1 z u.1) - ∑ i : Fin N1, (w1 i u.1) • v1 i := by
      simp [A1]
    have hA2_eval : A2 u.2 = P (R0_2 z u.2) - ∑ i : Fin N2, (w2 i u.2) • v2 i := by
      simp [A2]
    have hdiff_eval : (KOp φ hφ_c hφ_bd z - ∑ j : Fin (N1 + N2), (wH j).smulRight (vH j)) u =
        ((-2 : ℂ) • A1 u.1 + (-1 : ℂ) • A2 u.2, A1 u.1 + (2 : ℂ) • A2 u.2) := by
      rw [sub_apply, hK_eval, hF_eval, hA1_eval, hA2_eval]
      ext1
      · simp only [Prod.fst_sub, smul_sub]; abel
      · simp only [Prod.snd_sub, smul_sub]; abel
    rw [hdiff_eval, Prod.norm_def, Prod.norm_def]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hmax_nn : 0 ≤ max ‖u.1‖ ‖u.2‖ := le_max_of_le_left (norm_nonneg u.1)
    have hb1 : ‖A1 u.1‖ ≤ ‖A1‖ * max ‖u.1‖ ‖u.2‖ :=
      (A1.le_opNorm u.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg A1))
    have hb2 : ‖A2 u.2‖ ≤ ‖A2‖ * max ‖u.1‖ ‖u.2‖ :=
      (A2.le_opNorm u.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg A2))
    refine max_le ?_ ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, norm_neg, norm_one, one_mul, h2n]
      nlinarith [norm_nonneg A2, hmax_nn]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, h2n]
      nlinarith [norm_nonneg A1, hmax_nn]
  linarith

/-! ### Section 5: Analytic Fredholm Theorem via Weinstein–Aronszajn Determinant -/

private lemma hasDerivAt_ring_inverse_comp {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {A : ℂ → R} {A' : R} {z : ℂ}
    (hA : HasDerivAt A A' z) (hu : IsUnit (A z)) :
    HasDerivAt (fun w => Ring.inverse (A w)) (-(Ring.inverse (A z) * A' * Ring.inverse (A z))) z := by
  obtain ⟨u, hu_eq⟩ := hu
  let uinv : R := ((u⁻¹ : Rˣ) : R)
  have huinv_pos : 0 < ‖uinv‖ + 1 := by positivity
  let δ1 : ℝ := (2 * (‖uinv‖ + 1))⁻¹
  have hδ1_pos : 0 < δ1 := by positivity
  have hball_unit : ∀ y : R, dist y (u : R) < δ1 → IsUnit y := fun y hy => by
    let t : R := y - (u : R)
    let s : R := -(uinv * t)
    have ht_lt : ‖t‖ < δ1 := by simpa [dist_eq_norm, t] using hy
    have hs_lt1 : ‖s‖ < 1 := by
      dsimp [s]; rw [norm_neg]
      have h1 : ‖uinv * t‖ ≤ ‖uinv‖ * ‖t‖ := norm_mul_le _ _
      have h2 : ‖uinv‖ * ‖t‖ < (‖uinv‖ + 1) * δ1 := by nlinarith [ht_lt, norm_nonneg uinv, norm_nonneg t]
      have h3 : (‖uinv‖ + 1) * δ1 = 1 / 2 := by dsimp [δ1]; field_simp [huinv_pos.ne']
      linarith
    let hu1 := Units.oneSub s hs_lt1
    have hprod : ((u * hu1 : Rˣ) : R) = y := by
      rw [Units.val_mul, Units.val_oneSub]
      dsimp [s, uinv, t]
      rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      abel
    exact hprod ▸ (u * hu1).isUnit
  have hcont_inv : ContinuousAt (fun w => Ring.inverse (A w)) z := by
    have hinv_cont : ContinuousAt Ring.inverse (A z) := by
      rw [← hu_eq, Metric.continuousAt_iff]
      intro ε hε
      have h1_pos : 0 < ‖(1 : R)‖ + 1 := by positivity
      let δ : ℝ := min δ1 (ε / (2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2))
      have hδ_pos : 0 < δ := lt_min hδ1_pos (by positivity)
      refine ⟨δ, hδ_pos, fun y hy => ?_⟩
      let t : R := y - (u : R)
      let s : R := -(uinv * t)
      have ht_lt : ‖t‖ < δ := by simpa [dist_eq_norm, t] using hy
      have hs_half : ‖s‖ < 1 / 2 := by
        dsimp [s]; rw [norm_neg]
        have h1 : ‖uinv * t‖ ≤ ‖uinv‖ * ‖t‖ := norm_mul_le _ _
        have h2 : ‖t‖ < δ1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
        have h3 : ‖uinv‖ * ‖t‖ < (‖uinv‖ + 1) * δ1 := by nlinarith [norm_nonneg uinv, norm_nonneg t]
        have h4 : (‖uinv‖ + 1) * δ1 = 1 / 2 := by dsimp [δ1]; field_simp [huinv_pos.ne']
        linarith
      have hs_lt1 : ‖s‖ < 1 := lt_trans hs_half (by norm_num)
      have hy_eq : y = (u : R) + t := by dsimp [t]; abel
      have hunit_y : Ring.inverse y = Ring.inverse (1 - s) * uinv := by
        have h1 : (u : R) + t = (u : R) * (1 - s) := by
          dsimp [s, uinv]
          rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
        let hu1 := Units.oneSub s hs_lt1
        have hprod : ((u * hu1 : Rˣ) : R) = y := by
          rw [Units.val_mul, Units.val_oneSub, ← h1, ← hy_eq]
        rw [← hprod, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← Ring.inverse_unit, Units.val_oneSub]
      rw [dist_eq_norm, hunit_y, Ring.inverse_unit]
      have hdiff : Ring.inverse (1 - s) * uinv - uinv =
          (Ring.inverse (1 - s) - 1) * uinv := by rw [sub_mul, one_mul]
      change ‖Ring.inverse (1 - s) * uinv - uinv‖ < ε
      rw [hdiff]
      have h1sub : Ring.inverse (1 - s) - 1 = s * Ring.inverse (1 - s) := by
        have h1 : Ring.inverse (1 - s) = (((Units.oneSub s hs_lt1)⁻¹ : Rˣ) : R) :=
          NormedRing.inverse_one_sub s hs_lt1
        have hmul : (1 - s) * Ring.inverse (1 - s) = 1 := by
          rw [h1]
          change ((Units.oneSub s hs_lt1 : Rˣ) : R) * (((Units.oneSub s hs_lt1)⁻¹ : Rˣ) : R) = 1
          exact Units.mul_inv _
        rw [sub_mul, one_mul] at hmul
        have h2 : Ring.inverse (1 - s) = 1 + s * Ring.inverse (1 - s) := eq_add_of_sub_eq hmul
        exact sub_eq_of_eq_add' h2
      have hinv_bd : ‖Ring.inverse (1 - s)‖ ≤ 2 * (‖(1 : R)‖ + 1) := by
        have heq' : Ring.inverse (1 - s) = 1 + s * Ring.inverse (1 - s) := by
          have := eq_add_of_sub_eq h1sub
          rw [add_comm] at this
          exact this
        have htri : ‖Ring.inverse (1 - s)‖ ≤ ‖(1 : R)‖ + ‖s‖ * ‖Ring.inverse (1 - s)‖ := by
          conv_lhs => rw [heq']
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
        nlinarith [norm_nonneg (Ring.inverse (1 - s)), norm_nonneg (1 : R), hs_half]
      calc
        ‖(Ring.inverse (1 - s) - 1) * uinv‖
          ≤ ‖Ring.inverse (1 - s) - 1‖ * ‖uinv‖ := norm_mul_le _ _
        _ ≤ (‖s‖ * ‖Ring.inverse (1 - s)‖) * ‖uinv‖ := by
            rw [h1sub]; exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((‖uinv‖ * ‖t‖) * (2 * (‖(1 : R)‖ + 1))) * ‖uinv‖ := by
            have hs_le : ‖s‖ ≤ ‖uinv‖ * ‖t‖ := by dsimp [s]; rw [norm_neg]; exact norm_mul_le _ _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hs_le hinv_bd (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (norm_nonneg _)
        _ < (2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2) * δ := by
            have h1 : ‖uinv‖ * ‖uinv‖ ≤ (‖uinv‖ + 1) ^ 2 := by nlinarith [norm_nonneg uinv]
            have h2 : 2 * (‖(1 : R)‖ + 1) * (‖uinv‖ * ‖uinv‖) * ‖t‖ ≤
                2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2 * ‖t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg t)
            have h3 : 2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2 * ‖t‖ <
                2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2 * δ :=
              mul_lt_mul_of_pos_left ht_lt (by positivity)
            linarith
        _ ≤ (2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2) *
            (ε / (2 * (‖(1 : R)‖ + 1) * (‖uinv‖ + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := by field_simp [huinv_pos.ne', h1_pos.ne']
    exact hinv_cont.comp hA.continuousAt
  have hev_unit : ∀ᶠ w in 𝓝 z, IsUnit (A w) := by
    have hball : ∀ᶠ w in 𝓝 z, A w ∈ Metric.ball (u : R) δ1 :=
      hA.continuousAt.eventually (hu_eq ▸ Metric.ball_mem_nhds (u : R) hδ1_pos)
    filter_upwards [hball] with w hw
    exact hball_unit (A w) (Metric.mem_ball.mp hw)
  have hadd : Tendsto (fun t : ℂ => z + t) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (tendsto_id (x := 𝓝 (0 : ℂ)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim_slope : Tendsto (fun t : ℂ => t⁻¹ • (A (z + t) - A z)) (𝓝[≠] 0) (𝓝 A') :=
    hasDerivAt_iff_tendsto_slope_zero.mp hA
  have hlim_inv : Tendsto (fun t : ℂ => Ring.inverse (A (z + t))) (𝓝[≠] 0) (𝓝 (Ring.inverse (A z))) :=
    (hcont_inv.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℂ =>
      -(Ring.inverse (A (z + t)) * (t⁻¹ • (A (z + t) - A z)) * Ring.inverse (A z)))
      (𝓝[≠] 0) (𝓝 (-(Ring.inverse (A z) * A' * Ring.inverse (A z)))) :=
    ((hlim_inv.mul hlim_slope).mul tendsto_const_nhds).neg
  refine hprod.congr' ?_
  have hev_t : ∀ᶠ t : ℂ in 𝓝[≠] 0, IsUnit (A (z + t)) :=
    nhdsWithin_le_nhds (hadd.eventually hev_unit)
  filter_upwards [hev_t] with t ⟨v, hv⟩
  have h1 : Ring.inverse (A (z + t)) * (A (z + t) - A z) * Ring.inverse (A z) =
      Ring.inverse (A z) - Ring.inverse (A (z + t)) := by
    rw [← hv, ← hu_eq, Ring.inverse_unit, Ring.inverse_unit, mul_sub, sub_mul,
      Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h1, ← smul_neg, neg_sub]

private lemma isUnit_clm_injective {T : H →L[ℂ] H} (hT : IsUnit T) : Function.Injective T := by
  obtain ⟨u, rfl⟩ := hT
  intro a b hab
  have h1 := congrArg (fun x => (((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x)) hab
  have hL : ∀ x : H, (((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ((u : H →L[ℂ] H) x)) = x := fun x => by
    change ((((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * (u : H →L[ℂ] H)) x) = x
    rw [Units.inv_mul]; rfl
  simpa [hL] using h1

private lemma weinstein_aronszajn {N : ℕ} (A Ainv : H →L[ℂ] H)
    (hLR : A.comp Ainv = ContinuousLinearMap.id ℂ H)
    (hRL : Ainv.comp A = ContinuousLinearMap.id ℂ H)
    (v : Fin N → H) (w : Fin N → (H →L[ℂ] ℂ)) :
    let F : H →L[ℂ] H := ∑ j : Fin N, (w j).smulRight (v j)
    let M : Matrix (Fin N) (Fin N) ℂ := fun j k => (if j = k then 1 else 0) + w j (Ainv (v k))
    (M.det ≠ 0 → IsUnit (A + F)) ∧ (M.det = 0 → ¬ Function.Injective (A + F)) := by
  intro F M
  have hA_Ainv : ∀ u : H, A (Ainv u) = u := fun u => congrArg (fun L : H →L[ℂ] H => L u) hLR
  have hAinv_A : ∀ u : H, Ainv (A u) = u := fun u => congrArg (fun L : H →L[ℂ] H => L u) hRL
  refine ⟨fun hdet => ?_, fun hdet hinj => ?_⟩
  · have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    let Nmat : Matrix (Fin N) (Fin N) ℂ := M⁻¹
    have hMN : M * Nmat = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    have hNM : Nmat * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    let Binv : H →L[ℂ] H := ContinuousLinearMap.id ℂ H -
      ∑ k : Fin N, (∑ l : Fin N, Nmat k l • (w l).comp Ainv).smulRight (v k)
    let TotInv : H →L[ℂ] H := Ainv.comp Binv
    have hBinv_apply : ∀ u : H, Binv u = u - ∑ k : Fin N, (∑ l : Fin N, Nmat k l * w l (Ainv u)) • v k := fun u => by
      simp [Binv, Finset.sum_smul]
    have hR : (A + F).comp TotInv = ContinuousLinearMap.id ℂ H := by
      refine ContinuousLinearMap.ext fun u => ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, TotInv]
      rw [hA_Ainv]
      have hF_eval : F (Ainv (Binv u)) = ∑ j : Fin N, (∑ l : Fin N, Nmat j l * w l (Ainv u)) • v j := by
        simp only [F, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [hBinv_apply, map_sub, map_sum, map_sub, map_sum]
        have hsum_w : ∑ k : Fin N, w j (Ainv ((∑ l : Fin N, Nmat k l * w l (Ainv u)) • v k)) =
            ∑ k : Fin N, (∑ l : Fin N, Nmat k l * w l (Ainv u)) * (M j k - if j = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]; dsimp [M]; ring
        rw [hsum_w]
        have hsplit : ∑ k : Fin N, (∑ l : Fin N, Nmat k l * w l (Ainv u)) * (M j k - if j = k then 1 else 0) =
            (∑ l : Fin N, (∑ k : Fin N, M j k * Nmat k l) * w l (Ainv u)) -
            ∑ l : Fin N, Nmat j l * w l (Ainv u) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsplit]
        have hMN_j : ∑ l : Fin N, (∑ k : Fin N, M j k * Nmat k l) * w l (Ainv u) = w j (Ainv u) := by
          have : ∀ l : Fin N, ∑ k : Fin N, M j k * Nmat k l = if j = l then 1 else 0 := fun l => by
            have := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X j l) hMN
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [hMN_j]; ring
      rw [hF_eval, hBinv_apply, sub_add_cancel]
    have hL : TotInv.comp (A + F) = ContinuousLinearMap.id ℂ H := by
      refine ContinuousLinearMap.ext fun u => ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, TotInv]
      have hB_eval : Binv (A u + F u) = A u := by
        rw [hBinv_apply]
        have hsum_eq : ∑ k : Fin N, (∑ l : Fin N, Nmat k l * w l (Ainv (A u + F u))) • v k = F u := by
          simp only [F, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hw_l : ∀ l : Fin N, w l (Ainv (A u + ∑ j : Fin N, (w j u) • v j)) =
              ∑ j : Fin N, M l j * w j u := fun l => by
            rw [map_add, hAinv_A, map_sum, map_add, map_sum]
            have h1 : w l u = ∑ j : Fin N, (if l = j then 1 else 0) * w j u := by
              simp [ite_mul]
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, map_smul, smul_eq_mul]; dsimp [M]; ring
          simp_rw [hw_l, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hNM_k : ∀ j : Fin N, ∑ l : Fin N, Nmat k l * (M l j * w j u) = (if k = j then 1 else 0) * w j u := fun j => by
            have h1 : ∑ l : Fin N, Nmat k l * M l j = if k = j then 1 else 0 := by
              have := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X k j) hNM
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            rw [← h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
          simp_rw [hNM_k, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [hsum_eq, add_sub_cancel_right]
      rw [hB_eval, hAinv_A]
    exact ⟨⟨A + F, TotInv, hR, hL⟩, rfl⟩
  · obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let y : H := ∑ k : Fin N, (c k) • v k
    let u : H := Ainv y
    have hwu : ∀ j : Fin N, w j u = -(c j) := fun j => by
      dsimp [u, y]
      rw [map_sum, map_sum]
      have h1 : ∑ k : Fin N, w j (Ainv (c k • v k)) =
          ∑ k : Fin N, (M j k - if j = k then 1 else 0) * c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]; dsimp [M]; ring
      rw [h1]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hj0 : ∑ k : Fin N, M j k * c k = 0 := by
        have := congrFun hMc j
        simpa [Matrix.mulVec, dotProduct] using this
      rw [hj0, zero_sub]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hc_ne
      ext j
      have h1 := hwu j
      rw [hu0, map_zero] at h1
      simpa using h1.symm
    have hAF_u : (A + F) u = 0 := by
      rw [add_apply]
      dsimp [u]; rw [hA_Ainv]
      simp only [F, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      have hsum : ∑ j : Fin N, (w j (Ainv y)) • v j = ∑ j : Fin N, (-(c j)) • v j :=
        Finset.sum_congr rfl fun j _ => by rw [hwu j]
      rw [hsum]
      dsimp [y]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [← add_smul, add_neg_cancel, zero_smul]
    exact hu_ne (hinj (hAF_u.trans (map_zero _).symm))

private lemma analytic_fredholm_discrete {K : ℂ → (H →L[ℂ] H)}
    (hK_diff : DifferentiableOn ℂ K stripΩ)
    (hK_approx : ∀ z ∈ stripΩ, ∀ ε > 0, ∃ (N : ℕ) (v : Fin N → H) (w : Fin N → (H →L[ℂ] ℂ)),
      ‖K z - ∑ j : Fin N, (w j).smulRight (v j)‖ < ε)
    {z_inv : ℂ} (hz_inv : z_inv ∈ stripΩ) (hK_lt1 : ‖K z_inv‖ < 1) :
    ∀ z₀ ∈ stripΩ, ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, z ≠ z₀ →
      IsUnit (ContinuousLinearMap.id ℂ H + K z) := by
  have hloc_det : ∀ z₀ ∈ stripΩ, ∃ r > 0, Metric.ball z₀ r ⊆ stripΩ ∧
      ∃ d : ℂ → ℂ, AnalyticOnNhd ℂ d (Metric.ball z₀ r) ∧
        ∀ z ∈ Metric.ball z₀ r,
          (d z ≠ 0 → IsUnit (ContinuousLinearMap.id ℂ H + K z)) ∧
          (d z = 0 → ¬ Function.Injective (ContinuousLinearMap.id ℂ H + K z)) := by
    intro z₀ hz₀
    obtain ⟨N, v, w, hF⟩ := hK_approx z₀ hz₀ (1 / 4) (by norm_num)
    let F : H →L[ℂ] H := ∑ j : Fin N, (w j).smulRight (v j)
    have hK_cont : ContinuousAt K z₀ := (hK_diff.continuousOn).continuousAt (isOpen_stripΩ.mem_nhds hz₀)
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp isOpen_stripΩ z₀ hz₀
    obtain ⟨r2, hr2_pos, hr2_bd⟩ := Metric.continuousAt_iff.mp hK_cont (1 / 4) (by norm_num)
    let r : ℝ := min r1 r2
    have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
    have hr_sub : Metric.ball z₀ r ⊆ stripΩ := (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub
    let A : ℂ → (H →L[ℂ] H) := fun z => ContinuousLinearMap.id ℂ H + (K z - F)
    have hA_unit : ∀ z ∈ Metric.ball z₀ r, IsUnit (A z) := fun z hz => by
      have h1 : ‖K z - K z₀‖ < 1 / 4 := by
        simpa [dist_eq_norm] using hr2_bd (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
      have h2 : ‖-(K z - F)‖ < 1 := by
        rw [norm_neg]
        have : K z - F = (K z - K z₀) + (K z₀ - F) := by abel
        rw [this]
        exact (norm_add_le _ _).trans_lt (by linarith)
      let hu := Units.oneSub (-(K z - F)) h2
      have heq : (hu : H →L[ℂ] H) = A z := by
        rw [Units.val_oneSub, sub_neg_eq_add]; rfl
      exact heq ▸ hu.isUnit
    have hA_diff : DifferentiableOn ℂ A (Metric.ball z₀ r) := fun z hz =>
      ((differentiableAt_const _).add ((hK_diff z (hr_sub hz)).differentiableAt
        (isOpen_stripΩ.mem_nhds (hr_sub hz)) |>.sub (differentiableAt_const _))).differentiableWithinAt
    let Ainv : ℂ → (H →L[ℂ] H) := fun z => Ring.inverse (A z)
    have hAinv_diff : DifferentiableOn ℂ Ainv (Metric.ball z₀ r) := fun z hz =>
      (hasDerivAt_ring_inverse_comp
        ((hA_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
        (hA_unit z hz)).differentiableAt.differentiableWithinAt
    let M : ℂ → Matrix (Fin N) (Fin N) ℂ :=
      fun z j k => (if j = k then 1 else 0) + w j (Ainv z (v k))
    let d : ℂ → ℂ := fun z => (M z).det
    have hd_diff : DifferentiableOn ℂ d (Metric.ball z₀ r) := by
      have hM_diff : ∀ j k : Fin N, DifferentiableOn ℂ (fun z => M z j k) (Metric.ball z₀ r) := fun j k => by
        intro z hz
        have h1 : DifferentiableAt ℂ (fun y => Ainv y (v k)) z :=
          ((ContinuousLinearMap.apply ℂ H (v k)).differentiableAt.comp z
            ((hAinv_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)))
        exact ((differentiableAt_const _).add ((w j).differentiableAt.comp z h1)).differentiableWithinAt
      intro z hz
      have hdet_eq : d = fun y => ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, M y (σ j) j := by
        ext y; dsimp [d]; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      refine DifferentiableWithinAt.fun_sum fun σ _ => (differentiableWithinAt_const _).mul ?_
      have hprod_eq : (fun y : ℂ => ∏ j : Fin N, M y (σ j) j) = ∏ j : Fin N, fun y : ℂ => M y (σ j) j := by
        ext y; simp [Finset.prod_apply]
      rw [hprod_eq]
      exact DifferentiableWithinAt.finsetProd fun j _ => hM_diff (σ j) j z hz
    have hd_an : AnalyticOnNhd ℂ d (Metric.ball z₀ r) :=
      hd_diff.analyticOnNhd Metric.isOpen_ball
    refine ⟨r, hr_pos, hr_sub, d, hd_an, fun z hz => ?_⟩
    obtain ⟨u, hu⟩ := hA_unit z hz
    have hLR : (A z).comp (Ainv z) = ContinuousLinearMap.id ℂ H := by
      change A z * Ring.inverse (A z) = 1
      rw [← hu, Ring.inverse_unit, Units.mul_inv]
    have hRL : (Ainv z).comp (A z) = ContinuousLinearMap.id ℂ H := by
      change Ring.inverse (A z) * A z = 1
      rw [← hu, Ring.inverse_unit, Units.inv_mul]
    have hAF : A z + F = ContinuousLinearMap.id ℂ H + K z := by
      dsimp [A]; abel
    have hwa := weinstein_aronszajn (A z) (Ainv z) hLR hRL v w
    dsimp only at hwa
    rwa [hAF] at hwa
  -- Clopen argument on connected stripΩ
  let Ugood : Set ℂ := { z ∈ stripΩ | ∃ r > 0, Metric.ball z r ⊆ stripΩ ∧
    ∀ w ∈ Metric.ball z r, w ≠ z → IsUnit (ContinuousLinearMap.id ℂ H + K w) }
  have hU_open : IsOpen Ugood := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, r, hr_pos, hr_sub, hunit⟩
    refine ⟨r, hr_pos, fun w hw => ?_⟩
    by_cases hne : w = z
    · exact hne ▸ ⟨hzΩ, r, hr_pos, hr_sub, hunit⟩
    · refine ⟨hr_sub hw, min (dist w z) (r - dist w z),
        lt_min (dist_pos.mpr hne) (sub_pos.mpr (Metric.mem_ball.mp hw)), ?_, ?_⟩
      · refine (Metric.ball_subset_ball (min_le_right _ _)).trans ?_
        intro y hy
        exact hr_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle y w z)
          (by linarith [Metric.mem_ball.mp hy])))
      · intro y hy _
        have hy_ball : y ∈ Metric.ball z r :=
          Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle y w z)
            (by linarith [lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)]))
        have hy_ne : y ≠ z := by
          intro h0; rw [h0] at hy
          have h1 : dist z w < dist w z := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)
          rw [dist_comm] at h1; exact lt_irrefl _ h1
        exact hunit y hy_ball hy_ne
  have hU_compl_open : IsOpen (stripΩ \ Ugood) := by
    rw [Metric.isOpen_iff]
    intro z₀ ⟨hz₀, hnot⟩
    obtain ⟨r, hr_pos, hr_sub, d, hd_an, hd_iff⟩ := hloc_det z₀ hz₀
    have hd_zero_ev : ∀ᶠ z in 𝓝 z₀, d z = 0 := by
      rcases (hd_an z₀ (Metric.mem_ball_self hr_pos)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact h
      · exfalso; apply hnot
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
        obtain ⟨r', hr'_pos, hr'⟩ := h
        refine ⟨hz₀, min r r', lt_min hr_pos hr'_pos,
          (Metric.ball_subset_ball (min_le_left _ _)).trans hr_sub, fun w hw hne => ?_⟩
        exact (hd_iff w (Metric.ball_subset_ball (min_le_left _ _) hw)).1
          (hr' (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)) hne)
    have hd_zero_all : ∀ z ∈ Metric.ball z₀ r, d z = 0 := fun z hz =>
      hd_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball z₀ r).isPreconnected
        (Metric.mem_ball_self hr_pos) hd_zero_ev hz
    refine ⟨r, hr_pos, fun w hw => ⟨hr_sub hw, fun ⟨_, r', hr'_pos, _, hunit⟩ => ?_⟩⟩
    obtain ⟨y, hy1, hy2, hy_ne⟩ : ∃ y : ℂ, y ∈ Metric.ball z₀ r ∧ y ∈ Metric.ball w r' ∧ y ≠ w := by
      let t : ℝ := min (r - dist w z₀) r' / 2
      have ht_pos : 0 < t := half_pos (lt_min (sub_pos.mpr (Metric.mem_ball.mp hw)) hr'_pos)
      refine ⟨w + (t : ℂ), ?_, ?_, ?_⟩
      · rw [Metric.mem_ball]
        calc
          dist (w + (t : ℂ)) z₀ ≤ dist (w + (t : ℂ)) w + dist w z₀ := dist_triangle _ _ _
          _ = t + dist w z₀ := by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          _ < r := by
            have : t ≤ (r - dist w z₀) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            linarith [Metric.mem_ball.mp hw]
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have : t ≤ r' / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith
      · intro h0; have : (t : ℂ) = 0 := by linear_combination h0
        exact ht_pos.ne' (Complex.ofReal_eq_zero.mp this)
    have hnot_inj := (hd_iff y hy1).2 (hd_zero_all y hy1)
    exact hnot_inj (isUnit_clm_injective (hunit y hy2 hy_ne))
  have hz_inv_good : z_inv ∈ Ugood := by
    have hK_cont : ContinuousAt K z_inv := (hK_diff.continuousOn).continuousAt (isOpen_stripΩ.mem_nhds hz_inv)
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp isOpen_stripΩ z_inv hz_inv
    obtain ⟨r2, hr2_pos, hr2_bd⟩ := Metric.continuousAt_iff.mp hK_cont ((1 - ‖K z_inv‖) / 2) (by linarith)
    refine ⟨hz_inv, min r1 r2, lt_min hr1_pos hr2_pos,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr1_sub, fun w hw _ => ?_⟩
    have h1 : ‖K w - K z_inv‖ < (1 - ‖K z_inv‖) / 2 := by
      simpa [dist_eq_norm] using hr2_bd (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
    have h2 : ‖-K w‖ < 1 := by
      rw [norm_neg]
      have : K w = (K w - K z_inv) + K z_inv := by abel
      rw [this]; exact (norm_add_le _ _).trans_lt (by linarith)
    let hu := Units.oneSub (-K w) h2
    have heq : (hu : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H + K w := by
      rw [Units.val_oneSub, sub_neg_eq_add]; rfl
    exact heq ▸ hu.isUnit
  have hU_eq : stripΩ ⊆ Ugood := by
    by_contra hnot_sub
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z1, hz1Ω, hz1_not⟩ := hnot_sub
    have hconn := isPreconnected_stripΩ Ugood (stripΩ \ Ugood) hU_open hU_compl_open
      (fun z hz => by by_cases h : z ∈ Ugood; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
      ⟨z_inv, hz_inv, hz_inv_good⟩ ⟨z1, hz1Ω, hz1Ω, hz1_not⟩
    rcases hconn with ⟨z, _, hzU, _, hznU⟩
    exact hznU hzU
  intro z₀ hz₀
  obtain ⟨_, r, hr_pos, _, hunit⟩ := hU_eq hz₀
  exact ⟨r, hr_pos, hunit⟩

end OMA.P_mo_386630

/-! ### Section 6: Final Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_386630.main := by
  intro φ hφ_cd ⟨C, hC, c, hc, hdec⟩
  have hφ_bd : ∀ x : OMA.S_mo_386630.R3, |φ x| ≤ C := fun x =>
    (hdec x).trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])))
  let K := OMA.P_mo_386630.KOp φ hφ_cd.continuous hφ_bd
  let M : ℝ := 3 * C ^ 2 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hK_lt1 : ∀ σ : ℝ, M ≤ |σ| → ‖K (Complex.I * (σ : ℂ))‖ < 1 := fun σ hσ => by
    have h1 := OMA.P_mo_386630.norm_KOp_imag_le φ hφ_cd.continuous hφ_bd σ
    have hsq : M < Real.sqrt (1 + σ ^ 2) := by
      rw [Real.lt_sqrt hM_pos.le]
      have : M ^ 2 ≤ σ ^ 2 := by
        rw [← sq_abs σ]; exact pow_le_pow_left₀ hM_pos.le hσ 2
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    calc
      ‖K (Complex.I * (σ : ℂ))‖ ≤ (3 * C ^ 2) * (Real.sqrt (1 + σ ^ 2))⁻¹ := h1
      _ < M * M⁻¹ := by
          have hinv : (Real.sqrt (1 + σ ^ 2))⁻¹ < M⁻¹ := inv_strictAnti₀ hM_pos hsq
          have hle1 : (3 * C ^ 2) * (Real.sqrt (1 + σ ^ 2))⁻¹ ≤ M * (Real.sqrt (1 + σ ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (inv_nonneg.mpr hsqrt_pos.le)
          exact hle1.trans_lt (mul_lt_mul_of_pos_left hinv hM_pos)
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  have hsub_Icc : { σ : ℝ | σ ≠ 0 ∧ OMA.S_mo_386630.IsImagEigenvalue φ σ } ⊆ Set.Icc (-M) M := by
    intro σ ⟨_, heig⟩
    rw [Set.mem_Icc]
    by_contra hnot
    have hge : M ≤ |σ| := by
      by_cases h1 : σ < -M
      · rw [abs_of_neg (by linarith)]; linarith
      · push Not at h1
        have h2 : M < σ := by by_contra hle; exact hnot ⟨h1, le_of_not_gt hle⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hlt := hK_lt1 σ hge
    let hu := Units.oneSub (-K (Complex.I * (σ : ℂ))) (by rwa [norm_neg])
    have hunit : IsUnit (ContinuousLinearMap.id ℂ OMA.P_mo_386630.H + K (Complex.I * (σ : ℂ))) := by
      have heq : (hu : OMA.P_mo_386630.H →L[ℂ] OMA.P_mo_386630.H) =
          ContinuousLinearMap.id ℂ OMA.P_mo_386630.H + K (Complex.I * (σ : ℂ)) := by
        rw [Units.val_oneSub, sub_neg_eq_add]; rfl
      exact heq ▸ hu.isUnit
    exact OMA.P_mo_386630.imagEigenvalue_imp_not_injective φ hφ_cd.continuous hφ_bd heig
      (OMA.P_mo_386630.isUnit_clm_injective hunit)
  have hz_inv_mem : Complex.I * (M : ℂ) ∈ OMA.P_mo_386630.stripΩ := by
    change |(Complex.I * (M : ℂ)).re| < 1; simp
  have hfred := OMA.P_mo_386630.analytic_fredholm_discrete
    (OMA.P_mo_386630.differentiableOn_KOp φ hφ_cd.continuous hφ_bd)
    (fun z hz ε hε => OMA.P_mo_386630.approx_KOp_finRank hφ_cd.continuous hC hc hdec hz hε)
    hz_inv_mem (hK_lt1 M (by rw [abs_of_pos hM_pos]))
  have hcov_r : ∀ σ : ℝ, ∃ r > 0, ∀ τ ∈ Metric.ball σ r, τ ≠ σ →
      ¬ OMA.S_mo_386630.IsImagEigenvalue φ τ := fun σ => by
    have hσΩ : Complex.I * (σ : ℂ) ∈ OMA.P_mo_386630.stripΩ := by
      change |(Complex.I * (σ : ℂ)).re| < 1; simp
    obtain ⟨r, hr_pos, hunit⟩ := hfred (Complex.I * (σ : ℂ)) hσΩ
    refine ⟨r, hr_pos, fun τ hτ hne heig => ?_⟩
    have hball : Complex.I * (τ : ℂ) ∈ Metric.ball (Complex.I * (σ : ℂ)) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
        ← Complex.ofReal_sub, Complex.norm_real]
      simpa [Metric.mem_ball, Real.dist_eq] using hτ
    have hne_c : Complex.I * (τ : ℂ) ≠ Complex.I * (σ : ℂ) := by
      intro h0
      have h1 := mul_left_cancel₀ Complex.I_ne_zero h0
      exact hne (Complex.ofReal_injective h1)
    exact OMA.P_mo_386630.imagEigenvalue_imp_not_injective φ hφ_cd.continuous hφ_bd heig
      (OMA.P_mo_386630.isUnit_clm_injective (hunit (Complex.I * (τ : ℂ)) hball hne_c))
  choose rad hrad_pos hrad_iso using hcov_r
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover (fun σ : ℝ => Metric.ball σ (rad σ))
    (fun _ => Metric.isOpen_ball) (fun σ _ => Set.mem_iUnion.mpr ⟨σ, Metric.mem_ball_self (hrad_pos σ)⟩)
  refine (s.finite_toSet).subset fun τ hτ => ?_
  have hmem := hs_cov (hsub_Icc hτ)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨σ, hσ_s, hτ_ball⟩ := hmem
  by_cases hEq : τ = σ
  · exact hEq ▸ hσ_s
  · exact absurd hτ.2 (hrad_iso σ τ hτ_ball hEq)
