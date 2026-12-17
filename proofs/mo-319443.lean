import OMAStatements.S_mo_319443

/-!
Disproof of `OMA.S_mo_319443.main` via `OMA.disproof`.

Take `d = 2` and `Ω = B(0, 2) ⊂ ℝ²`. Using a smooth bump `η` with `η ≡ 1` on `B(0, 8/5)` and
`supp(η) ⊆ B(0, 9/5)`, define the divergence-free field `v(x) = (∂₁(x₁ η), -∂₀(x₁ η)) ∈ C_{c,σ}^∞(Ω)`,
which equals `e₀` on `B(0, 3/2)`. By divergence-freedom and no-slip boundary condition of `G`,
`∫_Ω G_{00}(x, 0, t) dx = 0`, so `∫_Ω ∑_j G_{0j}(x, 0, t) v_j(x) dx` is supported on
`Ω \ B(0, 3/2)`, where the assumed Gaussian bound forces it to tend to `0` as `t → 0⁺`,
contradicting `lim_{t→0⁺} ∫_Ω ∑_j G_{0j}(x, 0, t) v_j(x) dx = v_0(0) = 1`.
-/

namespace OMA.P_mo_319443

open MeasureTheory
open OMA.S_mo_319443

private noncomputable abbrev E := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev Ω : Set E := Metric.ball (0 : E) 2
private noncomputable def e2 (j : Fin 2) : E := EuclideanSpace.single j (1 : ℝ)

private lemma omega_smooth_bounded : IsSmoothBoundedDomain Ω := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ⟨0, Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  refine ⟨fun x => ‖x‖ ^ 2 - 4, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [Ω, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, sub_neg]
    constructor <;> intro hx <;> nlinarith [norm_nonneg x]
  · intro x hx
    have hs : x ∈ Metric.sphere (0 : E) 2 := by rwa [frontier_ball (0 : E) (by norm_num)] at hx
    rw [Metric.mem_sphere, dist_zero_right] at hs
    have hfd : HasFDerivAt (fun z : E => ‖z‖ ^ 2 - 4) (2 • innerSL ℝ x - 0) x :=
      ((hasFDerivAt_id x).norm_sq).sub (hasFDerivAt_const (4 : ℝ) x)
    rw [sub_zero] at hfd
    rw [hfd.fderiv]
    intro h0
    have hval := congrArg (fun L : E →L[ℝ] ℝ => L x) h0
    simp only [smul_apply, zero_apply] at hval
    change 2 • (@inner ℝ E _ x x) = 0 at hval
    rw [nsmul_eq_mul, real_inner_self_eq_norm_sq, hs] at hval
    norm_num at hval

private noncomputable def etaBump : ContDiffBump (0 : E) :=
  ⟨8 / 5, 9 / 5, by norm_num, by norm_num⟩

private noncomputable def psiFun (x : E) : ℝ := x 1 * etaBump x

private noncomputable def testField (x : E) : E :=
  (fderiv ℝ psiFun x (e2 1)) • e2 0 - (fderiv ℝ psiFun x (e2 0)) • e2 1

private lemma psiFun_contDiff : ContDiff ℝ (⊤ : ℕ∞) psiFun :=
  ((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).contDiff).mul etaBump.contDiff

private lemma testField_props :
    ContDiff ℝ (⊤ : ℕ∞) testField ∧ HasCompactSupport testField ∧ tsupport testField ⊆ Ω ∧
    (∀ x : E, fderiv ℝ (fun z => testField z 0) x (e2 0) +
      fderiv ℝ (fun z => testField z 1) x (e2 1) = 0) ∧
    (∀ x ∈ Metric.ball (0 : E) (3 / 2), testField x 0 = 1 ∧ testField x 1 = 0) := by
  have hpsi := psiFun_contDiff
  have hfd_psi : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ psiFun) :=
    hpsi.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) testField :=
    ((hfd_psi.clm_apply contDiff_const).smul contDiff_const).sub
      ((hfd_psi.clm_apply contDiff_const).smul contDiff_const)
  have htsub : tsupport testField ⊆ Metric.closedBall (0 : E) (9 / 5) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra hnot
    have hopen : IsOpen (Metric.closedBall (0 : E) (9 / 5))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hev : psiFun =ᶠ[nhds x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      have hy0 : etaBump y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support etaBump := hne
        rw [etaBump.support_eq] at hmem
        exact hy (Metric.ball_subset_closedBall hmem)
      simp [psiFun, hy0]
    have hfd0 : fderiv ℝ psiFun x = 0 := hev.fderiv_eq.trans (by simp)
    exact hx (by simp [testField, hfd0])
  have hts_om : tsupport testField ⊆ Ω :=
    htsub.trans (Metric.closedBall_subset_ball (by norm_num))
  have hcomp : HasCompactSupport testField :=
    (isCompact_closedBall (0 : E) (9 / 5)).of_isClosed_subset (isClosed_tsupport testField) htsub
  have hdiv : ∀ x : E, fderiv ℝ (fun z => testField z 0) x (e2 0) +
      fderiv ℝ (fun z => testField z 1) x (e2 1) = 0 := by
    intro x
    have hc0 : (fun z => testField z 0) = fun z => fderiv ℝ psiFun z (e2 1) := by
      ext z; simp [testField, e2]
    have hc1 : (fun z => testField z 1) = fun z => -fderiv ℝ psiFun z (e2 0) := by
      ext z; simp [testField, e2]
    rw [hc0, hc1]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ psiFun) x :=
      hfd_psi.differentiable (by simp) x
    have h1 : fderiv ℝ (fun z => fderiv ℝ psiFun z (e2 1)) x (e2 0) =
        fderiv ℝ (fderiv ℝ psiFun) x (e2 0) (e2 1) := by
      rw [fderiv_clm_apply hfd_diff (differentiableAt_const _)]; simp
    have h2 : fderiv ℝ (fun z => -fderiv ℝ psiFun z (e2 0)) x (e2 1) =
        -(fderiv ℝ (fderiv ℝ psiFun) x (e2 1) (e2 0)) := by
      have hneg : (fun z => -fderiv ℝ psiFun z (e2 0)) = -(fun z => fderiv ℝ psiFun z (e2 0)) := rfl
      rw [hneg, fderiv_neg, neg_apply,
        fderiv_clm_apply hfd_diff (differentiableAt_const _)]
      simp
    rw [h1, h2, (hpsi.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)) (e2 0) (e2 1)]
    ring
  have hball : ∀ x ∈ Metric.ball (0 : E) (3 / 2), testField x 0 = 1 ∧ testField x 1 = 0 := by
    intro x hx
    have hx_in : x ∈ Metric.ball (0 : E) (8 / 5) :=
      Metric.ball_subset_ball (by norm_num) hx
    have hev : psiFun =ᶠ[nhds x] fun z => z 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with y hy
      have hy1 : etaBump y = 1 := etaBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [psiFun, hy1]
    have hproj : fderiv ℝ (fun z : E => z 1) x = (EuclideanSpace.proj 1 : E →L[ℝ] ℝ) :=
      (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hfd : fderiv ℝ psiFun x = (EuclideanSpace.proj 1 : E →L[ℝ] ℝ) :=
      hev.fderiv_eq.trans hproj
    simp [testField, hfd, e2]
  exact ⟨hcd, hcomp, hts_om, hdiv, hball⟩

private noncomputable def toE (p : ℝ × ℝ) : E :=
  (WithLp.toLp 2 ![p.1, p.2] : E)

private lemma toE_measurePreserving : MeasurePreserving toE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma toE_measurableEmbedding : MeasurableEmbedding toE :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding

private lemma toE_hasDerivAt_fst (a b : ℝ) : HasDerivAt (fun s => toE (s, b)) (e2 0) a := by
  have hfn : (fun s => toE (s, b)) = fun s => toE (0, b) + s • e2 0 := by
    ext s i; fin_cases i <;> simp [toE, e2]
  rw [hfn]
  simpa using ((hasDerivAt_id a).smul_const (e2 0)).const_add (toE (0, b))

private lemma toE_hasDerivAt_snd (a b : ℝ) : HasDerivAt (fun s => toE (a, s)) (e2 1) b := by
  have hfn : (fun s => toE (a, s)) = fun s => toE (a, 0) + s • e2 1 := by
    ext s i; fin_cases i <;> simp [toE, e2]
  rw [hfn]
  simpa using ((hasDerivAt_id b).smul_const (e2 1)).const_add (toE (a, 0))

private lemma preimage_toE_omega : toE ⁻¹' Ω = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 4} := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Ω, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, toE]
  norm_num

private lemma mem_closure_omega_of_sq_le (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 4) :
    toE (a, b) ∈ closure Ω := by
  rw [closure_ball (0 : E) (by norm_num), Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, toE]; linarith

private lemma mem_frontier_omega_of_sq_eq (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 4) :
    toE (a, b) ∈ frontier Ω := by
  rw [frontier_ball (0 : E) (by norm_num), Metric.mem_sphere, dist_zero_right,
    ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, toE]; linarith

private lemma div_zero_integral_first (g0 g1 : E → ℝ)
    (hc0 : ContinuousOn g0 (closure Ω)) (hc1 : ContinuousOn g1 (closure Ω))
    (hb0 : ∀ x ∈ frontier Ω, g0 x = 0) (hb1 : ∀ x ∈ frontier Ω, g1 x = 0)
    (hd0 : ContDiffOn ℝ 2 g0 Ω) (hd1 : ContDiffOn ℝ 2 g1 Ω)
    (hm0 : ∃ M : ℝ, ∀ x ∈ Ω, ‖fderiv ℝ g0 x‖ ≤ M)
    (hm1 : ∃ M : ℝ, ∀ x ∈ Ω, ‖fderiv ℝ g1 x‖ ≤ M)
    (hdiv : ∀ x ∈ Ω, fderiv ℝ g0 x (e2 0) + fderiv ℝ g1 x (e2 1) = 0) :
    ∫ x in Ω, g0 x = 0 := by
  let p0 (x : E) : ℝ := g0 x + x 0 * fderiv ℝ g0 x (e2 0)
  let p1 (x : E) : ℝ := x 0 * fderiv ℝ g1 x (e2 1)
  have hmeas_ball : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hvol_lt : volume Ω < ⊤ := measure_ball_lt_top
  have hcl_compact : IsCompact (closure Ω) := by
    rw [closure_ball (0 : E) (by norm_num)]; exact isCompact_closedBall 0 2
  obtain ⟨B0, hB0⟩ := hcl_compact.exists_bound_of_continuousOn hc0
  obtain ⟨M0, hM0⟩ := hm0
  obtain ⟨M1, hM1⟩ := hm1
  have hp0_int : IntegrableOn p0 Ω := by
    have hmeas : AEStronglyMeasurable p0 (volume.restrict Ω) :=
      ((hc0.mono subset_closure).add ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).continuous.continuousOn.mul
        ((hd0.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply
          continuousOn_const))).aestronglyMeasurable hmeas_ball
    refine IntegrableOn.of_bound hvol_lt hmeas (B0 + 2 * M0) ?_
    filter_upwards [ae_restrict_mem hmeas_ball] with x hx
    have hx0 : ‖x 0‖ ≤ 2 := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      rw [Metric.mem_ball, dist_zero_right] at hx; linarith
    have hfd_le : ‖fderiv ℝ g0 x (e2 0)‖ ≤ M0 := by
      calc ‖fderiv ℝ g0 x (e2 0)‖ ≤ ‖fderiv ℝ g0 x‖ * ‖e2 0‖ := (fderiv ℝ g0 x).le_opNorm (e2 0)
        _ ≤ M0 * 1 := mul_le_mul (hM0 x hx) (by simp [e2]) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hM0 x hx))
        _ = M0 := mul_one _
    calc ‖g0 x + x 0 * fderiv ℝ g0 x (e2 0)‖
        ≤ ‖g0 x‖ + ‖x 0‖ * ‖fderiv ℝ g0 x (e2 0)‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ B0 + 2 * M0 := add_le_add (hB0 x (subset_closure hx))
          (mul_le_mul hx0 hfd_le (norm_nonneg _) (by norm_num))
  have hp1_int : IntegrableOn p1 Ω := by
    have hmeas : AEStronglyMeasurable p1 (volume.restrict Ω) :=
      ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).continuous.continuousOn.mul
        ((hd1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply
          continuousOn_const)).aestronglyMeasurable hmeas_ball
    refine IntegrableOn.of_bound hvol_lt hmeas (2 * M1) ?_
    filter_upwards [ae_restrict_mem hmeas_ball] with x hx
    have hx0 : ‖x 0‖ ≤ 2 := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      rw [Metric.mem_ball, dist_zero_right] at hx; linarith
    have hfd_le : ‖fderiv ℝ g1 x (e2 1)‖ ≤ M1 := by
      calc ‖fderiv ℝ g1 x (e2 1)‖ ≤ ‖fderiv ℝ g1 x‖ * ‖e2 1‖ := (fderiv ℝ g1 x).le_opNorm (e2 1)
        _ ≤ M1 * 1 := mul_le_mul (hM1 x hx) (by simp [e2]) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hM1 x hx))
        _ = M1 := mul_one _
    rw [norm_mul]; exact mul_le_mul hx0 hfd_le (norm_nonneg _) (by norm_num)
  have hpre_meas : MeasurableSet (toE ⁻¹' Ω) := toE_measurableEmbedding.measurable hmeas_ball
  have hint_p0 : ∫ x in Ω, p0 x = 0 := by
    rw [← toE_measurePreserving.setIntegral_preimage_emb toE_measurableEmbedding p0 Ω]
    let F0 : ℝ × ℝ → ℝ := Set.indicator (toE ⁻¹' Ω) (p0 ∘ toE)
    have hF0_int : Integrable F0 (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((toE_measurePreserving.integrableOn_comp_preimage toE_measurableEmbedding).mpr
        hp0_int).integrable_indicator hpre_meas
    rw [← integral_indicator hpre_meas]
    change ∫ p : ℝ × ℝ, F0 p ∂volume = 0
    rw [Measure.volume_eq_prod, integral_prod_symm F0 hF0_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF0_int.prod_left_ae] with b hb_int
    by_cases hb4 : b ^ 2 < 4
    · let L : ℝ := Real.sqrt (4 - b ^ 2)
      have hL0 : 0 < L := Real.sqrt_pos.mpr (sub_pos.mpr hb4)
      have hL2 : L ^ 2 = 4 - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hb4.le)
      have hIoo : (fun a => F0 (a, b)) = Set.indicator (Set.Ioo (-L) L) (fun a => p0 (toE (a, b))) := by
        ext a
        simp only [F0, Set.indicator_apply]
        have hiff : toE (a, b) ∈ Ω ↔ a ∈ Set.Ioo (-L) L := by
          change (a, b) ∈ toE ⁻¹' Ω ↔ _
          rw [preimage_toE_omega, Set.mem_ofPred_eq, Set.mem_Ioo]
          constructor
          · intro h
            have ha2 : a ^ 2 < L ^ 2 := by linarith
            exact abs_lt.mp (by rw [← abs_of_pos hL0]; exact sq_lt_sq.mp ha2)
          · intro ⟨h1, h2⟩; have ha2 : a ^ 2 < L ^ 2 := by nlinarith
            linarith
        by_cases h : toE (a, b) ∈ Ω
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [hIoo, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
      have h_ii : IntervalIntegrable (fun a => p0 (toE (a, b))) volume (-L) L := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have h_on : IntegrableOn (fun a => p0 (toE (a, b))) (Set.Ioo (-L) L) volume := by
          refine hb_int.integrableOn.congr_fun (fun a ha => ?_) measurableSet_Ioo
          rw [hIoo, Set.indicator_of_mem ha]
        exact h_on.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hc_slice : ContinuousOn (fun a => a * g0 (toE (a, b))) (Set.Icc (-L) L) := by
        refine continuousOn_id.mul (hc0.comp ?_ fun a ha => mem_closure_omega_of_sq_le a b ?_)
        · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> continuity)).continuousOn
        · have : a ^ 2 ≤ L ^ 2 := by nlinarith [ha.1, ha.2]
          linarith
      have hd_slice : ∀ a ∈ Set.Ioo (-L) L,
          HasDerivAt (fun s => s * g0 (toE (s, b))) (p0 (toE (a, b))) a := by
        intro a ⟨ha1, ha2⟩
        have ha_mem : toE (a, b) ∈ Ω := by
          change (a, b) ∈ toE ⁻¹' Ω
          rw [preimage_toE_omega, Set.mem_ofPred_eq]; have : a ^ 2 < L ^ 2 := by nlinarith
          linarith
        have hg_diff : DifferentiableAt ℝ g0 (toE (a, b)) :=
          ((hd0.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds ha_mem))
        have hg_deriv : HasDerivAt (fun s => g0 (toE (s, b))) (fderiv ℝ g0 (toE (a, b)) (e2 0)) a :=
          hg_diff.hasFDerivAt.comp_hasDerivAt a (toE_hasDerivAt_fst a b)
        have hmul := (hasDerivAt_id a).mul hg_deriv
        rw [hasDerivAt_iff_tendsto_slope_zero] at hmul ⊢
        simpa [p0, toE] using hmul
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc_slice hd_slice h_ii]
      rw [hb0 _ (mem_frontier_omega_of_sq_eq L b (by linarith)),
        hb0 _ (mem_frontier_omega_of_sq_eq (-L) b (by linarith))]
      simp
    · have hzero : ∀ a : ℝ, F0 (a, b) = 0 := fun a =>
        Set.indicator_of_notMem (by
          rw [preimage_toE_omega, Set.mem_ofPred_eq]; nlinarith [sq_nonneg a]) _
      simp [hzero]
  have hint_p1 : ∫ x in Ω, p1 x = 0 := by
    rw [← toE_measurePreserving.setIntegral_preimage_emb toE_measurableEmbedding p1 Ω]
    let F1 : ℝ × ℝ → ℝ := Set.indicator (toE ⁻¹' Ω) (p1 ∘ toE)
    have hF1_int : Integrable F1 (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((toE_measurePreserving.integrableOn_comp_preimage toE_measurableEmbedding).mpr
        hp1_int).integrable_indicator hpre_meas
    rw [← integral_indicator hpre_meas]
    change ∫ p : ℝ × ℝ, F1 p ∂volume = 0
    rw [Measure.volume_eq_prod, integral_prod F1 hF1_int]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF1_int.prod_right_ae] with a ha_int
    by_cases ha4 : a ^ 2 < 4
    · let L : ℝ := Real.sqrt (4 - a ^ 2)
      have hL0 : 0 < L := Real.sqrt_pos.mpr (sub_pos.mpr ha4)
      have hL2 : L ^ 2 = 4 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha4.le)
      have hIoo : (fun b => F1 (a, b)) = Set.indicator (Set.Ioo (-L) L) (fun b => p1 (toE (a, b))) := by
        ext b
        simp only [F1, Set.indicator_apply]
        have hiff : toE (a, b) ∈ Ω ↔ b ∈ Set.Ioo (-L) L := by
          change (a, b) ∈ toE ⁻¹' Ω ↔ _
          rw [preimage_toE_omega, Set.mem_ofPred_eq, Set.mem_Ioo]
          constructor
          · intro h
            have hb2 : b ^ 2 < L ^ 2 := by linarith
            exact abs_lt.mp (by rw [← abs_of_pos hL0]; exact sq_lt_sq.mp hb2)
          · intro ⟨h1, h2⟩; have hb2 : b ^ 2 < L ^ 2 := by nlinarith
            linarith
        by_cases h : toE (a, b) ∈ Ω
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [hIoo, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
      have h_ii : IntervalIntegrable (fun b => p1 (toE (a, b))) volume (-L) L := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have h_on : IntegrableOn (fun b => p1 (toE (a, b))) (Set.Ioo (-L) L) volume := by
          refine ha_int.integrableOn.congr_fun (fun b hb => ?_) measurableSet_Ioo
          rw [hIoo, Set.indicator_of_mem hb]
        exact h_on.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hc_slice : ContinuousOn (fun b => a * g1 (toE (a, b))) (Set.Icc (-L) L) := by
        refine continuousOn_const.mul (hc1.comp ?_ fun b hb => mem_closure_omega_of_sq_le a b ?_)
        · exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> continuity)).continuousOn
        · have : b ^ 2 ≤ L ^ 2 := by nlinarith [hb.1, hb.2]
          linarith
      have hd_slice : ∀ b ∈ Set.Ioo (-L) L,
          HasDerivAt (fun s => a * g1 (toE (a, s))) (p1 (toE (a, b))) b := by
        intro b ⟨hb1, hb2⟩
        have hb_mem : toE (a, b) ∈ Ω := by
          change (a, b) ∈ toE ⁻¹' Ω
          rw [preimage_toE_omega, Set.mem_ofPred_eq]; have : b ^ 2 < L ^ 2 := by nlinarith
          linarith
        have hg_diff : DifferentiableAt ℝ g1 (toE (a, b)) :=
          ((hd1.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hb_mem))
        have hg_deriv : HasDerivAt (fun s => g1 (toE (a, s))) (fderiv ℝ g1 (toE (a, b)) (e2 1)) b :=
          hg_diff.hasFDerivAt.comp_hasDerivAt b (toE_hasDerivAt_snd a b)
        simpa [p1, toE] using hg_deriv.const_mul a
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc_slice hd_slice h_ii]
      rw [hb1 _ (mem_frontier_omega_of_sq_eq a L (by linarith)),
        hb1 _ (mem_frontier_omega_of_sq_eq a (-L) (by linarith))]
      simp
    · have hzero : ∀ b : ℝ, F1 (a, b) = 0 := fun b =>
        Set.indicator_of_notMem (by
          rw [preimage_toE_omega, Set.mem_ofPred_eq]; nlinarith [sq_nonneg b]) _
      simp [hzero]
  have heq : ∫ x in Ω, g0 x = ∫ x in Ω, (p0 x + p1 x) :=
    setIntegral_congr_fun hmeas_ball fun x hx => by
      dsimp only [p0, p1]
      rw [add_assoc, ← mul_add, hdiv x hx, mul_zero, add_zero]
  rw [heq, integral_add hp0_int hp1_int, hint_p0, hint_p1, add_zero]

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_319443.main) := by
  intro hmain
  obtain ⟨G, P, hStokes, C, hC_pos, hbound⟩ := hmain 2 Ω (le_rfl) omega_smooth_bounded
  obtain ⟨hv_cd, hv_supp, hv_sub, hv_div, hv_ball⟩ := testField_props
  have h0_mem : (0 : E) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hStokes_div := hStokes.div_eq_zero
  have htend1 : Filter.Tendsto (fun t => ∫ x in Ω, ∑ j : Fin 2, G 0 j x 0 t * testField x j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (testField 0 0)) :=
    hStokes.initial_cond 0 0 h0_mem testField hv_cd hv_supp hv_sub
      (fun x => by simpa [Fin.sum_univ_two, e2] using hv_div x)
  have hv0 : testField 0 0 = 1 := (hv_ball 0 (Metric.mem_ball_self (by norm_num))).1
  rw [hv0] at htend1
  obtain ⟨Mv, hMv⟩ := hv_supp.isCompact.exists_bound_of_continuousOn hv_cd.continuous.continuousOn
  have hMv_nn : 0 ≤ Mv := (norm_nonneg _).trans
    (hMv 0 (subset_tsupport testField (fun h => by
      have h0 : testField 0 0 = 0 := by simp [h]
      linarith [hv0, h0])))
  have hvol_lt : volume Ω < ⊤ := measure_ball_lt_top
  have hcl_compact : IsCompact (closure Ω) := by
    rw [closure_ball (0 : E) (by norm_num)]; exact isCompact_closedBall 0 2
  have hlim_zero : Filter.Tendsto (fun t : ℝ => (volume Ω).toReal * ((2 * (Mv + 1)) * C *
      t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hinv : Filter.Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero
    have hpow : Filter.Tendsto (fun u : ℝ => u * Real.exp (-((9 / 4 : ℝ) * u)))
        Filter.atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hmul : Filter.Tendsto (fun u : ℝ => (9 / 4 : ℝ) * u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      have h1 := h0.comp hmul
      have h2 := h1.const_mul (4 / 9 : ℝ)
      simp only [pow_one, mul_zero] at h2
      refine h2.congr fun u => by simp [Function.comp_apply]; ring
    have hcomp := (hpow.comp hinv).const_mul ((volume Ω).toReal * ((2 * (Mv + 1)) * C))
    simp only [mul_zero] at hcomp
    refine hcomp.congr fun t => ?_
    simp [Function.comp_apply, div_eq_mul_inv]; ring
  have hnorm_bound : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖∫ x in Ω, ∑ j : Fin 2, G 0 j x 0 t * testField x j‖ ≤
        (volume Ω).toReal * ((2 * (Mv + 1)) * C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hg0_int : IntegrableOn (fun x => G 0 0 x 0 t) Ω :=
      ((hStokes.continuous_closure 0 0 0 t h0_mem ht_pos).integrableOn_compact
        hcl_compact).mono_set subset_closure
    have hg0_zero : ∫ x in Ω, G 0 0 x 0 t = 0 :=
      div_zero_integral_first (fun x => G 0 0 x 0 t) (fun x => G 0 1 x 0 t)
        (hStokes.continuous_closure 0 0 0 t h0_mem ht_pos)
        (hStokes.continuous_closure 0 1 0 t h0_mem ht_pos)
        (hStokes.bdry_eq_zero 0 0 0 t h0_mem ht_pos)
        (hStokes.bdry_eq_zero 0 1 0 t h0_mem ht_pos)
        (hStokes.smooth_spatial 0 0 0 t h0_mem ht_pos).1
        (hStokes.smooth_spatial 0 1 0 t h0_mem ht_pos).1
        (hStokes.smooth_spatial 0 0 0 t h0_mem ht_pos).2.2
        (hStokes.smooth_spatial 0 1 0 t h0_mem ht_pos).2.2
        (fun x hx => by simpa [Fin.sum_univ_two, e2] using hStokes_div 0 0 t h0_mem ht_pos x hx)
    let F : E → ℝ := fun x => G 0 0 x 0 t * (testField x 0 - 1) + G 0 1 x 0 t * testField x 1
    have hsub_int : ∫ x in Ω, ∑ j : Fin 2, G 0 j x 0 t * testField x j = ∫ x in Ω, F x := by
      have hrew : (fun x => ∑ j : Fin 2, G 0 j x 0 t * testField x j) =
          fun x => F x + G 0 0 x 0 t := by
        ext x; simp [Fin.sum_univ_two, F]; ring
      have hF_int : IntegrableOn F Ω := by
        have hcF : ContinuousOn F (closure Ω) :=
          ((hStokes.continuous_closure 0 0 0 t h0_mem ht_pos).mul
            (((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).continuous.comp
              hv_cd.continuous).sub continuous_const |>.continuousOn)).add
            ((hStokes.continuous_closure 0 1 0 t h0_mem ht_pos).mul
              (((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).continuous.comp
                hv_cd.continuous).continuousOn))
        exact (hcF.integrableOn_compact hcl_compact).mono_set subset_closure
      rw [hrew, integral_add hF_int hg0_int, hg0_zero, add_zero]
    rw [hsub_int]
    calc ‖∫ x in Ω, F x‖
        ≤ ((2 * (Mv + 1)) * C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t)) * volume.real Ω := by
          refine norm_setIntegral_le_of_norm_le_const hvol_lt fun x hx => ?_
          by_cases hx_in : x ∈ Metric.ball (0 : E) (3 / 2)
          · have hvb := hv_ball x hx_in
            simp only [F, hvb.1, hvb.2, sub_self, mul_zero, add_zero, norm_zero]
            positivity
          · have hdist : 3 / 2 ≤ dist x 0 := by
              rw [Metric.mem_ball, not_lt] at hx_in; exact hx_in
            have hpow_eq : t ^ (-(2 : ℝ) / 2) = t⁻¹ := by
              rw [show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
            have hexp_le : Real.exp (-dist x 0 ^ 2 / t) ≤ Real.exp (-(9 / 4 : ℝ) / t) := by
              rw [Real.exp_le_exp]
              exact div_le_div_of_nonneg_right (by nlinarith) ht_pos.le
            have hb0 : |G 0 0 x 0 t| ≤ C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t) := by
              have h := hbound 0 0 x 0 t hx h0_mem ht_pos
              rw [Nat.cast_ofNat, hpow_eq] at h
              exact h.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            have hb1 : |G 0 1 x 0 t| ≤ C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t) := by
              have h := hbound 0 1 x 0 t hx h0_mem ht_pos
              rw [Nat.cast_ofNat, hpow_eq] at h
              exact h.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            have htv0 : |testField x 0 - 1| ≤ Mv + 1 := by
              have h0le : |testField x 0| ≤ ‖testField x‖ := PiLp.norm_apply_le (testField x) 0
              have hmx : ‖testField x‖ ≤ Mv := by
                by_cases hs : x ∈ tsupport testField
                · exact hMv x hs
                · simp [image_eq_zero_of_notMem_tsupport hs, hMv_nn]
              have htri := abs_sub (testField x 0) 1
              rw [abs_one] at htri
              linarith
            have htv1 : |testField x 1| ≤ Mv + 1 := by
              have h1le : |testField x 1| ≤ ‖testField x‖ := PiLp.norm_apply_le (testField x) 1
              have hmx : ‖testField x‖ ≤ Mv := by
                by_cases hs : x ∈ tsupport testField
                · exact hMv x hs
                · simp [image_eq_zero_of_notMem_tsupport hs, hMv_nn]
              linarith
            calc ‖F x‖ ≤ |G 0 0 x 0 t| * |testField x 0 - 1| + |G 0 1 x 0 t| * |testField x 1| := by
                  simpa [F, Real.norm_eq_abs, abs_mul] using
                    abs_add_le (G 0 0 x 0 t * (testField x 0 - 1)) (G 0 1 x 0 t * testField x 1)
              _ ≤ (C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t)) * (Mv + 1) +
                  (C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t)) * (Mv + 1) := by
                  refine add_le_add (mul_le_mul hb0 htv0 (abs_nonneg _) (by positivity))
                    (mul_le_mul hb1 htv1 (abs_nonneg _) (by positivity))
              _ = (2 * (Mv + 1)) * C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t) := by ring
      _ = (volume Ω).toReal * ((2 * (Mv + 1)) * C * t⁻¹ * Real.exp (-(9 / 4 : ℝ) / t)) := by
          rw [Measure.real_def]; ring
  have htend0 : Filter.Tendsto (fun t => ∫ x in Ω, ∑ j : Fin 2, G 0 j x 0 t * testField x j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall hnorm_bound)
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

end OMA.P_mo_319443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319443.main) := OMA.P_mo_319443.disproof_main
