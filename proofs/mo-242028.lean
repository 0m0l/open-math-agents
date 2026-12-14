import OMAStatements.S_mo_242028
import Mathlib

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace OMA.P_mo_242028

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def e0 : E2 := EuclideanSpace.single 0 1
noncomputable def e1 : E2 := EuclideanSpace.single 1 1

noncomputable def bump : ContDiffBump (0 : E2) := ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def ψ : E2 → ℝ := bump

noncomputable def curlCLM : (E2 →L[ℝ] ℝ) →L[ℝ] E2 :=
  ((ContinuousLinearMap.apply ℝ ℝ e0).smulRight e1) -
    ((ContinuousLinearMap.apply ℝ ℝ e1).smulRight e0)

noncomputable def φ (x : E2) : E2 := curlCLM (fderiv ℝ ψ x)

lemma ψ_contDiff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ :=
  bump.contDiff (n := ⊤)

lemma ψ_zero_eq_one : ψ 0 = 1 :=
  bump.one_of_mem_closedBall (by simp [bump])

lemma ψ_eq_zero_of_norm_gt_two {x : E2} (hx : 2 < ‖x‖) : ψ x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support ψ := hne
  rw [show Function.support ψ = Metric.ball (0 : E2) 2 from bump.support_eq] at hmem
  rw [Metric.mem_ball, dist_zero_right] at hmem
  linarith

lemma φ_contDiff : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ := by
  have h1 : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fderiv ℝ ψ) :=
    ψ_contDiff.fderiv_right (m := (↑(⊤ : ENat) : WithTop ENat)) (by simp)
  exact curlCLM.contDiff.comp h1

lemma φ_eq_zero_of_two_lt_norm {x : E2} (hx : 2 < ‖x‖) : φ x = 0 := by
  have hopen : IsOpen {y : E2 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hderiv : fderiv ℝ ψ x = 0 := by
    have heq : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ψ_eq_zero_of_norm_gt_two hy
    rw [heq.fderiv_eq]
    simp
  simp [φ, hderiv]

lemma φ_support_subset : Function.support φ ⊆ Metric.closedBall (0 : E2) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (φ_eq_zero_of_two_lt_norm hgt)

lemma φ_trace_zero (x : E2) :
    LinearMap.trace ℝ E2 (fderiv ℝ φ x).toLinearMap = 0 := by
  have hψ_smooth : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ := ψ_contDiff
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ_smooth.fderiv_right (m := (↑(⊤ : ENat) : WithTop ENat)) (by simp)).differentiable
      (by simp) x
  have hfd : fderiv ℝ φ x = curlCLM.comp (fderiv ℝ (fderiv ℝ ψ) x) :=
    (curlCLM.hasFDerivAt.comp x hf_diff.hasFDerivAt).fderiv
  have hsymm : IsSymmSndFDerivAt ℝ ψ x :=
    (hψ_smooth.contDiffAt).isSymmSndFDerivAt
      (by
        rw [minSmoothness, if_pos (inferInstance : IsRCLikeNormedField ℝ)]
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
  simp only [b, Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hfd,
    ContinuousLinearMap.comp_apply, curlCLM, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e0 := rfl
  have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = e1 := rfl
  rw [he0, he1]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, PiLp.single_apply]
  simp only [Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, mul_zero, sub_zero,
    one_ne_zero, zero_sub]
  have hsym := hsymm.eq (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  linarith

lemma φ_ne_zero : ∃ x : E2, φ x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hderiv : ∀ x : E2, fderiv ℝ ψ x = 0 := by
    intro x
    have hx := hall x
    have hc0 : (φ x) 0 = 0 := by rw [hx]; rfl
    have hc1 : (φ x) 1 = 0 := by rw [hx]; rfl
    simp only [φ, curlCLM, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.apply_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      e0, e1, PiLp.single_apply] at hc0 hc1
    simp only [Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, mul_zero, sub_zero,
      one_ne_zero, zero_sub, neg_eq_zero] at hc0 hc1
    change (fderiv ℝ ψ x) e1 = 0 at hc0
    change (fderiv ℝ ψ x) e0 = 0 at hc1
    ext v
    have hv : v = (v 0) • e0 + (v 1) • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1]
    rw [hv, map_add, map_smul, map_smul, hc0, hc1]
    simp
  have hψ_diff : Differentiable ℝ ψ :=
    ψ_contDiff.differentiable (by simp)
  have hconst := is_const_of_fderiv_eq_zero hψ_diff hderiv ((3 : ℝ) • e0) 0
  have h0 : ψ 0 = 1 := ψ_zero_eq_one
  have h3 : ψ ((3 : ℝ) • e0) = 0 := by
    apply ψ_eq_zero_of_norm_gt_two
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    rw [he0_norm, mul_one]
    norm_num
  linarith

noncomputable def shift (m : ℕ) : E2 := ((5 * m : ℕ) : ℝ) • e0

lemma shift_zero : shift 0 = 0 := by simp [shift]

noncomputable def fm (m : ℕ) (x : E2) : E2 := φ (x - shift m)

lemma fm_contDiff (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fm m) :=
  φ_contDiff.comp (contDiff_id.sub contDiff_const)

lemma fm_support_subset (m : ℕ) :
    Function.support (fm m) ⊆ Metric.closedBall (shift m) 2 := by
  intro x hx
  have h := φ_support_subset hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using h

lemma fm_hasCompactSupport (m : ℕ) : HasCompactSupport (fm m) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (shift m) 2)
    (fm_support_subset m)

lemma fm_isTestField (m : ℕ) : OMA.S_mo_242028.IsTestField (Set.univ : Set E2) (fm m) := by
  refine ⟨fm_contDiff m, fm_hasCompactSupport m, Set.subset_univ _, ?_⟩
  intro x
  have hfd : fderiv ℝ (fm m) x = fderiv ℝ φ (x - shift m) := by
    change fderiv ℝ (fun y => φ (y - shift m)) x = _
    rw [fderiv_comp_sub]
  rw [hfd]
  exact φ_trace_zero (x - shift m)

lemma fderiv_fm_eq (m : ℕ) (x : E2) : fderiv ℝ (fm m) x = fderiv ℝ φ (x - shift m) := by
  change fderiv ℝ (fun y => φ (y - shift m)) x = _
  rw [fderiv_comp_sub]

lemma fderiv_fm_support_subset (m : ℕ) :
    Function.support (fderiv ℝ (fm m)) ⊆ Metric.closedBall (shift m) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen {y : E2 | 2 < ‖y - shift m‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have heq : fm m =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hgt] with y hy
    exact φ_eq_zero_of_two_lt_norm hy
  have h0 : fderiv ℝ (fm m) x = 0 := by
    rw [heq.fderiv_eq]
    simp
  exact hx h0

lemma fderiv_fm_hasCompactSupport (m : ℕ) : HasCompactSupport (fderiv ℝ (fm m)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (shift m) 2)
    (fderiv_fm_support_subset m)

lemma shift_dist_gt {m k : ℕ} (hmk : m ≠ k) : 4 < dist (shift m) (shift k) := by
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  rw [dist_eq_norm, shift, shift, ← sub_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hmk with h | h
  · have hcast : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    have : 5 ≤ |((5 * m : ℕ) : ℝ) - ((5 * k : ℕ) : ℝ)| := by
      push_cast
      rw [abs_of_neg (by linarith)]
      linarith
    linarith
  · have hcast : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    have : 5 ≤ |((5 * m : ℕ) : ℝ) - ((5 * k : ℕ) : ℝ)| := by
      push_cast
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith

lemma disjoint_balls {m k : ℕ} (hmk : m ≠ k) (x : E2) :
    ¬ (x ∈ Metric.closedBall (shift m) 2 ∧ x ∈ Metric.closedBall (shift k) 2) := by
  rintro ⟨hm, hk⟩
  have hd : dist (shift m) (shift k) ≤ 4 := by
    calc dist (shift m) (shift k)
        ≤ dist (shift m) x + dist x (shift k) := dist_triangle _ _ _
      _ = dist x (shift m) + dist x (shift k) := by rw [dist_comm (shift m) x]
      _ ≤ 2 + 2 := add_le_add hm hk
      _ = 4 := by norm_num
  linarith [shift_dist_gt hmk]

lemma ae_eq_sum_toLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E2} (g : ℕ → E2 → G) (hmem : ∀ m, MemLp (g m) 2 μ)
    (F : Finset ℕ) (s : ℕ → ℝ) :
    (⇑(∑ m ∈ F, s m • (hmem m).toLp (g m)) : E2 → G) =ᵐ[μ] fun x => ∑ m ∈ F, s m • g m x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero G 2 μ] with x hx
    exact hx
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (s a • (hmem a).toLp (g a)) (∑ m ∈ F, s m • (hmem m).toLp (g m))
    have hsmul := Lp.coeFn_smul (s a) ((hmem a).toLp (g a))
    have hto := (hmem a).coeFn_toLp
    filter_upwards [hadd, hsmul, hto, ih] with x hx_add hx_smul hx_to hx_ih
    rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, hx_to, hx_ih]

lemma lp_sum_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℕ → E2 → G)
    (hcont : ∀ m, Continuous (g m))
    (hsupp : ∀ m, Function.support (g m) ⊆ Metric.closedBall (shift m) 2)
    (hshift : ∀ m x, g m x = g 0 (x - shift m))
    (hmem : ∀ m, MemLp (g m) 2 (volume.restrict (Set.univ : Set E2)))
    (F : Finset ℕ) (s : ℕ → ℝ) (hs : ∀ m, s m = 1 ∨ s m = -1) :
    ‖∑ m ∈ F, s m • (hmem m).toLp (g m)‖ ≤ Real.sqrt F.card * ‖(hmem 0).toLp (g 0)‖ := by
  have hae := ae_eq_sum_toLp g hmem F s
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae hae,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hnorm0 : ‖(hmem 0).toLp (g 0)‖ =
      ((∫⁻ x, ‖g 0 x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)).toReal := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae (hmem 0).coeFn_toLp,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      Measure.restrict_univ]
    simp
  rw [hnorm0, Measure.restrict_univ]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hpt : ∀ x : E2, ‖∑ m ∈ F, s m • g m x‖ₑ ^ (2 : ℝ) = ∑ m ∈ F, ‖g m x‖ₑ ^ (2 : ℝ) := by
    intro x
    by_cases hzero : ∀ m ∈ F, g m x = 0
    · have h1 : (∑ m ∈ F, s m • g m x) = 0 := Finset.sum_eq_zero (fun m hm => by simp [hzero m hm])
      have h2 : (∑ m ∈ F, ‖g m x‖ₑ ^ (2 : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun m hm => by simp [hzero m hm])
      rw [h1, h2]
      simp
    · push Not at hzero
      obtain ⟨m₀, hm₀F, hm₀ne⟩ := hzero
      have hx_ball : x ∈ Metric.closedBall (shift m₀) 2 := hsupp m₀ hm₀ne
      have hother : ∀ m ∈ F, m ≠ m₀ → g m x = 0 := by
        intro m _ hne
        by_contra hne0
        exact disjoint_balls hne x ⟨hsupp m hne0, hx_ball⟩
      have hs1 : ∑ m ∈ F, s m • g m x = s m₀ • g m₀ x :=
        Finset.sum_eq_single m₀ (fun m hm hne => by simp [hother m hm hne])
          (fun h => absurd hm₀F h)
      have hs2 : ∑ m ∈ F, ‖g m x‖ₑ ^ (2 : ℝ) = ‖g m₀ x‖ₑ ^ (2 : ℝ) :=
        Finset.sum_eq_single m₀ (fun m hm hne => by simp [hother m hm hne])
          (fun h => absurd hm₀F h)
      rw [hs1, hs2, enorm_smul]
      have hsnorm : ‖s m₀‖ₑ = 1 := by
        rcases hs m₀ with h | h <;> simp [h]
      rw [hsnorm, one_mul]
  have hint_eq : (∫⁻ x, ‖∑ m ∈ F, s m • g m x‖ₑ ^ (2 : ℝ) ∂volume) =
      (F.card : ℝ≥0∞) * ∫⁻ x, ‖g 0 x‖ₑ ^ (2 : ℝ) ∂volume := by
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_finsetSum _ (fun m _ =>
      (hcont m).enorm.measurable.pow_const (2 : ℝ))]
    have hterm : ∀ m : ℕ, (∫⁻ x, ‖g m x‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ x, ‖g 0 x‖ₑ ^ (2 : ℝ) ∂volume := by
      intro m
      simp_rw [hshift m]
      exact MeasureTheory.lintegral_sub_right_eq_self (fun y => ‖g 0 y‖ₑ ^ (2 : ℝ)) (shift m)
    simp_rw [hterm]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hint_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.sqrt_eq_rpow, one_div]

lemma lp_norm_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℕ → E2 → G)
    (hshift : ∀ m x, g m x = g 0 (x - shift m))
    (hmem : ∀ m, MemLp (g m) 2 (volume.restrict (Set.univ : Set E2))) (m : ℕ) :
    ‖(hmem m).toLp (g m)‖ = ‖(hmem 0).toLp (g 0)‖ := by
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (hmem m).coeFn_toLp,
    MeasureTheory.eLpNorm_congr_ae (hmem 0).coeFn_toLp,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    Measure.restrict_univ]
  congr 2
  simp_rw [hshift m]
  exact MeasureTheory.lintegral_sub_right_eq_self (fun y => ‖g 0 y‖ₑ ^ (2 : ℝ)) (shift m)

lemma fm0_norm_pos (hmem0 : MemLp (fm 0) 2 (volume.restrict (Set.univ : Set E2))) :
    0 < ‖hmem0.toLp (fm 0)‖ := by
  obtain ⟨x₀, hx₀⟩ := φ_ne_zero
  have hfm0 : fm 0 = φ := by
    ext x
    simp [fm, shift_zero]
  have hcont : Continuous (fun x : E2 => ‖fm 0 x‖) := (fm_contDiff 0).continuous.norm
  have hfm0_ne : fm 0 x₀ ≠ 0 := by rw [hfm0]; exact hx₀
  have hx₀_pos : 0 < ‖fm 0 x₀‖ := norm_pos_iff.mpr hfm0_ne
  have hnhds : ∀ᶠ x in 𝓝 x₀, ‖fm 0 x₀‖ / 2 < ‖fm 0 x‖ :=
    (hcont.tendsto x₀).eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let c : ℝ≥0∞ := (‖fm 0 x₀‖ₑ / 2) ^ (2 : ℝ)
  have hc_pos : 0 < c := by
    dsimp [c]
    apply ENNReal.rpow_pos
    · exact ENNReal.div_pos (enorm_ne_zero.mpr hfm0_ne) (by norm_num)
    · exact ENNReal.div_ne_top (by simp) (by norm_num)
  have hball_pos : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr_pos
  have hint_pos : 0 < ∫⁻ x, ‖fm 0 x‖ₑ ^ (2 : ℝ) ∂volume := by
    calc 0 < c * volume (Metric.ball x₀ r) :=
          ENNReal.mul_pos hc_pos.ne' hball_pos.ne'
      _ = ∫⁻ _ in Metric.ball x₀ r, c ∂volume := by
          rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball x₀ r, ‖fm 0 x‖ₑ ^ (2 : ℝ) ∂volume := by
          apply MeasureTheory.setLIntegral_mono' measurableSet_ball
          intro x hx
          have hlt : ‖fm 0 x₀‖ / 2 < ‖fm 0 x‖ := hr_sub x hx
          have hle : ‖fm 0 x₀‖ₑ / 2 ≤ ‖fm 0 x‖ₑ := by
            calc ‖fm 0 x₀‖ₑ / 2 = ENNReal.ofReal ‖fm 0 x₀‖ / ENNReal.ofReal (2 : ℝ) := by
                  rw [ofReal_norm, ENNReal.ofReal_ofNat]
              _ = ENNReal.ofReal (‖fm 0 x₀‖ / 2) := (ENNReal.ofReal_div_of_pos (by norm_num)).symm
              _ ≤ ENNReal.ofReal ‖fm 0 x‖ := ENNReal.ofReal_le_ofReal (le_of_lt hlt)
              _ = ‖fm 0 x‖ₑ := ofReal_norm (fm 0 x)
          dsimp [c]
          exact ENNReal.rpow_le_rpow hle (by norm_num)
      _ ≤ ∫⁻ x, ‖fm 0 x‖ₑ ^ (2 : ℝ) ∂volume :=
          MeasureTheory.setLIntegral_le_lintegral _ _
  have hint_lt_top : ∫⁻ x, ‖fm 0 x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have hel := hmem0.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      Measure.restrict_univ] at hel
    simp only [ENNReal.toReal_ofNat, one_div] at hel
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hel
    simp at hel
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae hmem0.coeFn_toLp,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    Measure.restrict_univ]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.toReal_pos ?_ ?_
  · exact (ENNReal.rpow_pos hint_pos hint_lt_top.ne).ne'
  · exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hint_lt_top.ne).ne

lemma submodule_prod_sum_norm {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H₀ : Submodule ℝ X) (V₀ : Submodule ℝ (↥H₀ × Y))
    (u : ℕ → ↥V₀) (p1 : ℕ → X) (p2 : ℕ → Y)
    (hp1 : ∀ m, ((u m).1.1 : X) = p1 m) (hp2 : ∀ m, (u m).1.2 = p2 m)
    (F : Finset ℕ) (s : ℕ → ℝ) :
    ‖∑ m ∈ F, s m • u m‖ = max ‖∑ m ∈ F, s m • p1 m‖ ‖∑ m ∈ F, s m • p2 m‖ := by
  change ‖((∑ m ∈ F, s m • u m).1 : ↥H₀ × Y)‖ = _
  rw [Prod.norm_def]
  change max ‖((∑ m ∈ F, s m • u m).1.1 : X)‖ ‖(∑ m ∈ F, s m • u m).1.2‖ = _
  congr 1
  · rw [AddSubmonoidClass.coe_finsetSum, Prod.fst_sum, AddSubmonoidClass.coe_finsetSum]
    refine congrArg norm (Finset.sum_congr rfl fun m _ => ?_)
    rw [Submodule.coe_smul, Prod.smul_fst, Submodule.coe_smul, hp1 m]
  · rw [AddSubmonoidClass.coe_finsetSum, Prod.snd_sum]
    refine congrArg norm (Finset.sum_congr rfl fun m _ => ?_)
    rw [Submodule.coe_smul, Prod.smul_snd, hp2 m]

lemma weak_tendsto_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (uₘ : ℕ → W) (M : ℝ) (_hM_nonneg : 0 ≤ M)
    (hsum_V : ∀ (F : Finset ℕ) (s : ℕ → ℝ), (∀ m, s m = 1 ∨ s m = -1) →
      ‖∑ m ∈ F, s m • uₘ m‖ ≤ Real.sqrt F.card * M)
    (ℓ : W →L[ℝ] ℝ) :
    Filter.Tendsto (fun m => ℓ (uₘ m)) Filter.atTop (𝓝 (ℓ 0)) := by
  rw [ContinuousLinearMap.map_zero ℓ, Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hinf : ∀ N : ℕ, ∃ m ≥ N, ε ≤ |ℓ (uₘ m)| := by
    intro N
    obtain ⟨m, hmN, hdist⟩ := hnot N
    exact ⟨m, hmN, by simpa [Real.dist_eq] using hdist⟩
  choose next hnext_ge hnext_val using hinf
  let idx : ℕ → ℕ := Nat.rec (next 0) (fun _ ih => next (ih + 1))
  have hidx_strict : StrictMono idx := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    have hge : idx k + 1 ≤ next (idx k + 1) := hnext_ge (idx k + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self (idx k)) hge
  have hidx_val : ∀ k, ε ≤ |ℓ (uₘ (idx k))| := by
    intro k
    cases k with
    | zero => exact hnext_val 0
    | succ k => exact hnext_val (idx k + 1)
  obtain ⟨K, hK⟩ := exists_nat_gt ((‖ℓ‖ * M / ε) ^ 2)
  have hK_pos : 0 < K := by
    by_contra hK0
    have : K = 0 := by omega
    subst this
    have : (0 : ℝ) ≤ (‖ℓ‖ * M / ε) ^ 2 := sq_nonneg _
    linarith
  let F : Finset ℕ := (Finset.range K).image idx
  have hF_card : F.card = K :=
    (Finset.card_image_of_injective _ hidx_strict.injective).trans (Finset.card_range K)
  let s : ℕ → ℝ := fun m => if 0 ≤ ℓ (uₘ m) then 1 else -1
  have hs : ∀ m, s m = 1 ∨ s m = -1 := fun m => by
    dsimp [s]; split_ifs <;> simp
  have hsum_ge : (K : ℝ) * ε ≤ ℓ (∑ m ∈ F, s m • uₘ m) := by
    rw [map_sum]
    calc (K : ℝ) * ε = ∑ _m ∈ F, ε := by rw [Finset.sum_const, hF_card, nsmul_eq_mul]
      _ ≤ ∑ m ∈ F, s m * ℓ (uₘ m) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_image] at hm
          obtain ⟨k, _, rfl⟩ := hm
          have hval := hidx_val k
          dsimp [s]
          split_ifs with h0
          · rw [one_mul, ← abs_of_nonneg h0]; exact hval
          · push Not at h0; rw [neg_one_mul, ← abs_of_neg h0]; exact hval
      _ = ∑ m ∈ F, ℓ (s m • uₘ m) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [map_smul, smul_eq_mul]
  have hsum_le : ℓ (∑ m ∈ F, s m • uₘ m) ≤ ‖ℓ‖ * Real.sqrt K * M := by
    calc ℓ (∑ m ∈ F, s m • uₘ m)
        ≤ ‖ℓ (∑ m ∈ F, s m • uₘ m)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖∑ m ∈ F, s m • uₘ m‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (Real.sqrt K * M) := by
          gcongr
          simpa [hF_card] using hsum_V F s hs
      _ = ‖ℓ‖ * Real.sqrt K * M := by ring
  have h1 : (K : ℝ) * ε ≤ ‖ℓ‖ * Real.sqrt K * M := le_trans hsum_ge hsum_le
  have h2 : (K : ℝ) ≤ Real.sqrt K * (‖ℓ‖ * M / ε) := by
    rw [mul_div_assoc', le_div_iff₀ hε]
    linarith
  have hsqK : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK_pos)
  have hK_eq : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt (by positivity)).symm
  have h3 : Real.sqrt K ≤ ‖ℓ‖ * M / ε := by
    nlinarith
  have h4 : (K : ℝ) ≤ (‖ℓ‖ * M / ε) ^ 2 := by
    calc (K : ℝ) = (Real.sqrt K) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (‖ℓ‖ * M / ε) ^ 2 := sq_le_sq' (by linarith) h3
  linarith

end OMA.P_mo_242028

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242028.main) := by
  intro hmain
  have hspec := hmain 2 (Set.univ : Set OMA.P_mo_242028.E2) 2 isOpen_univ (le_refl 2) (by
    intro x hx
    simp at hx)
  let μ : Measure OMA.P_mo_242028.E2 := volume.restrict Set.univ
  have hfm_memLp : ∀ m : ℕ, MemLp (OMA.P_mo_242028.fm m) 2 μ := fun m =>
    (OMA.P_mo_242028.fm_contDiff m).continuous.memLp_of_hasCompactSupport
      (OMA.P_mo_242028.fm_hasCompactSupport m)
  have hdf_cont : ∀ m : ℕ, Continuous (fderiv ℝ (OMA.P_mo_242028.fm m)) := fun m =>
    ((OMA.P_mo_242028.fm_contDiff m).fderiv_right (m := (↑(⊤ : ENat) : WithTop ENat))
      (by simp)).continuous
  have hdf_memLp : ∀ m : ℕ, MemLp (fderiv ℝ (OMA.P_mo_242028.fm m)) 2 μ := fun m =>
    (hdf_cont m).memLp_of_hasCompactSupport (OMA.P_mo_242028.fderiv_fm_hasCompactSupport m)
  let p1 : ℕ → OMA.S_mo_242028.FieldL2 (Set.univ : Set OMA.P_mo_242028.E2) :=
    fun m => (hfm_memLp m).toLp (OMA.P_mo_242028.fm m)
  let p2 : ℕ → OMA.S_mo_242028.DerivativeL2 (Set.univ : Set OMA.P_mo_242028.E2) :=
    fun m => (hdf_memLp m).toLp (fderiv ℝ (OMA.P_mo_242028.fm m))
  have hp_graph : ∀ m : ℕ,
      (p1 m, p2 m) ∈ OMA.S_mo_242028.testGraphs (Set.univ : Set OMA.P_mo_242028.E2) := fun m =>
    ⟨OMA.P_mo_242028.fm m, OMA.P_mo_242028.fm_isTestField m,
      (hfm_memLp m).coeFn_toLp, (hdf_memLp m).coeFn_toLp⟩
  have hp1_H : ∀ m : ℕ, p1 m ∈ OMA.S_mo_242028.H (Set.univ : Set OMA.P_mo_242028.E2) := fun m =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(p1 m, p2 m), hp_graph m, rfl⟩)
  let uₘ : ℕ → OMA.S_mo_242028.V (Set.univ : Set OMA.P_mo_242028.E2) := fun m =>
    ⟨(⟨p1 m, hp1_H m⟩, p2 m),
      Submodule.le_topologicalClosure _ (Submodule.subset_span (hp_graph m))⟩
  let M : ℝ := max ‖p1 0‖ ‖p2 0‖
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hsum_V : ∀ (F : Finset ℕ) (s : ℕ → ℝ), (∀ m, s m = 1 ∨ s m = -1) →
      ‖∑ m ∈ F, s m • uₘ m‖ ≤ Real.sqrt F.card * M := by
    intro F s hs
    have h1 : ‖∑ m ∈ F, s m • p1 m‖ ≤ Real.sqrt F.card * ‖p1 0‖ :=
      OMA.P_mo_242028.lp_sum_norm_le OMA.P_mo_242028.fm
        (fun m => (OMA.P_mo_242028.fm_contDiff m).continuous)
        OMA.P_mo_242028.fm_support_subset
        (fun m x => by simp [OMA.P_mo_242028.fm, OMA.P_mo_242028.shift_zero])
        hfm_memLp F s hs
    have h2 : ‖∑ m ∈ F, s m • p2 m‖ ≤ Real.sqrt F.card * ‖p2 0‖ :=
      OMA.P_mo_242028.lp_sum_norm_le (fun m => fderiv ℝ (OMA.P_mo_242028.fm m))
        hdf_cont OMA.P_mo_242028.fderiv_fm_support_subset
        (fun m x => by rw [OMA.P_mo_242028.fderiv_fm_eq, OMA.P_mo_242028.fderiv_fm_eq,
          OMA.P_mo_242028.shift_zero, sub_zero])
        hdf_memLp F s hs
    have hnormV : ‖∑ m ∈ F, s m • uₘ m‖ =
        max ‖∑ m ∈ F, s m • p1 m‖ ‖∑ m ∈ F, s m • p2 m‖ :=
      OMA.P_mo_242028.submodule_prod_sum_norm
        (OMA.S_mo_242028.H (Set.univ : Set OMA.P_mo_242028.E2))
        (OMA.S_mo_242028.V (Set.univ : Set OMA.P_mo_242028.E2))
        uₘ p1 p2 (fun _ => rfl) (fun _ => rfl) F s
    rw [hnormV]
    refine max_le (le_trans h1 ?_) (le_trans h2 ?_)
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
  have hweak : ∀ ℓ : OMA.S_mo_242028.V (Set.univ : Set OMA.P_mo_242028.E2) →L[ℝ] ℝ,
      Filter.Tendsto (fun m => ℓ (uₘ m)) Filter.atTop (𝓝 (ℓ 0)) :=
    OMA.P_mo_242028.weak_tendsto_zero uₘ M hM_nonneg hsum_V
  obtain ⟨seq, _, hconv⟩ := hspec uₘ 0 hweak
  have hnorm_conv : Filter.Tendsto (fun m => ‖(uₘ (seq m)).1.1‖) Filter.atTop (𝓝 ‖(0 :
      OMA.S_mo_242028.FieldL2 (Set.univ : Set OMA.P_mo_242028.E2))‖) :=
    hconv.norm
  rw [norm_zero] at hnorm_conv
  have hconst_norm : ∀ m, ‖(uₘ (seq m)).1.1‖ = ‖p1 0‖ := fun m => by
    change ‖p1 (seq m)‖ = ‖p1 0‖
    exact OMA.P_mo_242028.lp_norm_eq OMA.P_mo_242028.fm
      (fun k x => by simp [OMA.P_mo_242028.fm, OMA.P_mo_242028.shift_zero]) hfm_memLp (seq m)
  simp_rw [hconst_norm] at hnorm_conv
  have hzero : ‖p1 0‖ = 0 := tendsto_const_nhds_iff.mp hnorm_conv
  have hpos : 0 < ‖p1 0‖ := OMA.P_mo_242028.fm0_norm_pos (hfm_memLp 0)
  linarith
