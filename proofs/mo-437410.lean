import OMAStatements.S_mo_437410

namespace OMA.X_mo_437410

open scoped InnerProductSpace BigOperators Topology
open MeasureTheory Metric Filter Set

noncomputable section

def psi (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

lemma psi_contDiff : ContDiff ℝ 1 psi := by
  unfold psi
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma psi_one {s : ℝ} (h : s ≤ 0) : psi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma psi_zero {s : ℝ} (h : 1 ≤ s) : psi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := Real.smoothTransition.nonneg _

lemma psi_le_one (s : ℝ) : psi s ≤ 1 := Real.smoothTransition.le_one _

lemma psi_antitone : Antitone psi := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

lemma dpsi_nonpos (s : ℝ) : deriv psi s ≤ 0 := psi_antitone.deriv_nonpos

lemma dpsi_cont : Continuous (deriv psi) := psi_contDiff.continuous_deriv le_rfl

lemma dpsi_zero_of_neg {s : ℝ} (h : s < 0) : deriv psi s = 0 := by
  have : psi =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with t ht using psi_one (le_of_lt ht)
  rw [this.deriv_eq]; simp

lemma dpsi_zero_of_gt {s : ℝ} (h : 1 < s) : deriv psi s = 0 := by
  have : psi =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with t ht using psi_zero (le_of_lt ht)
  rw [this.deriv_eq]; simp

lemma dpsi_ne {s : ℝ} (h : deriv psi s ≠ 0) : 0 ≤ s ∧ s ≤ 1 := by
  constructor
  · by_contra hc; exact h (dpsi_zero_of_neg (not_le.1 hc))
  · by_contra hc; exact h (dpsi_zero_of_gt (not_le.1 hc))

/-- radial profile of the weight -/
def kap (ε t : ℝ) : ℝ := -(deriv psi ((t ^ 2 - 1) / ε)) * (2 / ε)

lemma kap_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ kap ε t := by
  unfold kap
  have := dpsi_nonpos ((t ^ 2 - 1) / ε)
  have h2 : 0 < 2 / ε := by positivity
  nlinarith

lemma kap_ne {ε t : ℝ} (hε : 0 < ε) (h : kap ε t ≠ 0) : 1 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ε := by
  unfold kap at h
  have h1 : deriv psi ((t ^ 2 - 1) / ε) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  obtain ⟨ha, hb⟩ := dpsi_ne h1
  rw [le_div_iff₀ hε] at ha
  rw [div_le_iff₀ hε] at hb
  constructor <;> linarith

lemma kap_cont (ε : ℝ) : Continuous (kap ε) := by
  unfold kap
  have := dpsi_cont
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phi (ε : ℝ) (x : E) : ℝ := psi ((‖x‖ ^ 2 - 1) / ε)

lemma phi_cont (ε : ℝ) : Continuous (phi (E := E) ε) := by
  unfold phi
  have := psi_contDiff.continuous
  fun_prop

lemma phi_hasFDerivAt (ε : ℝ) (x : E) :
    HasFDerivAt (phi (E := E) ε) ((deriv psi ((‖x‖ ^ 2 - 1) / ε) * (2 / ε)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - 1) / ε) ((1 / ε) • (2 • innerSL ℝ x)) x := by
    have := (h1.sub_const 1).const_mul (1 / ε)
    convert this using 1
    all_goals first | rfl | (ext y; field_simp)
  have h3 : HasDerivAt psi (deriv psi ((‖x‖ ^ 2 - 1) / ε)) ((‖x‖ ^ 2 - 1) / ε) :=
    (psi_contDiff.differentiable (by simp) _).hasDerivAt
  have := h3.comp_hasFDerivAt x h2
  have h4 : HasFDerivAt (phi (E := E) ε)
      (deriv psi ((‖x‖ ^ 2 - 1) / ε) • ((1 / ε) • (2 • innerSL ℝ x))) x := this
  refine h4.congr_fderiv ?_
  ext v
  simp
  ring

lemma phi_fderiv (ε : ℝ) (x v : E) :
    fderiv ℝ (phi (E := E) ε) x v = -(kap ε ‖x‖ * ⟪x, v⟫_ℝ) := by
  rw [(phi_hasFDerivAt ε x).fderiv]
  simp [kap]

lemma phi_eq_zero {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) {x : E} (hx : 2 ≤ ‖x‖) : phi ε x = 0 := by
  apply psi_zero
  rw [le_div_iff₀ hε]
  nlinarith

lemma kap_eq_zero {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) {x : E} (hx : 2 ≤ ‖x‖) : kap ε ‖x‖ = 0 := by
  by_contra h
  have := (kap_ne hε h).2
  nlinarith

lemma phi_compact [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) :
    HasCompactSupport (phi (E := E) ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  apply phi_eq_zero hε hε3
  simp at hx; linarith

lemma kap_compact [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) :
    HasCompactSupport (fun x : E => kap ε ‖x‖) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  apply kap_eq_zero hε hε3
  simp at hx; linarith

variable {ι : Type*} [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma int_mul_phi {G : E → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x => G x * phi ε x) μ :=
  (hG.mul (phi_cont ε)).integrable_of_hasCompactSupport ((phi_compact hε hε1).mul_left)

lemma int_kap_mul {G : E → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x => kap ε ‖x‖ * G x) μ :=
  (((kap_cont ε).comp continuous_norm).mul hG).integrable_of_hasCompactSupport
    ((kap_compact hε hε1).mul_right)

lemma div_cont (basis : OrthonormalBasis ι ℝ E) {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous (OMA.S_mo_437410.divergence basis F) := by
  have hcF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  unfold OMA.S_mo_437410.divergence
  fun_prop

lemma ibp (basis : OrthonormalBasis ι ℝ E) {F : E → E} (hF : ContDiff ℝ 1 F) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x, OMA.S_mo_437410.divergence basis F x * phi ε x ∂μ = ∫ x, kap ε ‖x‖ * ⟪F x, x⟫_ℝ ∂μ := by
  have hcF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hcF : Continuous F := hF.continuous
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have key : ∀ i, ∫ x, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ
      = ∫ x, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ := by
    intro i
    have hd : ∀ x, fderiv ℝ (fun y => ⟪F y, basis i⟫_ℝ) x (basis i)
        = ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ := by
      intro x
      rw [fderiv_inner_apply ℝ (hdF x) (differentiableAt_const _)]
      simp
    have i1 : Integrable (fun x => ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x) μ :=
      int_mul_phi μ (by fun_prop) hε hε1
    have i2 : Integrable (fun x => ⟪F x, basis i⟫_ℝ * -(kap ε ‖x‖ * ⟪x, basis i⟫_ℝ)) μ := by
      have := (int_kap_mul μ (G := fun x => ⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) (by fun_prop)
        hε hε1).neg
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.neg_apply]; ring
    have i3 : Integrable (fun x => ⟪F x, basis i⟫_ℝ * phi ε x) μ :=
      int_mul_phi μ (by fun_prop) hε hε1
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := fun y => ⟪F y, basis i⟫_ℝ) (g := phi ε) (v := basis i)
      (by simpa only [hd] using i1) (by simpa only [phi_fderiv] using i2) i3
      (fun x _ => (hdF x).inner ℝ (differentiableAt_const _)) (fun x _ => (phi_hasFDerivAt ε x).differentiableAt)
    simp only [hd, phi_fderiv] at h
    have e1 : (fun x => ⟪F x, basis i⟫_ℝ * -(kap ε ‖x‖ * ⟪x, basis i⟫_ℝ))
        = fun x => -(kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ)) := by
      ext x; ring
    rw [e1, integral_neg] at h
    linarith
  calc ∫ x, OMA.S_mo_437410.divergence basis F x * phi ε x ∂μ
      = ∫ x, ∑ i, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ := by
        congr 1; ext x; simp only [OMA.S_mo_437410.divergence, Finset.sum_mul]
    _ = ∑ i, ∫ x, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ :=
        integral_finsetSum _ (fun i _ => int_mul_phi μ (by fun_prop) hε hε1)
    _ = ∑ i, ∫ x, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ := by
        simp only [key]
    _ = ∫ x, ∑ i, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ :=
        (integral_finsetSum _ (fun i _ => int_kap_mul μ (by fun_prop) hε hε1)).symm
    _ = ∫ x, kap ε ‖x‖ * ⟪F x, x⟫_ℝ ∂μ := by
        congr 1; ext x
        rw [← Finset.mul_sum, ← basis.sum_inner_mul_inner (F x) x]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm x (basis i)]

def eps (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

lemma eps_le (m : ℕ) : eps m ≤ 1 := by
  unfold eps
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma eps_small {d : ℝ} (hd : 0 < d) : ∀ᶠ m : ℕ in atTop, eps m < d :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hd)

lemma lhs_lim {G : E → ℝ} (hG : Continuous G) :
    Tendsto (fun m : ℕ => ∫ x, G x * phi (eps m) x ∂μ) atTop
      (𝓝 (∫ x in closedBall (0 : E) 1, G x ∂μ)) := by
  rw [← integral_indicator measurableSet_closedBall]
  apply tendsto_integral_of_dominated_convergence
    (fun x => (closedBall (0 : E) 2).indicator (fun x => ‖G x‖) x)
  · intro m; exact (hG.mul (phi_cont _)).aestronglyMeasurable
  · exact (hG.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  · intro m; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E) 2
    · rw [indicator_of_mem hx, norm_mul]
      have h1 : ‖phi (eps m) x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by have := psi_nonneg ((‖x‖ ^ 2 - 1) / eps m); unfold phi; linarith, psi_le_one _⟩
      nlinarith [norm_nonneg (G x), norm_nonneg (phi (eps m) x)]
    · rw [indicator_of_notMem hx]
      have : 2 ≤ ‖x‖ := by simp at hx; linarith
      simp [phi_eq_zero (eps_pos m) (eps_le m) this]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E) 1
    · rw [indicator_of_mem hx]
      have h1 : ∀ m, phi (eps m) x = 1 := by
        intro m
        apply psi_one
        apply div_nonpos_of_nonpos_of_nonneg _ (eps_pos m).le
        have : ‖x‖ ≤ 1 := by simpa using hx
        nlinarith [norm_nonneg x]
      simp only [h1, mul_one]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hx]
      have hx1 : 1 < ‖x‖ := by simpa using hx
      have hd : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eps_small hd] with m hm
      have : phi (eps m) x = 0 := by
        apply psi_zero
        rw [le_div_iff₀ (eps_pos m)]
        linarith
      simp [this]

lemma polar [Nontrivial E] (H : E → ℝ) (a : ℝ → ℝ) :
    ∫ x, H (‖x‖⁻¹ • x) * a ‖x‖ ∂μ =
      (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) *
        ∫ t : Ioi (0 : ℝ), a t ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  calc ∫ x, H (‖x‖⁻¹ • x) * a ‖x‖ ∂μ
      = ∫ x : ({(0)}ᶜ : Set E), H (‖x.1‖⁻¹ • x.1) * a ‖x.1‖ ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x ↦ H (‖x‖⁻¹ • x) * a ‖x‖, restrict_compl_singleton]
    _ = ∫ z, H z.1 * a z.2 ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        simpa using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => H z.1 * a z.2)
    _ = _ := integral_prod_mul (fun θ : sphere (0 : E) 1 => H θ) (fun t : Ioi (0 : ℝ) => a t)

lemma shell_eq {ε : ℝ} (hε : 0 < ε) (H : E → ℝ) (x : E) :
    kap ε ‖x‖ * (‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) = H (‖x‖⁻¹ • x) * (kap ε ‖x‖ * ‖x‖ ^ 2) := by
  by_cases h : kap ε ‖x‖ = 0
  · simp [h]
  · have h1 := (kap_ne hε h).1
    have : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    rw [max_eq_left this]; ring

def cc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) : ℝ :=
  ∫ t : Ioi (0 : ℝ), kap (eps m) t * (t : ℝ) ^ 2
    ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))

lemma polar_kap [Nontrivial E] (m : ℕ) (H : E → ℝ) :
    ∫ x, kap (eps m) ‖x‖ * (‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) ∂μ =
      (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) * cc E m := by
  unfold cc
  rw [← polar μ H (fun t => kap (eps m) t * t ^ 2)]
  congr 1; ext x; exact shell_eq (eps_pos m) H x

lemma mass_eq [Nontrivial E] (m : ℕ) :
    μ.toSphere.real univ * cc E m = ∫ x, kap (eps m) ‖x‖ * ‖x‖ ^ 2 ∂μ := by
  have := polar_kap μ m (fun _ : E => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul] at this
  rw [this]

lemma mass_nonneg [Nontrivial E] (m : ℕ) : 0 ≤ μ.toSphere.real univ * cc E m := by
  rw [mass_eq]
  exact integral_nonneg fun x => mul_nonneg (kap_nonneg (eps_pos m) _) (by positivity)

lemma mass [Nontrivial E] (basis : OrthonormalBasis ι ℝ E) :
    Tendsto (fun m => μ.toSphere.real univ * cc E m) atTop (𝓝 (μ.toSphere.real univ)) := by
  have hid : ContDiff ℝ 1 (fun x : E => x) := contDiff_id
  have hdiv : ∀ x : E, OMA.S_mo_437410.divergence basis (fun x : E => x) x = (Fintype.card ι : ℝ) := by
    intro x
    simp [OMA.S_mo_437410.divergence]
  have h1 : ∀ m, μ.toSphere.real univ * cc E m = ∫ x, (Fintype.card ι : ℝ) * phi (eps m) x ∂μ := by
    intro m
    rw [mass_eq]
    have := ibp μ basis hid (eps_pos m) (eps_le m)
    simp only [hdiv, real_inner_self_eq_norm_sq] at this
    rw [this]
  have h2 := lhs_lim μ (G := fun _ : E => (Fintype.card ι : ℝ)) continuous_const
  have h3 : ∫ x in closedBall (0 : E) 1, (Fintype.card ι : ℝ) ∂μ = μ.toSphere.real univ := by
    rw [setIntegral_const, Measure.toSphere_real_apply_univ,
      Module.finrank_eq_card_basis basis.toBasis, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
  rw [h3] at h2
  exact h2.congr fun m => (h1 m).symm

lemma shell_close {H : E → ℝ} (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ x : E, 1 ≤ ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ 1 + eps m →
      |H x - ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)| ≤ η := by
  have hK : IsCompact (closedBall (0 : E) 2) := isCompact_closedBall _ _
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have huc := hK.uniformContinuousOn_of_continuous hH.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (η / 2) (by positivity)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (by simp))
  filter_upwards [eps_small hδ, eps_small (d := η / (2 * (Mb + 1))) (by positivity)]
    with m hm1 hm2
  intro x hx1 hx2
  have hn1 : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  have hn2 : ‖x‖ ≤ 2 := by nlinarith [eps_le m, norm_nonneg x]
  rw [max_eq_left hn1]
  set y := ‖x‖⁻¹ • x with hy
  have hxpos : 0 < ‖x‖ := by linarith
  have hny : ‖y‖ = 1 := by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hinv : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hxy : dist x y < δ := by
    rw [dist_eq_norm]
    have e1 : x - y = (1 - ‖x‖⁻¹) • x := by rw [hy, sub_smul, one_smul]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have e2 : (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 := by field_simp
    rw [e2]; nlinarith
  have h1 := hδ' x (by simpa using hn2) y (by simp [hny]) hxy
  rw [Real.dist_eq] at h1
  have h2 : |H y| ≤ Mb := hMb y (by simp [hny])
  have h3 : |(‖x‖ ^ 2 - 1) * H y| ≤ η / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have a1 : (‖x‖ ^ 2 - 1) * |H y| ≤ eps m * Mb :=
      mul_le_mul (by linarith) h2 (abs_nonneg _) (eps_pos m).le
    have a2 : eps m * Mb ≤ η / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hm2
      nlinarith [eps_pos m]
    linarith
  have e3 : H x - ‖x‖ ^ 2 * H y = (H x - H y) - (‖x‖ ^ 2 - 1) * H y := by ring
  rw [e3]
  calc |(H x - H y) - (‖x‖ ^ 2 - 1) * H y| ≤ |H x - H y| + |(‖x‖ ^ 2 - 1) * H y| := abs_sub _ _
    _ ≤ η := by linarith

lemma cmp [Nontrivial E] {H : E → ℝ} (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      |∫ x, kap (eps m) ‖x‖ * H x ∂μ - (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) * cc E m|
        ≤ η * (μ.toSphere.real univ * cc E m) := by
  filter_upwards [shell_close hH hη] with m hm
  have hHc : Continuous (fun x : E => ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) := by
    have h1 : Continuous (fun x : E => (max ‖x‖ 1)⁻¹) :=
      (continuous_norm.max continuous_const).inv₀ (fun x => (lt_max_of_lt_right one_pos).ne')
    have h2 : Continuous (fun x : E => (max ‖x‖ 1)⁻¹ • x) := h1.smul continuous_id
    exact (continuous_norm.pow 2).mul (hH.comp h2)
  have hn2 : Continuous (fun x : E => ‖x‖ ^ 2) := continuous_norm.pow 2
  rw [← polar_kap μ m H, mass_eq,
    ← integral_sub (int_kap_mul μ hH (eps_pos m) (eps_le m))
      (int_kap_mul μ hHc (eps_pos m) (eps_le m)),
    ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((int_kap_mul μ hn2 (eps_pos m) (eps_le m)).const_mul η)
  refine Eventually.of_forall fun x => ?_
  by_cases h : kap (eps m) ‖x‖ = 0
  · simp [h]
  · obtain ⟨hx1, hx2⟩ := kap_ne (eps_pos m) h
    have hk := kap_nonneg (eps_pos m) ‖x‖
    have hb := hm x hx1 hx2
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk]
    have : kap (eps m) ‖x‖ * |H x - ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)|
        ≤ kap (eps m) ‖x‖ * η := mul_le_mul_of_nonneg_left hb hk
    nlinarith [mul_nonneg hk hη.le]

theorem ball_div [Nontrivial E] (basis : OrthonormalBasis ι ℝ E) {F : E → E}
    (hF : ContDiff ℝ 1 F) :
    ∫ x in closedBall (0 : E) 1, OMA.S_mo_437410.divergence basis F x ∂μ =
      ∫ θ : sphere (0 : E) 1, ⟪F θ, (θ : E)⟫_ℝ ∂μ.toSphere := by
  set H : E → ℝ := fun x => ⟪F x, x⟫_ℝ with hHdef
  have hH : Continuous H := hF.continuous.inner continuous_id
  set IS := ∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere with hIS
  set s0 := μ.toSphere.real univ with hs0def
  have hs0 : 0 < s0 := by
    have : μ.toSphere ≠ 0 := Measure.toSphere_ne_zero μ
    have : NeZero μ.toSphere := ⟨this⟩
    exact measureReal_univ_pos
  have h1 : Tendsto (fun m => ∫ x, kap (eps m) ‖x‖ * H x ∂μ) atTop
      (𝓝 (∫ x in closedBall (0 : E) 1, OMA.S_mo_437410.divergence basis F x ∂μ)) :=
    (lhs_lim μ (div_cont basis hF)).congr fun m => ibp μ basis hF (eps_pos m) (eps_le m)
  have h2 := mass μ basis
  have h3 : Tendsto (fun m => IS * cc E m) atTop (𝓝 IS) := by
    have := h2.const_mul (IS / s0)
    have e : IS / s0 * s0 = IS := by field_simp
    rw [e] at this
    refine this.congr fun m => ?_
    show IS / s0 * (s0 * cc E m) = IS * cc E m
    field_simp
  have h4 : Tendsto (fun m => ∫ x, kap (eps m) ‖x‖ * H x ∂μ - IS * cc E m) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hb : ∀ᶠ m in atTop, s0 * cc E m < s0 + 1 := (tendsto_order.1 h2).2 _ (by linarith)
    filter_upwards [cmp μ hH (η := η / (2 * (s0 + 1))) (by positivity), hb] with m hm hbm
    rw [Real.dist_eq, sub_zero]
    have hnn := mass_nonneg μ m
    have hpos : 0 < η / (2 * (s0 + 1)) := by positivity
    calc |∫ x, kap (eps m) ‖x‖ * H x ∂μ - IS * cc E m|
        ≤ η / (2 * (s0 + 1)) * (s0 * cc E m) := hm
      _ ≤ η / (2 * (s0 + 1)) * (s0 + 1) := mul_le_mul_of_nonneg_left hbm.le hpos.le
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have h5 := h4.add h3
  simp only [sub_add_cancel, zero_add] at h5
  exact tendsto_nhds_unique h1 h5

open OMA.S_mo_437410

lemma sum_clm (basis : OrthonormalBasis ι ℝ E) (Lf : E →L[ℝ] ℝ) (v : E) :
    ∑ i, Lf (basis i) * ⟪v, basis i⟫_ℝ = Lf v := by
  conv_rhs => rw [← basis.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, real_inner_comm, mul_comm]

lemma div_flux (basis : OrthonormalBasis ι ℝ E) {A : E → E →L[ℝ] E} {p : E → E} {x : E}
    (hA : DifferentiableAt ℝ A x) (hp : DifferentiableAt ℝ p x)
    (hsym : ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hH : ∀ h k, ⟪fderiv ℝ p x h, k⟫_ℝ = ⟪fderiv ℝ p x k, h⟫_ℝ)
    (hdiv : divergence basis (fun z => A z (p z)) x = 0) :
    divergence basis (flux A p) x = bulk basis A p x := by
  have hV : DifferentiableAt ℝ (fun z => A z z) x := hA.clm_apply differentiableAt_id
  have hW : DifferentiableAt ℝ (fun z => A z (p z)) x := hA.clm_apply hp
  have he : DifferentiableAt ℝ (fun z => ⟪p z, A z (p z)⟫_ℝ) x := hp.inner ℝ hW
  have hg0 : DifferentiableAt ℝ (fun z => ⟪A z z, p z⟫_ℝ) x := hV.inner ℝ hp
  have hg : DifferentiableAt ℝ (fun z => 2 * ⟪A z z, p z⟫_ℝ) x := hg0.const_mul 2
  have hfl : fderiv ℝ (flux A p) x =
      (⟪p x, A x (p x)⟫_ℝ • fderiv ℝ (fun z => A z z) x +
        (fderiv ℝ (fun z => ⟪p z, A z (p z)⟫_ℝ) x).smulRight (A x x)) -
      ((2 * ⟪A x x, p x⟫_ℝ) • fderiv ℝ (fun z => A z (p z)) x +
        (fderiv ℝ (fun z => 2 * ⟪A z z, p z⟫_ℝ) x).smulRight (A x (p x))) :=
    ((he.hasFDerivAt.smul hV.hasFDerivAt).sub (hg.hasFDerivAt.smul hW.hasFDerivAt)).fderiv
  have hDe : ∀ h, fderiv ℝ (fun z => ⟪p z, A z (p z)⟫_ℝ) x h =
      ⟪p x, A x (fderiv ℝ p x h) + fderiv ℝ A x h (p x)⟫_ℝ + ⟪fderiv ℝ p x h, A x (p x)⟫_ℝ := by
    intro h
    rw [fderiv_inner_apply ℝ hp hW, fderiv_clm_apply hA hp]
    simp
  have hDg : ∀ h, fderiv ℝ (fun z => 2 * ⟪A z z, p z⟫_ℝ) x h =
      2 * (⟪A x x, fderiv ℝ p x h⟫_ℝ + ⟪fderiv ℝ (fun z => A z z) x h, p x⟫_ℝ) := by
    intro h
    have := (hg0.hasFDerivAt.const_mul 2).fderiv
    rw [this]
    simp only [smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply ℝ hV hp]
  have hsum : divergence basis (flux A p) x =
      ⟪p x, A x (p x)⟫_ℝ * divergence basis (fun z => A z z) x +
        fderiv ℝ (fun z => ⟪p z, A z (p z)⟫_ℝ) x (A x x) -
      ((2 * ⟪A x x, p x⟫_ℝ) * divergence basis (fun z => A z (p z)) x +
        fderiv ℝ (fun z => 2 * ⟪A z z, p z⟫_ℝ) x (A x (p x))) := by
    rw [← sum_clm basis (fderiv ℝ (fun z => ⟪p z, A z (p z)⟫_ℝ) x) (A x x),
      ← sum_clm basis (fderiv ℝ (fun z => 2 * ⟪A z z, p z⟫_ℝ) x) (A x (p x))]
    unfold divergence
    rw [hfl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, inner_sub_left,
      inner_add_left, real_inner_smul_left]
  rw [hsum, hdiv, hDe, hDg]
  unfold bulk
  have e1 : ⟪p x, A x (fderiv ℝ p x (A x x))⟫_ℝ = ⟪fderiv ℝ p x (A x x), A x (p x)⟫_ℝ := by
    rw [← hsym, real_inner_comm]
  have e2 : ⟪fderiv ℝ p x (A x x), A x (p x)⟫_ℝ = ⟪A x x, fderiv ℝ p x (A x (p x))⟫_ℝ := by
    rw [hH, real_inner_comm]
  rw [inner_add_right, e1, e2]
  ring

lemma bulk_bound (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E) (p : E → E) (x : E) :
    -((|divergence basis (fun z => A z z) x| * ‖A x‖ + ‖fderiv ℝ A x (A x x)‖ +
        2 * ‖fderiv ℝ (fun z : E => A z z) x‖ * ‖A x‖) * ‖p x‖ ^ 2) ≤ bulk basis A p x := by
  unfold bulk
  have h0 : |⟪p x, A x (p x)⟫_ℝ| ≤ ‖p x‖ * (‖A x‖ * ‖p x‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((A x).le_opNorm _) (norm_nonneg _))
  have h1 : |divergence basis (fun z => A z z) x * ⟪p x, A x (p x)⟫_ℝ| ≤
      |divergence basis (fun z => A z z) x| * ‖A x‖ * ‖p x‖ ^ 2 := by
    rw [abs_mul]
    calc |divergence basis (fun z => A z z) x| * |⟪p x, A x (p x)⟫_ℝ|
        ≤ |divergence basis (fun z => A z z) x| * (‖p x‖ * (‖A x‖ * ‖p x‖)) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ = _ := by ring
  have h2 : |⟪p x, fderiv ℝ A x (A x x) (p x)⟫_ℝ| ≤ ‖fderiv ℝ A x (A x x)‖ * ‖p x‖ ^ 2 := by
    calc |⟪p x, fderiv ℝ A x (A x x) (p x)⟫_ℝ| ≤ ‖p x‖ * ‖fderiv ℝ A x (A x x) (p x)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖p x‖ * (‖fderiv ℝ A x (A x x)‖ * ‖p x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  have h3 : |⟪fderiv ℝ (fun z => A z z) x (A x (p x)), p x⟫_ℝ| ≤
      ‖fderiv ℝ (fun z : E => A z z) x‖ * ‖A x‖ * ‖p x‖ ^ 2 := by
    calc |⟪fderiv ℝ (fun z => A z z) x (A x (p x)), p x⟫_ℝ|
        ≤ ‖fderiv ℝ (fun z => A z z) x (A x (p x))‖ * ‖p x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (fun z : E => A z z) x‖ * (‖A x‖ * ‖p x‖)) * ‖p x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((A x).le_opNorm _) (norm_nonneg _))
      _ = _ := by ring
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  linarith [a1.1, a2.1, a3.2]

lemma T_bounds {A0 : E →L[ℝ] E} {lower upper : ℝ} (hl : 0 < lower)
    (hsym : ∀ v w, ⟪A0 v, w⟫_ℝ = ⟪v, A0 w⟫_ℝ)
    (hEll : ∀ v : E, lower * ‖v‖ ^ 2 ≤ ⟪v, A0 v⟫_ℝ ∧ ⟪v, A0 v⟫_ℝ ≤ upper * ‖v‖ ^ 2)
    {θ : E} (hθ : ‖θ‖ = 1) (P : E) :
    lower ^ 2 * ‖tangent θ P‖ ^ 2 ≤ tangentialEnergy A0 θ (tangent θ P) ∧
      tangentialEnergy A0 θ (tangent θ P) ≤ upper ^ 2 * ‖tangent θ P‖ ^ 2 := by
  generalize hτ : tangent θ P = τ
  have hort : ⟪θ, τ⟫_ℝ = 0 := by
    rw [← hτ]; unfold tangent
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ]; ring
  obtain ⟨ha1, ha2⟩ := hEll θ
  obtain ⟨hd1, hd2⟩ := hEll τ
  rw [hθ] at ha1 ha2
  simp only [one_pow, mul_one] at ha1 ha2
  unfold tangentialEnergy
  have ht : 0 ≤ ‖τ‖ ^ 2 := by positivity
  have hquad : ∀ s : ℝ, 0 ≤ (⟪θ, A0 θ⟫_ℝ - lower) * (s * s) + (2 * ⟪θ, A0 τ⟫_ℝ) * s +
      (⟪τ, A0 τ⟫_ℝ - lower * ‖τ‖ ^ 2) := by
    intro s
    have h := (hEll (s • θ + τ)).1
    have hn : ‖s • θ + τ‖ ^ 2 = s ^ 2 + ‖τ‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, hort, norm_smul, hθ, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    have hsw : ⟪τ, A0 θ⟫_ℝ = ⟪θ, A0 τ⟫_ℝ := by rw [← hsym, real_inner_comm]
    have hin : ⟪s • θ + τ, A0 (s • θ + τ)⟫_ℝ =
        s ^ 2 * ⟪θ, A0 θ⟫_ℝ + 2 * s * ⟪θ, A0 τ⟫_ℝ + ⟪τ, A0 τ⟫_ℝ := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hsw]
      ring
    rw [hn, hin] at h
    nlinarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have p1 := mul_nonneg (mul_nonneg hl.le (sub_nonneg.2 ha1)) ht
  have p2 := mul_nonneg hl.le (sub_nonneg.2 hd1)
  have p3 := mul_nonneg (sub_nonneg.2 ha2) (le_trans (mul_nonneg hl.le ht) hd1)
  have hup : 0 ≤ upper := le_trans hl.le (le_trans ha1 ha2)
  have p4 := mul_nonneg hup (sub_nonneg.2 hd2)
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ⟪θ, A0 τ⟫_ℝ]

lemma grad_props [CompleteSpace E] {u : E → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (gradient u) ∧
      ∀ x h k, ⟪fderiv ℝ (gradient u) x h, k⟫_ℝ = ⟪fderiv ℝ (gradient u) x k, h⟫_ℝ := by
  have hfu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hg : gradient u = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u := by
    ext x; rfl
  constructor
  · rw [hg]; exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp hfu
  · intro x h k
    have h1 : ∀ v w, ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
      intro v w
      rw [hg, LinearIsometryEquiv.comp_fderiv]
      simp
      exact InnerProductSpace.toDual_symm_apply
    rw [h1, h1]
    exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) h k

lemma T_eq {A0 : E →L[ℝ] E} (hsym : ∀ v w, ⟪A0 v, w⟫_ℝ = ⟪v, A0 w⟫_ℝ) (θ P : E) :
    tangentialEnergy A0 θ (tangent θ P) =
      ⟪⟪P, A0 P⟫_ℝ • A0 θ - (2 * ⟪A0 θ, P⟫_ℝ) • A0 P, θ⟫_ℝ + ⟪θ, A0 P⟫_ℝ ^ 2 := by
  unfold tangentialEnergy tangent
  have e1 : ⟪A0 θ, P⟫_ℝ = ⟪θ, A0 P⟫_ℝ := hsym θ P
  have e2 : ⟪P, A0 θ⟫_ℝ = ⟪θ, A0 P⟫_ℝ := by rw [← hsym, real_inner_comm]
  have e3 : ⟪A0 θ, θ⟫_ℝ = ⟪θ, A0 θ⟫_ℝ := hsym θ θ
  have e4 : ⟪A0 P, θ⟫_ℝ = ⟪θ, A0 P⟫_ℝ := real_inner_comm _ _
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, e1, e2, e3, e4]
  ring

end

end OMA.X_mo_437410

open scoped InnerProductSpace BigOperators Topology in
open MeasureTheory Metric Filter Set OMA.S_mo_437410 OMA.X_mo_437410 in
theorem OMA.solution : type_of% @OMA.S_mo_437410.main := by
  intro E ι _ _ _ _ _ _ _ _ μ _ basis A hA lower upper hlower hAs hEll
  have hV : ContDiff ℝ 1 (fun z : E => A z z) := hA.clm_apply contDiff_id
  have hcA : Continuous A := hA.continuous
  have hcA' : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  have hcV : Continuous (fun z : E => A z z) := hV.continuous
  have hcV' : Continuous (fderiv ℝ (fun z : E => A z z)) := hV.continuous_fderiv (by simp)
  have hcdiv := div_cont basis hV
  have hcfc : Continuous (fun x : E => |divergence basis (fun z => A z z) x| * ‖A x‖ +
      ‖fderiv ℝ A x (A x x)‖ + 2 * ‖fderiv ℝ (fun z : E => A z z) x‖ * ‖A x‖) := by
    have h1 : Continuous (fun x : E => fderiv ℝ A x (A x x)) := hcA'.clm_apply hcV
    exact ((hcdiv.abs.mul hcA.norm).add h1.norm).add ((continuous_const.mul hcV'.norm).mul hcA.norm)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hcfc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C / lower, by positivity, ?_⟩
  intro u hu hdiv
  dsimp only
  obtain ⟨hp, hHess⟩ := grad_props hu
  have hcp : Continuous (gradient u) := hp.continuous
  have hflux : ContDiff ℝ 1 (flux A (gradient u)) := by
    unfold flux
    exact ((hp.inner ℝ (hA.clm_apply hp)).smul hV).sub
      ((contDiff_const.mul (hV.inner ℝ hp)).smul (hA.clm_apply hp))
  have hdfl : ∀ x ∈ closedBall (0 : E) 1,
      divergence basis (flux A (gradient u)) x = bulk basis A (gradient u) x := by
    intro x hx
    exact div_flux basis (hA.differentiable (by simp) x) (hp.differentiable (by simp) x)
      (hAs x hx) (hHess x) (hdiv x hx)
  have he0 : ∀ x ∈ closedBall (0 : E) 1,
      lower * ‖gradient u x‖ ^ 2 ≤ ⟪gradient u x, A x (gradient u x)⟫_ℝ :=
    fun x hx => (hEll x hx _).1
  have hsph : ∀ θ : sphere (0 : E) 1, (θ : E) ∈ closedBall (0 : E) 1 :=
    fun θ => sphere_subset_closedBall θ.2
  have hce : Continuous (fun x : E => ⟪gradient u x, A x (gradient u x)⟫_ℝ) :=
    hcp.inner (hcA.clm_apply hcp)
  have hie : IntegrableOn (fun x : E => ⟪gradient u x, A x (gradient u x)⟫_ℝ)
      (closedBall (0 : E) 1) μ := hce.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hiq : IntegrableOn (bulk basis A (gradient u)) (closedBall (0 : E) 1) μ :=
    ((div_cont basis hflux).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).congr_fun hdfl measurableSet_closedBall
  have hmain : (∫ θ : sphere (0 : E) 1,
        tangentialEnergy (A θ) θ (tangent (θ : E) (gradient u θ)) ∂μ.toSphere) =
      (∫ θ : sphere (0 : E) 1, ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2 ∂μ.toSphere) +
        ∫ x in closedBall (0 : E) 1, bulk basis A (gradient u) x ∂μ := by
    have hbd := ball_div μ basis hflux
    rw [setIntegral_congr_fun measurableSet_closedBall hdfl] at hbd
    rw [hbd]
    have hc1 : Continuous (fun θ : sphere (0 : E) 1 => ⟪flux A (gradient u) θ, (θ : E)⟫_ℝ) :=
      (hflux.continuous.comp continuous_subtype_val).inner continuous_subtype_val
    have hc2 : Continuous (fun θ : sphere (0 : E) 1 =>
        ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2) :=
      ((continuous_subtype_val.inner ((hcA.clm_apply hcp).comp continuous_subtype_val)).pow 2)
    have i1 : Integrable (fun θ : sphere (0 : E) 1 => ⟪flux A (gradient u) θ, (θ : E)⟫_ℝ)
        μ.toSphere := hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun θ : sphere (0 : E) 1 => ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2)
        μ.toSphere := hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [add_comm, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    exact T_eq (hAs θ (hsph θ)) θ (gradient u θ)
  refine ⟨?_, ?_, ?_, hmain, ?_⟩
  · intro x hx
    refine ⟨?_, hdfl x hx⟩
    unfold flux
    rw [hAs x hx]
  · intro θ
    have hθ : ‖(θ : E)‖ = 1 := by simpa using θ.2
    exact T_bounds hlower (hAs θ (hsph θ)) (hEll θ (hsph θ)) hθ (gradient u θ)
  · intro x hx
    have h1 := he0 x hx
    have hn : 0 ≤ ‖gradient u x‖ ^ 2 := by positivity
    refine ⟨le_trans (mul_nonneg hlower.le hn) h1, ?_⟩
    have h2 := bulk_bound basis A (gradient u) x
    have h3 := hC x hx
    rw [Real.norm_eq_abs] at h3
    have h4 := (abs_le.1 h3).2
    have h5 : C * ‖gradient u x‖ ^ 2 ≤
        C / lower * ⟪gradient u x, A x (gradient u x)⟫_ℝ := by
      have : C * ‖gradient u x‖ ^ 2 = C / lower * (lower * ‖gradient u x‖ ^ 2) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4 hn]
  · rw [integral_add hiq (hie.const_mul _), integral_const_mul, hmain]
    ring
