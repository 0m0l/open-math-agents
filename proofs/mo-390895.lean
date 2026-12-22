import OMAStatements.S_mo_390895

namespace OMA.P_mo_390895

open MeasureTheory Filter Topology

private lemma hasCompactSupport_deriv {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (deriv u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu.isCompact ?_
  intro x hx
  by_contra hnot
  have hzero : u =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hdx : deriv u x = 0 := by
    rw [hzero.deriv_eq]
    simp
  exact hx hdx

private lemma tendsto_zero_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  rcases hf.isCompact.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  have hzero : ∀ x : ℝ, R < |x| → f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |x| ≤ R := by
      have := hR hmem
      simpa [Metric.mem_closedBall, Real.dist_eq] using this
    linarith
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with x hx
    have h1 : R < |x| := by
      have hxR : R < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
      rwa [abs_of_pos hx0]
    exact (hzero x h1).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-(max R 0))] with x hx
    have h1 : R < |x| := by
      have hxR : x < -R := lt_of_lt_of_le hx (neg_le_neg (le_max_left _ _))
      have hx0 : x < 0 := lt_of_lt_of_le hx (neg_nonpos.mpr (le_max_right _ _))
      rw [abs_of_neg hx0]
      linarith
    exact (hzero x h1).symm

private lemma ibp_compact {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport u) :
    ∫ x : ℝ, deriv u x * v x = -∫ x : ℝ, u x * deriv v x := by
  have hdu_supp : HasCompactSupport (deriv u) := hasCompactSupport_deriv hsupp
  have hdu_cont : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hdv_cont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hint1 : Integrable (fun x : ℝ => deriv u x * v x) :=
    (hdu_cont.mul hv.continuous).integrable_of_hasCompactSupport hdu_supp.mul_right
  have hint2 : Integrable (fun x : ℝ => u x * deriv v x) :=
    (hu.continuous.mul hdv_cont).integrable_of_hasCompactSupport hsupp.mul_right
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => u t * v t) (deriv u x * v x + u x * deriv v x) x := fun x =>
    (hu.differentiable one_ne_zero x).hasDerivAt.mul (hv.differentiable one_ne_zero x).hasDerivAt
  have htend := tendsto_zero_of_hasCompactSupport (hsupp.mul_right (f' := v))
  have hzero : ∫ x : ℝ, (deriv u x * v x + u x * deriv v x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) htend.2 htend.1
  rw [integral_add hint1 hint2] at hzero
  linarith

end OMA.P_mo_390895

theorem OMA.solution : type_of% @OMA.S_mo_390895.main := by
  open MeasureTheory in
  intro μ D p φ lam σ hμ hD hp hφ hsupp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hD1 : ContDiff ℝ 1 D := hD.of_le (by norm_num)
  have hμp1 : ContDiff ℝ 1 (fun y => μ y * p y) := hμ.mul hp1
  have hDp2 : ContDiff ℝ 2 (fun y => D y * p y) := hD.mul hp
  have hDp1 : ContDiff ℝ 1 (fun y => D y * p y) := hDp2.of_le (by norm_num)
  have hdDp1 : ContDiff ℝ 1 (deriv (fun y => D y * p y)) := (contDiff_succ_iff_deriv.mp hDp2).2.2
  have hdφ_supp : HasCompactSupport (deriv φ) := OMA.P_mo_390895.hasCompactSupport_deriv hsupp
  have hddφ_supp : HasCompactSupport (deriv (deriv φ)) :=
    OMA.P_mo_390895.hasCompactSupport_deriv hdφ_supp
  have hφ_shift_supp : HasCompactSupport (fun x : ℝ => φ (x + σ)) :=
    hsupp.comp_homeomorph (Homeomorph.addRight σ)
  have hL1 : Integrable (fun x : ℝ => μ x * deriv φ x * p x) :=
    ((hμ.continuous.mul (hφ1.continuous_deriv le_rfl)).mul hp.continuous).integrable_of_hasCompactSupport
      (hdφ_supp.mul_left.mul_right)
  have hL2 : Integrable (fun x : ℝ => D x * deriv (deriv φ) x * p x) :=
    ((hD.continuous.mul (hdφ1.continuous_deriv le_rfl)).mul hp.continuous).integrable_of_hasCompactSupport
      (hddφ_supp.mul_left.mul_right)
  have hL3a : Integrable (fun x : ℝ => φ (x + σ) * p x) :=
    ((hφ.continuous.comp (continuous_id.add continuous_const)).mul hp.continuous).integrable_of_hasCompactSupport
      hφ_shift_supp.mul_right
  have hL3b : Integrable (fun x : ℝ => φ x * p x) :=
    (hφ.continuous.mul hp.continuous).integrable_of_hasCompactSupport hsupp.mul_right
  have hL3 : Integrable (fun x : ℝ => lam * (φ (x + σ) - φ x) * p x) := by
    have : (fun x : ℝ => lam * (φ (x + σ) - φ x) * p x) =
        fun x : ℝ => lam * (φ (x + σ) * p x - φ x * p x) := by ext x; ring
    rw [this]
    exact (hL3a.sub hL3b).const_mul lam
  have hR1 : Integrable (fun x : ℝ => φ x * (-deriv (fun y => μ y * p y) x)) :=
    (hφ.continuous.mul (hμp1.continuous_deriv le_rfl).neg).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hR2 : Integrable (fun x : ℝ => φ x * deriv (deriv (fun y => D y * p y)) x) :=
    (hφ.continuous.mul (hdDp1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hR3a : Integrable (fun x : ℝ => φ x * p (x - σ)) :=
    (hφ.continuous.mul (hp.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hR3 : Integrable (fun x : ℝ => φ x * (lam * (p (x - σ) - p x))) := by
    have : (fun x : ℝ => φ x * (lam * (p (x - σ) - p x))) =
        fun x : ℝ => lam * (φ x * p (x - σ) - φ x * p x) := by ext x; ring
    rw [this]
    exact (hR3a.sub hL3b).const_mul lam
  have hLHS :
      ∫ x : ℝ, OMA.S_mo_390895.jumpDiffusionGenerator μ D lam σ φ x * p x =
        (∫ x : ℝ, μ x * deriv φ x * p x) +
        (∫ x : ℝ, D x * deriv (deriv φ) x * p x) +
        (∫ x : ℝ, lam * (φ (x + σ) - φ x) * p x) := by
    have hsplit : (fun x : ℝ => OMA.S_mo_390895.jumpDiffusionGenerator μ D lam σ φ x * p x) =
        fun x : ℝ => (μ x * deriv φ x * p x + D x * deriv (deriv φ) x * p x) +
          lam * (φ (x + σ) - φ x) * p x := by
      ext x; simp only [OMA.S_mo_390895.jumpDiffusionGenerator]; ring
    have hL12 : Integrable (fun x : ℝ => μ x * deriv φ x * p x + D x * deriv (deriv φ) x * p x) :=
      hL1.add hL2
    rw [hsplit, integral_add hL12 hL3, integral_add hL1 hL2]
  have hRHS :
      ∫ x : ℝ, φ x * OMA.S_mo_390895.fokkerPlanckOperator μ D lam σ p x =
        (∫ x : ℝ, φ x * (-deriv (fun y => μ y * p y) x)) +
        (∫ x : ℝ, φ x * deriv (deriv (fun y => D y * p y)) x) +
        (∫ x : ℝ, φ x * (lam * (p (x - σ) - p x))) := by
    have hsplit : (fun x : ℝ => φ x * OMA.S_mo_390895.fokkerPlanckOperator μ D lam σ p x) =
        fun x : ℝ => (φ x * (-deriv (fun y => μ y * p y) x) +
          φ x * deriv (deriv (fun y => D y * p y)) x) +
          φ x * (lam * (p (x - σ) - p x)) := by
      ext x; simp only [OMA.S_mo_390895.fokkerPlanckOperator]; ring
    have hR12 : Integrable (fun x : ℝ =>
        φ x * (-deriv (fun y => μ y * p y) x) + φ x * deriv (deriv (fun y => D y * p y)) x) :=
      hR1.add hR2
    rw [hsplit, integral_add hR12 hR3, integral_add hR1 hR2]
  have hterm1 : ∫ x : ℝ, μ x * deriv φ x * p x =
      ∫ x : ℝ, φ x * (-deriv (fun y => μ y * p y) x) := by
    have h1 : (fun x : ℝ => μ x * deriv φ x * p x) = fun x => deriv φ x * (μ x * p x) := by
      ext x; ring
    have h2 : (fun x : ℝ => φ x * (-deriv (fun y => μ y * p y) x)) =
        fun x => -(φ x * deriv (fun y => μ y * p y) x) := by
      ext x; ring
    rw [h1, h2, integral_neg]
    exact OMA.P_mo_390895.ibp_compact hφ1 hμp1 hsupp
  have hterm2 : ∫ x : ℝ, D x * deriv (deriv φ) x * p x =
      ∫ x : ℝ, φ x * deriv (deriv (fun y => D y * p y)) x := by
    have h1 : (fun x : ℝ => D x * deriv (deriv φ) x * p x) =
        fun x => deriv (deriv φ) x * (D x * p x) := by
      ext x; ring
    rw [h1, OMA.P_mo_390895.ibp_compact hdφ1 hDp1 hdφ_supp,
      OMA.P_mo_390895.ibp_compact hφ1 hdDp1 hsupp, neg_neg]
  have hterm3 : ∫ x : ℝ, lam * (φ (x + σ) - φ x) * p x =
      ∫ x : ℝ, φ x * (lam * (p (x - σ) - p x)) := by
    have h1 : (fun x : ℝ => lam * (φ (x + σ) - φ x) * p x) =
        fun x => lam * (φ (x + σ) * p x - φ x * p x) := by ext x; ring
    have h2 : (fun x : ℝ => φ x * (lam * (p (x - σ) - p x))) =
        fun x => lam * (φ x * p (x - σ) - φ x * p x) := by ext x; ring
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_sub hL3a hL3b,
      integral_sub hR3a hL3b]
    congr 2
    have hshift := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => φ (x + σ) * p x) σ
    simpa [sub_add_cancel] using hshift.symm
  rw [hLHS, hRHS, hterm1, hterm2, hterm3]
