import OMAStatements.S_mo_413854

open OMA.S_mo_413854 MeasureTheory Filter Topology

namespace OMA.P_mo_413854

noncomputable def psi (L : ℝ) (r : ℝ) : ℝ :=
  Real.smoothTransition (Real.log r / L + 2)

noncomputable def phi (L : ℝ) (r : ℝ) : ℝ :=
  1 - psi L r

lemma tPlus_ge_half {m : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) : (1 / 2 : ℝ) ≤ tPlus m := by
  unfold tPlus
  have h0 : 0 ≤ Real.sqrt (1 + 4 * m) := Real.sqrt_nonneg _
  linarith

lemma tPlus_pos {m : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) : 0 < tPlus m := by
  linarith [tPlus_ge_half hm]

lemma two_mul_tPlus_ge_one {m : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) : 1 ≤ 2 * tPlus m := by
  linarith [tPlus_ge_half hm]

lemma tPlus_mul_sub_one {m : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) :
    tPlus m * (tPlus m - 1) = m := by
  unfold tPlus
  have h1 : 0 ≤ 1 + 4 * m := by linarith
  have hsq : Real.sqrt (1 + 4 * m) ^ 2 = 1 + 4 * m := Real.sq_sqrt h1
  nlinarith

lemma psi_eq_zero {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hle : r ≤ Real.exp (-2 * L)) :
    psi L r = 0 := by
  unfold psi
  apply Real.smoothTransition.zero_of_nonpos
  have hlog : Real.log r ≤ -2 * L := by
    calc Real.log r ≤ Real.log (Real.exp (-2 * L)) := Real.log_le_log hr hle
      _ = -2 * L := Real.log_exp _
  have hdiv : Real.log r / L ≤ -2 := by
    rw [div_le_iff₀ hL]
    linarith
  linarith

lemma psi_eq_one {L r : ℝ} (hL : 0 < L) (hge : Real.exp (-L) ≤ r) :
    psi L r = 1 := by
  unfold psi
  apply Real.smoothTransition.one_of_one_le
  have hexp : 0 < Real.exp (-L) := Real.exp_pos _
  have hlog : -L ≤ Real.log r := by
    calc -L = Real.log (Real.exp (-L)) := (Real.log_exp _).symm
      _ ≤ Real.log r := Real.log_le_log hexp hge
  have hdiv : -1 ≤ Real.log r / L := by
    rw [le_div_iff₀ hL]
    linarith
  linarith

lemma phi_eq_one {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hle : r ≤ Real.exp (-2 * L)) :
    phi L r = 1 := by
  simp [phi, psi_eq_zero hL hr hle]

lemma phi_eq_zero {L r : ℝ} (hL : 0 < L) (hge : Real.exp (-L) ≤ r) :
    phi L r = 0 := by
  simp [phi, psi_eq_one hL hge]

lemma phi_nonneg (L r : ℝ) : 0 ≤ phi L r := by
  unfold phi psi
  linarith [Real.smoothTransition.le_one (Real.log r / L + 2)]

lemma phi_le_one (L r : ℝ) : phi L r ≤ 1 := by
  unfold phi psi
  linarith [Real.smoothTransition.nonneg (Real.log r / L + 2)]

lemma contDiffAt_psi {L r : ℝ} (hr : 0 < r) {k : ℕ∞} :
    ContDiffAt ℝ k (psi L) r := by
  unfold psi
  have hlog : ContDiffAt ℝ k Real.log r := Real.contDiffAt_log.2 hr.ne'
  have harg : ContDiffAt ℝ k (fun x => Real.log x / L + 2) r :=
    (hlog.div_const L).add contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp r harg

lemma contDiffAt_phi {L r : ℝ} (hr : 0 < r) {k : ℕ∞} :
    ContDiffAt ℝ k (phi L) r :=
  contDiffAt_const.sub (contDiffAt_psi hr)

lemma contDiffOn_psi {L : ℝ} :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi L) (Set.Ioi 0) :=
  fun _ hr => (contDiffAt_psi (k := ⊤) hr).contDiffWithinAt

lemma contDiffOn_phi {L : ℝ} :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi L) (Set.Ioi 0) :=
  fun _ hr => (contDiffAt_phi (k := ⊤) hr).contDiffWithinAt

lemma hasDerivAt_phi_explicit {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt (phi L) (-deriv Real.smoothTransition (Real.log r / L + 2) / (L * r)) r := by
  unfold phi psi
  have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have harg : HasDerivAt (fun x => Real.log x / L + 2) (r⁻¹ / L) r := by
    simpa using (hlog.div_const L).add_const (2 : ℝ)
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (Real.log r / L + 2))
      (Real.log r / L + 2) :=
    ((@Real.smoothTransition.contDiff 1).differentiable (by decide) _).hasDerivAt
  have hcomp := hst.comp r harg
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub hcomp
  exact hsub.congr_deriv (by field_simp [hL.ne', hr.ne']; ring)

lemma deriv_phi_eq {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    deriv (phi L) r = -deriv Real.smoothTransition (Real.log r / L + 2) / (L * r) :=
  (hasDerivAt_phi_explicit hL hr).deriv

lemma deriv_phi_eq_zero_of_lt {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hlt : r < Real.exp (-2 * L)) : deriv (phi L) r = 0 := by
  have hev : phi L =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hr hlt] with x hx
    exact phi_eq_one hL hx.1 hx.2.le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_deriv_phi_eq_zero_of_lt {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hlt : r < Real.exp (-2 * L)) : deriv (deriv (phi L)) r = 0 := by
  have hev : deriv (phi L) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hr hlt] with x hx
    exact deriv_phi_eq_zero_of_lt hL hx.1 hx.2
  rw [hev.deriv_eq, deriv_const]

lemma deriv_phi_eq_zero_of_gt {L r : ℝ} (hL : 0 < L)
    (hgt : Real.exp (-L) < r) : deriv (phi L) r = 0 := by
  have hev : phi L =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact phi_eq_zero hL hx.le
  rw [hev.deriv_eq, deriv_const]

lemma deriv_deriv_phi_eq_zero_of_gt {L r : ℝ} (hL : 0 < L)
    (hgt : Real.exp (-L) < r) : deriv (deriv (phi L)) r = 0 := by
  have hev : deriv (phi L) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact deriv_phi_eq_zero_of_gt hL hx
  rw [hev.deriv_eq, deriv_const]

lemma continuousOn_deriv_phi {L : ℝ} :
    ContinuousOn (deriv (phi L)) (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (phi L) (Set.Ioi 0) :=
    contDiffOn_phi.of_le (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  exact (h1.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn

lemma continuousOn_deriv_deriv_phi {L : ℝ} :
    ContinuousOn (deriv (deriv (phi L))) (Set.Ioi 0) := by
  have h2 : ContDiffOn ℝ 2 (phi L) (Set.Ioi 0) :=
    contDiffOn_phi.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have h1 : ContDiffOn ℝ 1 (deriv (phi L)) (Set.Ioi 0) :=
    h2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (h1.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn

lemma hasDerivAt_deriv_phi {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (phi L)) (deriv (deriv (phi L)) r) r := by
  have h2 : ContDiffOn ℝ 2 (phi L) (Set.Ioi 0) :=
    contDiffOn_phi.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have h1 : ContDiffOn ℝ 1 (deriv (phi L)) (Set.Ioi 0) :=
    h2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv (phi L)) r :=
    (h1.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)
  exact hdiff.hasDerivAt

lemma hasDerivAt_phi {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (phi L) (deriv (phi L) r) r := by
  have hdiff : DifferentiableAt ℝ (phi L) r :=
    (contDiffAt_phi (k := 1) hr).differentiableAt (by simp)
  exact hdiff.hasDerivAt

lemma opA_phi_mul_rpow {m L r : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) (hr : 0 < r) :
    opA m (fun x => phi L x * x ^ tPlus m) r =
      -deriv (deriv (phi L)) r * r ^ tPlus m -
        2 * tPlus m * deriv (phi L) r * r ^ (tPlus m - 1) := by
  set t := tPlus m
  set g : ℝ → ℝ := fun x => phi L x * x ^ t
  set g1 : ℝ → ℝ := fun x => deriv (phi L) x * x ^ t + t * phi L x * x ^ (t - 1)
  have hg1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g1 x) x := by
    intro x hx
    have h1 := hasDerivAt_phi (L := L) hx
    have h2 : HasDerivAt (fun y : ℝ => y ^ t) (t * x ^ (t - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    exact (h1.mul h2).congr_deriv (by ring)
  have hdg_eq : deriv g =ᶠ[𝓝 r] g1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hg1 x hx).deriv
  have hg2 : HasDerivAt g1
      (deriv (deriv (phi L)) r * r ^ t + 2 * t * deriv (phi L) r * r ^ (t - 1) +
        t * (t - 1) * phi L r * r ^ (t - 2)) r := by
    have h1 := hasDerivAt_deriv_phi (L := L) hr
    have h2 := hasDerivAt_phi (L := L) hr
    have hpow1 : HasDerivAt (fun y : ℝ => y ^ t) (t * r ^ (t - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hpow2 : HasDerivAt (fun y : ℝ => y ^ (t - 1)) ((t - 1) * r ^ (t - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have ht1 : HasDerivAt (fun y => deriv (phi L) y * y ^ t)
        (deriv (deriv (phi L)) r * r ^ t + deriv (phi L) r * (t * r ^ (t - 1))) r :=
      h1.mul hpow1
    have ht2 : HasDerivAt (fun y => t * phi L y * y ^ (t - 1))
        ((t * deriv (phi L) r) * r ^ (t - 1) + (t * phi L r) * ((t - 1) * r ^ (t - 1 - 1))) r :=
      (h2.const_mul t).mul hpow2
    exact (ht1.add ht2).congr_deriv (by
      have hsub : t - 1 - 1 = t - 2 := by ring
      rw [hsub]
      ring)
  have hddg : deriv (deriv g) r =
      deriv (deriv (phi L)) r * r ^ t + 2 * t * deriv (phi L) r * r ^ (t - 1) +
        t * (t - 1) * phi L r * r ^ (t - 2) := by
    rw [hdg_eq.deriv_eq, hg2.deriv]
  unfold opA
  change -deriv (deriv g) r + m / r ^ 2 * (phi L r * r ^ t) = _
  rw [hddg]
  have htm : t * (t - 1) = m := tPlus_mul_sub_one hm
  have hrpow : r ^ (t - 2) = r ^ t / r ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_two]
  rw [htm, hrpow]
  field_simp [hr.ne']
  ring

lemma hasDerivAt_boundary {m L r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => -phi L x * deriv (phi L) x * x ^ (2 * tPlus m))
      (-(deriv (phi L) r) ^ 2 * r ^ (2 * tPlus m) -
        phi L r * deriv (deriv (phi L)) r * r ^ (2 * tPlus m) -
        2 * tPlus m * phi L r * deriv (phi L) r * r ^ (2 * tPlus m - 1)) r := by
  set t := tPlus m
  have h1 := hasDerivAt_phi (L := L) hr
  have h2 := hasDerivAt_deriv_phi (L := L) hr
  have h3 : HasDerivAt (fun x : ℝ => x ^ (2 * t)) (2 * t * r ^ (2 * t - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  exact (((h1.neg).mul h2).mul h3).congr_deriv (by simp only [Pi.neg_apply, Pi.mul_apply]; ring)

lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, |deriv Real.smoothTransition y| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    ((@Real.smoothTransition.contDiff 1).continuous_deriv (by simp))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
  exact (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)

end OMA.P_mo_413854

theorem OMA.solution : type_of% @OMA.S_mo_413854.main := by
  intro m hm χ hχ_diff hχ_range hχ_one ⟨R, hR_pos, hχ_zero⟩
  set t := tPlus m
  have ht_pos : 0 < t := OMA.P_mo_413854.tPlus_pos hm
  have h2t_ge : 1 ≤ 2 * t := OMA.P_mo_413854.two_mul_tPlus_ge_one hm
  obtain ⟨M, hM_nonneg, hM_bound⟩ := OMA.P_mo_413854.exists_bound_deriv_smoothTransition
  let L : ℕ → ℝ := fun n => (n : ℝ) + 1
  let u : ℕ → ℝ → ℝ := fun n r => OMA.P_mo_413854.psi (L n) r * χ r * r ^ t
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · -- 1. Smoothness of u n on (0, ∞)
    intro n
    have hpow : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => r ^ t) (Set.Ioi 0) :=
      fun r hr => (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp hr).ne').contDiffWithinAt
    exact (OMA.P_mo_413854.contDiffOn_psi.mul hχ_diff).mul hpow
  · -- 2. Compact support of u n in (0, ∞)
    intro n
    have hL : 0 < L n := by positivity
    refine ⟨Real.exp (-2 * L n), max (Real.exp (-2 * L n)) R,
      Real.exp_pos _, le_max_left _ _, ?_⟩
    intro r hr hcond
    rcases hcond with hlt | hgt
    · simp only [u, OMA.P_mo_413854.psi_eq_zero hL hr hlt.le, zero_mul]
    · have hRle : R ≤ r := (le_max_right _ _).trans hgt.le
      simp only [u, hχ_zero r hRle, mul_zero, zero_mul]
  · -- 3. Integrability of w^2 and w * opA m w on (0, ∞)
    intro n
    have hL : 0 < L n := by positivity
    have hL1 : 1 ≤ L n := by
      change (1 : ℝ) ≤ (n : ℝ) + 1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    set a := Real.exp (-2 * L n)
    set c := Real.exp (-L n)
    have ha_pos : 0 < a := Real.exp_pos _
    have hc_pos : 0 < c := Real.exp_pos _
    have hac : a < c := Real.exp_lt_exp.mpr (by linarith)
    have hc_lt_one : c < 1 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]
      exact Real.exp_lt_exp.mpr (by linarith)
    set w : ℝ → ℝ := fun r => u n r - χ r * r ^ t
    have hw_eq : ∀ r ∈ Set.Ioi (0 : ℝ), w r = -(OMA.P_mo_413854.phi (L n) r * r ^ t) := by
      intro r hr
      by_cases hrc : c ≤ r
      · have hpsi : OMA.P_mo_413854.psi (L n) r = 1 := OMA.P_mo_413854.psi_eq_one hL hrc
        have hphi : OMA.P_mo_413854.phi (L n) r = 0 := OMA.P_mo_413854.phi_eq_zero hL hrc
        simp [w, u, hpsi, hphi]
      · push_neg at hrc
        have hr1 : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr, (hrc.trans hc_lt_one).le⟩
        have hχ1 : χ r = 1 := hχ_one r hr1
        simp only [w, u, hχ1, OMA.P_mo_413854.phi]
        ring
    constructor
    · -- Integrability of w^2
      have hcont : ContinuousOn (fun r => w r ^ 2) (Set.Ioi 0) := by
        have hcont_rhs : ContinuousOn (fun r => (-(OMA.P_mo_413854.phi (L n) r * r ^ t)) ^ 2)
            (Set.Ioi 0) := by
          have h1 : ContinuousOn (OMA.P_mo_413854.phi (L n)) (Set.Ioi 0) :=
            OMA.P_mo_413854.contDiffOn_phi.continuousOn
          have h2 : ContinuousOn (fun r : ℝ => r ^ t) (Set.Ioi 0) :=
            fun r hr => (Real.continuousAt_rpow_const r t (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
          exact ((h1.mul h2).neg).pow 2
        exact hcont_rhs.congr (fun r hr => by rw [hw_eq r hr])
      have hmeas : AEStronglyMeasurable (fun r => w r ^ 2) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        hcont.aestronglyMeasurable measurableSet_Ioi
      have hint_ind : IntegrableOn (Set.indicator (Set.Ioc 0 c) (fun _ : ℝ => (1 : ℝ))) (Set.Ioi 0) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hint_ind.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hw_eq r hr]
      have hnonneg : 0 ≤ (-(OMA.P_mo_413854.phi (L n) r * r ^ t)) ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnonneg]
      by_cases hrc : r ≤ c
      · have hmem : r ∈ Set.Ioc 0 c := ⟨hr, hrc⟩
        rw [Set.indicator_of_mem hmem]
        have hphi0 : 0 ≤ OMA.P_mo_413854.phi (L n) r := OMA.P_mo_413854.phi_nonneg _ _
        have hphi1 : OMA.P_mo_413854.phi (L n) r ≤ 1 := OMA.P_mo_413854.phi_le_one _ _
        have hr1 : r ≤ 1 := hrc.trans hc_lt_one.le
        have hpow0 : 0 ≤ r ^ t := Real.rpow_nonneg hr.le _
        have hpow1 : r ^ t ≤ 1 := Real.rpow_le_one hr.le hr1 ht_pos.le
        have hprod0 : 0 ≤ OMA.P_mo_413854.phi (L n) r * r ^ t := mul_nonneg hphi0 hpow0
        have hprod1 : OMA.P_mo_413854.phi (L n) r * r ^ t ≤ 1 := by nlinarith
        nlinarith
      · push_neg at hrc
        rw [Set.indicator_of_notMem (fun h => not_le_of_gt hrc h.2)]
        rw [OMA.P_mo_413854.phi_eq_zero hL hrc.le]
        simp
    · -- Integrability of w * opA m w
      set a' := a / 2
      have ha'_pos : 0 < a' := by positivity
      have ha'_lt_a : a' < a := half_lt_self ha_pos
      set g : ℝ → ℝ := fun r => OMA.P_mo_413854.phi (L n) r * r ^ t
      have hw_opA : ∀ r ∈ Set.Ioi (0 : ℝ), w r * opA m w r = g r * opA m g r := by
        intro r hr
        have hev : w =ᶠ[𝓝 r] fun x => -g x := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
          exact hw_eq x hx
        have hdg : deriv w =ᶠ[𝓝 r] fun x => -deriv g x := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
          have hevx : w =ᶠ[𝓝 x] fun y => -g y := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact hw_eq y hy
          rw [hevx.deriv_eq, deriv.fun_neg]
        have hddg : deriv (deriv w) r = -deriv (deriv g) r := by
          rw [hdg.deriv_eq, deriv.fun_neg]
        simp only [opA, hw_eq r hr, hddg]
        change (-g r) * (-(-deriv (deriv g) r) + m / r ^ 2 * (-g r)) =
          g r * (-deriv (deriv g) r + m / r ^ 2 * g r)
        ring
      have hformula : ∀ r ∈ Set.Ioi (0 : ℝ),
          w r * opA m w r =
            -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
            2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1) := by
        intro r hr
        rw [hw_opA r hr, OMA.P_mo_413854.opA_phi_mul_rpow hm hr]
        have hp1 : r ^ t * r ^ t = r ^ (2 * t) := by
          rw [← Real.rpow_add hr]; ring_nf
        have hp2 : r ^ t * r ^ (t - 1) = r ^ (2 * t - 1) := by
          rw [← Real.rpow_add hr]; ring_nf
        change OMA.P_mo_413854.phi (L n) r * r ^ t *
            (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
              2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1)) = _
        calc OMA.P_mo_413854.phi (L n) r * r ^ t *
              (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
                2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1))
            = -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * (r ^ t * r ^ t) -
              2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * (r ^ t * r ^ (t - 1)) := by ring
          _ = _ := by rw [hp1, hp2]
      have hcont : ContinuousOn (fun r => w r * opA m w r) (Set.Ioi 0) := by
        have h1 : ContinuousOn (OMA.P_mo_413854.phi (L n)) (Set.Ioi 0) :=
          OMA.P_mo_413854.contDiffOn_phi.continuousOn
        have h2 : ContinuousOn (deriv (OMA.P_mo_413854.phi (L n))) (Set.Ioi 0) :=
          OMA.P_mo_413854.continuousOn_deriv_phi
        have h3 : ContinuousOn (deriv (deriv (OMA.P_mo_413854.phi (L n)))) (Set.Ioi 0) :=
          OMA.P_mo_413854.continuousOn_deriv_deriv_phi
        have h4 : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Ioi 0) :=
          fun r hr => (Real.continuousAt_rpow_const r (2 * t) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
        have h5 : ContinuousOn (fun r : ℝ => r ^ (2 * t - 1)) (Set.Ioi 0) :=
          fun r hr => (Real.continuousAt_rpow_const r (2 * t - 1) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
        have hrhs : ContinuousOn (fun r =>
            -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
            2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1))
            (Set.Ioi 0) :=
          ((h1.neg.mul h3).mul h4).sub ((((continuousOn_const.mul h1).mul h2)).mul h5)
        exact hrhs.congr hformula
      have hsub : Set.Icc a' 1 ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le ha'_pos hr.1
      have hint_Icc : IntegrableOn (fun r => w r * opA m w r) (Set.Icc a' 1) :=
        (hcont.mono hsub).integrableOn_Icc
      have hsupp : ∀ r ∈ Set.Ioi (0 : ℝ), r ∉ Set.Icc a' 1 → w r * opA m w r = 0 := by
        intro r hr hnot
        rw [hformula r hr]
        rcases not_and_or.mp hnot with hlt | hgt
        · push_neg at hlt
          have hlta : r < a := hlt.trans ha'_lt_a
          rw [OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL hr hlta,
              OMA.P_mo_413854.deriv_deriv_phi_eq_zero_of_lt hL hr hlta]
          ring
        · push_neg at hgt
          have hgtc : c < r := hc_lt_one.trans hgt
          rw [OMA.P_mo_413854.phi_eq_zero hL hgtc.le]
          ring
      rw [IntegrableOn]
      have heq_ind : Set.EqOn (fun r => w r * opA m w r)
          (Set.indicator (Set.Icc a' 1) (fun r => w r * opA m w r)) (Set.Ioi 0) := by
        intro r hr
        by_cases hmem : r ∈ Set.Icc a' 1
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; exact hsupp r hr hmem
      have hint_ind : IntegrableOn (Set.indicator (Set.Icc a' 1) (fun r => w r * opA m w r)) (Set.Ioi 0) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
            Measure.restrict_restrict measurableSet_Icc]
        exact hint_Icc.mono_set Set.inter_subset_left
      exact hint_ind.congr_fun heq_ind.symm measurableSet_Ioi
  · -- 4. Convergence to 0 as n → ∞
    have hupper : Tendsto (fun n : ℕ => Real.exp (-(L n)) + M ^ 2 / L n) atTop (nhds 0) := by
      have hL_top : Tendsto L atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun n => Real.exp (-(L n))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL_top)
      have h2 : Tendsto (fun n => M ^ 2 / L n) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hL_top
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · -- Lower bound: 0 ≤ integral sum
      intro n
      have hL : 0 < L n := by positivity
      set a := Real.exp (-2 * L n)
      set c := Real.exp (-L n)
      have ha_pos : 0 < a := Real.exp_pos _
      have hc_pos : 0 < c := Real.exp_pos _
      have hac : a < c := Real.exp_lt_exp.mpr (by linarith)
      have hc_lt_one : c < 1 := by
        rw [show (1 : ℝ) = Real.exp 0 by simp]
        exact Real.exp_lt_exp.mpr (by linarith)
      set a' := a / 2
      have ha'_pos : 0 < a' := by positivity
      have ha'_lt_a : a' < a := half_lt_self ha_pos
      have ha'_le_one : a' ≤ 1 := (ha'_lt_a.trans (hac.trans hc_lt_one)).le
      set w : ℝ → ℝ := fun r => u n r - χ r * r ^ t
      have h1_nonneg : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), w r ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)
      -- Show second integral equals ∫ r in a'..1, (deriv phi r)^2 * r^(2t) ≥ 0
      have hw_eq : ∀ r ∈ Set.Ioi (0 : ℝ), w r = -(OMA.P_mo_413854.phi (L n) r * r ^ t) := by
        intro r hr
        by_cases hrc : c ≤ r
        · simp [w, u, OMA.P_mo_413854.psi_eq_one hL hrc, OMA.P_mo_413854.phi_eq_zero hL hrc]
        · push_neg at hrc
          have hχ1 : χ r = 1 := hχ_one r ⟨hr, (hrc.trans hc_lt_one).le⟩
          simp only [w, u, hχ1, OMA.P_mo_413854.phi]
          ring
      set g : ℝ → ℝ := fun r => OMA.P_mo_413854.phi (L n) r * r ^ t
      have hformula : ∀ r ∈ Set.Ioi (0 : ℝ),
          w r * opA m w r =
            -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
            2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1) := by
        intro r hr
        have hev : w =ᶠ[𝓝 r] fun x => -g x := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
          exact hw_eq x hx
        have hdg : deriv w =ᶠ[𝓝 r] fun x => -deriv g x := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
          have hevx : w =ᶠ[𝓝 x] fun y => -g y := by
            filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
            exact hw_eq y hy
          rw [hevx.deriv_eq, deriv.fun_neg]
        have hddg : deriv (deriv w) r = -deriv (deriv g) r := by
          rw [hdg.deriv_eq, deriv.fun_neg]
        have hwg : w r * opA m w r = g r * opA m g r := by
          simp only [opA, hw_eq r hr, hddg]
          change (-g r) * (-(-deriv (deriv g) r) + m / r ^ 2 * (-g r)) =
            g r * (-deriv (deriv g) r + m / r ^ 2 * g r)
          ring
        rw [hwg, OMA.P_mo_413854.opA_phi_mul_rpow hm hr]
        have hp1 : r ^ t * r ^ t = r ^ (2 * t) := by rw [← Real.rpow_add hr]; ring_nf
        have hp2 : r ^ t * r ^ (t - 1) = r ^ (2 * t - 1) := by rw [← Real.rpow_add hr]; ring_nf
        change OMA.P_mo_413854.phi (L n) r * r ^ t *
            (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
              2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1)) = _
        calc OMA.P_mo_413854.phi (L n) r * r ^ t *
              (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
                2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1))
            = -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * (r ^ t * r ^ t) -
              2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * (r ^ t * r ^ (t - 1)) := by ring
          _ = _ := by rw [hp1, hp2]
      have hsupp : ∀ r ∈ Set.Ioi (0 : ℝ), r ∉ Set.Ioc a' 1 → w r * opA m w r = 0 := by
        intro r hr hnot
        rw [hformula r hr]
        rcases not_and_or.mp hnot with hle | hgt
        · push_neg at hle
          have hlta : r < a := hle.trans_lt ha'_lt_a
          rw [OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL hr hlta,
              OMA.P_mo_413854.deriv_deriv_phi_eq_zero_of_lt hL hr hlta]
          ring
        · push_neg at hgt
          have hgtc : c < r := hc_lt_one.trans hgt
          rw [OMA.P_mo_413854.phi_eq_zero hL hgtc.le]
          ring
      have hIoc_sub : Set.Ioc a' 1 ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_trans ha'_pos hr.1
      have hint_eq_Ioc : ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r =
          ∫ r in Set.Ioc a' 1, w r * opA m w r :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIoc_sub
          (fun r hr => hsupp r hr.1 hr.2)
      have hint_eq_interval : ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r =
          ∫ r in a'..1, w r * opA m w r := by
        rw [hint_eq_Ioc, intervalIntegral.integral_of_le ha'_le_one]
      -- FTC for H(r) = -phi r * deriv phi r * r^(2t)
      set H : ℝ → ℝ := fun r => -OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t)
      set H' : ℝ → ℝ := fun r =>
        -(deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t) -
        OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
        2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1)
      have hH_sub : Set.uIcc a' 1 ⊆ Set.Ioi (0 : ℝ) := by
        rw [Set.uIcc_of_le ha'_le_one]
        exact fun r hr => lt_of_lt_of_le ha'_pos hr.1
      have hH_deriv : ∀ r ∈ Set.uIcc a' 1, HasDerivAt H (H' r) r :=
        fun r hr => OMA.P_mo_413854.hasDerivAt_boundary (hH_sub hr)
      have hH'_cont : ContinuousOn H' (Set.uIcc a' 1) := by
        have h1 : ContinuousOn (OMA.P_mo_413854.phi (L n)) (Set.Ioi 0) :=
          OMA.P_mo_413854.contDiffOn_phi.continuousOn
        have h2 : ContinuousOn (deriv (OMA.P_mo_413854.phi (L n))) (Set.Ioi 0) :=
          OMA.P_mo_413854.continuousOn_deriv_phi
        have h3 : ContinuousOn (deriv (deriv (OMA.P_mo_413854.phi (L n)))) (Set.Ioi 0) :=
          OMA.P_mo_413854.continuousOn_deriv_deriv_phi
        have h4 : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Ioi 0) :=
          fun r hr => (Real.continuousAt_rpow_const r (2 * t) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
        have h5 : ContinuousOn (fun r : ℝ => r ^ (2 * t - 1)) (Set.Ioi 0) :=
          fun r hr => (Real.continuousAt_rpow_const r (2 * t - 1) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
        exact ((((h2.pow 2).neg.mul h4).sub ((h1.mul h3).mul h4)).sub
          ((((continuousOn_const.mul h1).mul h2)).mul h5)).mono hH_sub
      have hFTC : ∫ r in a'..1, H' r = H 1 - H a' :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hH'_cont.intervalIntegrable)
      have hH1 : H 1 = 0 := by
        simp [H, OMA.P_mo_413854.phi_eq_zero hL hc_lt_one.le]
      have hHa' : H a' = 0 := by
        simp [H, OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL ha'_pos ha'_lt_a]
      have hFTC0 : ∫ r in a'..1, H' r = 0 := by rw [hFTC, hH1, hHa', sub_self]
      have hQ_cont : ContinuousOn (fun r => (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t))
          (Set.uIcc a' 1) := by
        have h2 : ContinuousOn (deriv (OMA.P_mo_413854.phi (L n))) (Set.Ioi 0) :=
          OMA.P_mo_413854.continuousOn_deriv_phi
        have h4 : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Ioi 0) :=
          fun r hr => (Real.continuousAt_rpow_const r (2 * t) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
        exact ((h2.pow 2).mul h4).mono hH_sub
      have hsplit : ∫ r in a'..1, w r * opA m w r =
          ∫ r in a'..1, (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t) := by
        have hcongr : ∫ r in a'..1, w r * opA m w r =
            ∫ r in a'..1, (H' r + (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t)) := by
          apply intervalIntegral.integral_congr
          intro r hr
          dsimp only
          rw [hformula r (hH_sub hr)]
          simp only [H']
          ring
        rw [hcongr, intervalIntegral.integral_add hH'_cont.intervalIntegrable hQ_cont.intervalIntegrable,
            hFTC0, zero_add]
      have h2_nonneg : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r := by
        rw [hint_eq_interval, hsplit]
        apply intervalIntegral.integral_nonneg ha'_le_one
        intro r hr
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (lt_of_lt_of_le ha'_pos hr.1).le _)
      exact add_nonneg h1_nonneg h2_nonneg
    · -- Upper bound: integral sum ≤ exp (-L n) + M^2 / L n
      intro n
      have hL : 0 < L n := by positivity
      set a := Real.exp (-2 * L n)
      set c := Real.exp (-L n)
      have ha_pos : 0 < a := Real.exp_pos _
      have hc_pos : 0 < c := Real.exp_pos _
      have hac : a < c := Real.exp_lt_exp.mpr (by linarith)
      have hc_lt_one : c < 1 := by
        rw [show (1 : ℝ) = Real.exp 0 by simp]
        exact Real.exp_lt_exp.mpr (by linarith)
      set a' := a / 2
      have ha'_pos : 0 < a' := by positivity
      have ha'_lt_a : a' < a := half_lt_self ha_pos
      have ha'_le_one : a' ≤ 1 := (ha'_lt_a.trans (hac.trans hc_lt_one)).le
      set w : ℝ → ℝ := fun r => u n r - χ r * r ^ t
      have hw_eq : ∀ r ∈ Set.Ioi (0 : ℝ), w r = -(OMA.P_mo_413854.phi (L n) r * r ^ t) := by
        intro r hr
        by_cases hrc : c ≤ r
        · simp [w, u, OMA.P_mo_413854.psi_eq_one hL hrc, OMA.P_mo_413854.phi_eq_zero hL hrc]
        · push_neg at hrc
          have hχ1 : χ r = 1 := hχ_one r ⟨hr, (hrc.trans hc_lt_one).le⟩
          simp only [w, u, hχ1, OMA.P_mo_413854.phi]
          ring
      -- Bound 1: ∫ w^2 ≤ c = exp (-L n)
      have hbound1 : ∫ r in Set.Ioi (0 : ℝ), w r ^ 2 ≤ c := by
        have hsupp1 : ∀ r ∈ Set.Ioi (0 : ℝ), r ∉ Set.Ioc 0 c → w r ^ 2 = 0 := by
          intro r hr hnot
          have hrc : c < r := by
            rcases not_and_or.mp hnot with h1 | h2
            · exact absurd hr h1
            · exact not_le.mp h2
          rw [hw_eq r hr, OMA.P_mo_413854.phi_eq_zero hL hrc.le]
          simp
        have hIoc_sub1 : Set.Ioc 0 c ⊆ Set.Ioi (0 : ℝ) := fun r hr => hr.1
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIoc_sub1
          (fun r hr => hsupp1 r hr.1 hr.2)]
        have hcont1 : ContinuousOn (fun r => w r ^ 2) (Set.Ioc 0 c) := by
          have h1 : ContinuousOn (OMA.P_mo_413854.phi (L n)) (Set.Ioi 0) :=
            OMA.P_mo_413854.contDiffOn_phi.continuousOn
          have h2 : ContinuousOn (fun r : ℝ => r ^ t) (Set.Ioi 0) :=
            fun r hr => (Real.continuousAt_rpow_const r t (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
          exact ((((h1.mul h2).neg).pow 2).congr (fun r hr => by simp [hw_eq r hr])).mono hIoc_sub1
        have hint_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 c) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hint_w2 : IntegrableOn (fun r => w r ^ 2) (Set.Ioc 0 c) := by
          refine hint_one.mono' (hcont1.aestronglyMeasurable measurableSet_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (sq_nonneg _), hw_eq r hr.1]
          have hphi0 : 0 ≤ OMA.P_mo_413854.phi (L n) r := OMA.P_mo_413854.phi_nonneg _ _
          have hphi1 : OMA.P_mo_413854.phi (L n) r ≤ 1 := OMA.P_mo_413854.phi_le_one _ _
          have hpow0 : 0 ≤ r ^ t := Real.rpow_nonneg hr.1.le _
          have hpow1 : r ^ t ≤ 1 := Real.rpow_le_one hr.1.le (hr.2.trans hc_lt_one.le) ht_pos.le
          have hprod0 : 0 ≤ OMA.P_mo_413854.phi (L n) r * r ^ t := mul_nonneg hphi0 hpow0
          have hprod1 : OMA.P_mo_413854.phi (L n) r * r ^ t ≤ 1 := by nlinarith
          nlinarith
        calc ∫ r in Set.Ioc 0 c, w r ^ 2
            ≤ ∫ _ in Set.Ioc 0 c, (1 : ℝ) := by
              apply setIntegral_mono_on hint_w2 hint_one measurableSet_Ioc
              intro r hr
              rw [hw_eq r hr.1]
              have hphi0 : 0 ≤ OMA.P_mo_413854.phi (L n) r := OMA.P_mo_413854.phi_nonneg _ _
              have hphi1 : OMA.P_mo_413854.phi (L n) r ≤ 1 := OMA.P_mo_413854.phi_le_one _ _
              have hpow0 : 0 ≤ r ^ t := Real.rpow_nonneg hr.1.le _
              have hpow1 : r ^ t ≤ 1 := Real.rpow_le_one hr.1.le (hr.2.trans hc_lt_one.le) ht_pos.le
              have hprod0 : 0 ≤ OMA.P_mo_413854.phi (L n) r * r ^ t := mul_nonneg hphi0 hpow0
              have hprod1 : OMA.P_mo_413854.phi (L n) r * r ^ t ≤ 1 := by nlinarith
              nlinarith
          _ = c := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr hc_pos.le), sub_zero]
      -- Bound 2: ∫ w * opA m w ≤ M^2 / L n
      have hbound2 : ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r ≤ M ^ 2 / L n := by
        set g : ℝ → ℝ := fun r => OMA.P_mo_413854.phi (L n) r * r ^ t
        have hformula : ∀ r ∈ Set.Ioi (0 : ℝ),
            w r * opA m w r =
              -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
              2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1) := by
          intro r hr
          have hev : w =ᶠ[𝓝 r] fun x => -g x := by
            filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
            exact hw_eq x hx
          have hdg : deriv w =ᶠ[𝓝 r] fun x => -deriv g x := by
            filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
            have hevx : w =ᶠ[𝓝 x] fun y => -g y := by
              filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
              exact hw_eq y hy
            rw [hevx.deriv_eq, deriv.fun_neg]
          have hddg : deriv (deriv w) r = -deriv (deriv g) r := by
            rw [hdg.deriv_eq, deriv.fun_neg]
          have hwg : w r * opA m w r = g r * opA m g r := by
            simp only [opA, hw_eq r hr, hddg]
            change (-g r) * (-(-deriv (deriv g) r) + m / r ^ 2 * (-g r)) =
              g r * (-deriv (deriv g) r + m / r ^ 2 * g r)
            ring
          rw [hwg, OMA.P_mo_413854.opA_phi_mul_rpow hm hr]
          have hp1 : r ^ t * r ^ t = r ^ (2 * t) := by rw [← Real.rpow_add hr]; ring_nf
          have hp2 : r ^ t * r ^ (t - 1) = r ^ (2 * t - 1) := by rw [← Real.rpow_add hr]; ring_nf
          change OMA.P_mo_413854.phi (L n) r * r ^ t *
              (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
                2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1)) = _
          calc OMA.P_mo_413854.phi (L n) r * r ^ t *
                (-deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ t -
                  2 * t * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (t - 1))
              = -OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * (r ^ t * r ^ t) -
                2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * (r ^ t * r ^ (t - 1)) := by ring
            _ = _ := by rw [hp1, hp2]
        have hsupp : ∀ r ∈ Set.Ioi (0 : ℝ), r ∉ Set.Ioc a' 1 → w r * opA m w r = 0 := by
          intro r hr hnot
          rw [hformula r hr]
          rcases not_and_or.mp hnot with hle | hgt
          · push_neg at hle
            have hlta : r < a := hle.trans_lt ha'_lt_a
            rw [OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL hr hlta,
                OMA.P_mo_413854.deriv_deriv_phi_eq_zero_of_lt hL hr hlta]
            ring
          · push_neg at hgt
            have hgtc : c < r := hc_lt_one.trans hgt
            rw [OMA.P_mo_413854.phi_eq_zero hL hgtc.le]
            ring
        have hIoc_sub : Set.Ioc a' 1 ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_trans ha'_pos hr.1
        have hint_eq_interval : ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r =
            ∫ r in a'..1, w r * opA m w r := by
          rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hIoc_sub
            (fun r hr => hsupp r hr.1 hr.2), intervalIntegral.integral_of_le ha'_le_one]
        set H : ℝ → ℝ := fun r => -OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t)
        set H' : ℝ → ℝ := fun r =>
          -(deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t) -
          OMA.P_mo_413854.phi (L n) r * deriv (deriv (OMA.P_mo_413854.phi (L n))) r * r ^ (2 * t) -
          2 * t * OMA.P_mo_413854.phi (L n) r * deriv (OMA.P_mo_413854.phi (L n)) r * r ^ (2 * t - 1)
        have hH_sub : Set.uIcc a' 1 ⊆ Set.Ioi (0 : ℝ) := by
          rw [Set.uIcc_of_le ha'_le_one]
          exact fun r hr => lt_of_lt_of_le ha'_pos hr.1
        have hH_deriv : ∀ r ∈ Set.uIcc a' 1, HasDerivAt H (H' r) r :=
          fun r hr => OMA.P_mo_413854.hasDerivAt_boundary (hH_sub hr)
        have hH'_cont : ContinuousOn H' (Set.uIcc a' 1) := by
          have h1 : ContinuousOn (OMA.P_mo_413854.phi (L n)) (Set.Ioi 0) :=
            OMA.P_mo_413854.contDiffOn_phi.continuousOn
          have h2 : ContinuousOn (deriv (OMA.P_mo_413854.phi (L n))) (Set.Ioi 0) :=
            OMA.P_mo_413854.continuousOn_deriv_phi
          have h3 : ContinuousOn (deriv (deriv (OMA.P_mo_413854.phi (L n)))) (Set.Ioi 0) :=
            OMA.P_mo_413854.continuousOn_deriv_deriv_phi
          have h4 : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Ioi 0) :=
            fun r hr => (Real.continuousAt_rpow_const r (2 * t) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
          have h5 : ContinuousOn (fun r : ℝ => r ^ (2 * t - 1)) (Set.Ioi 0) :=
            fun r hr => (Real.continuousAt_rpow_const r (2 * t - 1) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
          exact ((((h2.pow 2).neg.mul h4).sub ((h1.mul h3).mul h4)).sub
            ((((continuousOn_const.mul h1).mul h2)).mul h5)).mono hH_sub
        have hFTC0 : ∫ r in a'..1, H' r = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hH'_cont.intervalIntegrable)]
          simp [H, OMA.P_mo_413854.phi_eq_zero hL hc_lt_one.le,
                OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL ha'_pos ha'_lt_a]
        set Q : ℝ → ℝ := fun r => (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 * r ^ (2 * t)
        have hQ_cont : ContinuousOn Q (Set.Ioi 0) := by
          have h2 : ContinuousOn (deriv (OMA.P_mo_413854.phi (L n))) (Set.Ioi 0) :=
            OMA.P_mo_413854.continuousOn_deriv_phi
          have h4 : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Ioi 0) :=
            fun r hr => (Real.continuousAt_rpow_const r (2 * t) (Or.inl (Set.mem_Ioi.mp hr).ne')).continuousWithinAt
          exact (h2.pow 2).mul h4
        have hsplit : ∫ r in a'..1, w r * opA m w r = ∫ r in a'..1, Q r := by
          have hcongr : ∫ r in a'..1, w r * opA m w r = ∫ r in a'..1, (H' r + Q r) := by
            apply intervalIntegral.integral_congr
            intro r hr
            dsimp only
            rw [hformula r (hH_sub hr)]
            simp only [H', Q]
            ring
          rw [hcongr, intervalIntegral.integral_add hH'_cont.intervalIntegrable
              (hQ_cont.mono hH_sub).intervalIntegrable, hFTC0, zero_add]
        -- Narrow [a', 1] to [a, c] since Q = 0 outside [a, c]
        have hQ_ac : ∫ r in a'..1, Q r = ∫ r in a..c, Q r := by
          have hQ_int1 : IntervalIntegrable Q volume a' a :=
            (hQ_cont.mono (by
              rw [Set.uIcc_of_le ha'_lt_a.le]
              exact fun r hr => lt_of_lt_of_le ha'_pos hr.1)).intervalIntegrable
          have hQ_int2 : IntervalIntegrable Q volume a c :=
            (hQ_cont.mono (by
              rw [Set.uIcc_of_le hac.le]
              exact fun r hr => lt_of_lt_of_le ha_pos hr.1)).intervalIntegrable
          have hQ_int3 : IntervalIntegrable Q volume c 1 :=
            (hQ_cont.mono (by
              rw [Set.uIcc_of_le hc_lt_one.le]
              exact fun r hr => lt_of_lt_of_le hc_pos hr.1)).intervalIntegrable
          have h1 : ∫ r in a'..a, Q r = 0 := by
            rw [intervalIntegral.integral_of_le ha'_lt_a.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro r hr
            simp [Q, OMA.P_mo_413854.deriv_phi_eq_zero_of_lt hL (lt_trans ha'_pos hr.1) hr.2]
          have h3 : ∫ r in c..1, Q r = 0 := by
            rw [intervalIntegral.integral_of_le hc_lt_one.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro r hr
            simp [Q, OMA.P_mo_413854.deriv_phi_eq_zero_of_gt hL hr.1]
          rw [← intervalIntegral.integral_add_adjacent_intervals hQ_int1 (hQ_int2.trans hQ_int3),
              ← intervalIntegral.integral_add_adjacent_intervals hQ_int2 hQ_int3,
              h1, h3, zero_add, add_zero]
        -- Bound Q r ≤ (M^2 / L^2) * r⁻¹ on [a, c]
        have hQ_le : ∫ r in a..c, Q r ≤ ∫ r in a..c, (M ^ 2 / (L n) ^ 2) * r⁻¹ := by
          apply intervalIntegral.integral_mono_on hac.le
            ((hQ_cont.mono (by
              rw [Set.uIcc_of_le hac.le]
              exact fun r hr => lt_of_lt_of_le ha_pos hr.1)).intervalIntegrable)
          · apply IntervalIntegrable.const_mul
            exact intervalIntegral.intervalIntegrable_inv (fun r hr => by
              rw [Set.uIcc_of_le hac.le] at hr
              exact (lt_of_lt_of_le ha_pos hr.1).ne') continuousOn_id
          · intro r hr
            have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr.1
            have hr_le1 : r ≤ 1 := hr.2.trans hc_lt_one.le
            have harg_mem : Real.log r / L n + 2 ∈ Set.Icc (0 : ℝ) 1 := by
              constructor
              · have hlog : -2 * L n ≤ Real.log r := by
                  calc -2 * L n = Real.log a := (Real.log_exp _).symm
                    _ ≤ Real.log r := Real.log_le_log ha_pos hr.1
                have hdiv : -2 ≤ Real.log r / L n := by
                  rw [le_div_iff₀ hL]; linarith
                linarith
              · have hlog : Real.log r ≤ -L n := by
                  calc Real.log r ≤ Real.log c := Real.log_le_log hr_pos hr.2
                    _ = -L n := Real.log_exp _
                have hdiv : Real.log r / L n ≤ -1 := by
                  rw [div_le_iff₀ hL]; linarith
                linarith
            have hst_bound : |deriv Real.smoothTransition (Real.log r / L n + 2)| ≤ M :=
              hM_bound _ harg_mem
            have hdphi : |deriv (OMA.P_mo_413854.phi (L n)) r| ≤ M / (L n * r) := by
              rw [OMA.P_mo_413854.deriv_phi_eq hL hr_pos, abs_div, abs_neg,
                  abs_of_pos (mul_pos hL hr_pos)]
              exact div_le_div_of_nonneg_right hst_bound (mul_pos hL hr_pos).le
            have hdphi_sq : (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 ≤ M ^ 2 / (L n * r) ^ 2 := by
              have hsq : (deriv (OMA.P_mo_413854.phi (L n)) r) ^ 2 ≤ (M / (L n * r)) ^ 2 := by
                rw [← sq_abs (deriv (OMA.P_mo_413854.phi (L n)) r)]
                exact pow_le_pow_left₀ (abs_nonneg _) hdphi 2
              simpa [div_pow] using hsq
            have hrpow_le : r ^ (2 * t) ≤ r := by
              calc r ^ (2 * t) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 h2t_ge
                _ = r := Real.rpow_one r
            have hQ_bound : Q r ≤ (M ^ 2 / (L n * r) ^ 2) * r :=
              mul_le_mul hdphi_sq hrpow_le (Real.rpow_nonneg hr_pos.le _)
                (div_nonneg (sq_nonneg _) (sq_nonneg _))
            calc Q r ≤ (M ^ 2 / (L n * r) ^ 2) * r := hQ_bound
              _ = (M ^ 2 / (L n) ^ 2) * r⁻¹ := by field_simp [hL.ne', hr_pos.ne']
        have hinv_eval : ∫ r in a..c, (M ^ 2 / (L n) ^ 2) * r⁻¹ = M ^ 2 / L n := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos hc_pos]
          have hca : c / a = Real.exp (L n) := by
            simp only [a, c, ← Real.exp_sub]
            congr 1
            ring
          rw [hca, Real.log_exp]
          field_simp [hL.ne']
        rw [hint_eq_interval, hsplit, hQ_ac]
        exact hQ_le.trans_eq hinv_eval
      exact add_le_add hbound1 hbound2
