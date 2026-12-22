import OMAStatements.S_mo_222768

open OMA.S_mo_222768

namespace OMA.P_mo_222768

open Filter Set Topology

/-- The meromorphic function `f(w) = ∑ k, q_k / (w - z_k)` whose conjugate is `electricField`. -/
noncomputable def fieldMerom {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) (w : ℂ) : ℂ :=
  ∑ k : Fin m, (q k : ℂ) / (w - z k)

private lemma electricField_eq_conj_fieldMerom {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {w : ℂ} (hw : ∀ k : Fin m, w ≠ z k) :
    electricField z q w = starRingEnd ℂ (fieldMerom z q w) := by
  unfold electricField fieldMerom
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, Complex.conj_ofReal]
  have hne : w - z k ≠ 0 := sub_ne_zero.mpr (hw k)
  have hnorm : ((‖w - z k‖ ^ 2 : ℝ) : ℂ) = (w - z k) * starRingEnd ℂ (w - z k) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hconj : starRingEnd ℂ (w - z k) ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr hne
  field_simp [hne, hconj]

private lemma hasDerivAt_comp_real {g : ℂ → ℂ} {u : ℝ → ℂ} {g' u' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => g (u s)) (g' * u') t := by
  simpa [Function.comp_def, ContinuousLinearMap.smul_apply, smul_eq_mul] using
    hg.complexToReal_fderiv.comp_hasDerivAt t hu

private lemma exists_pos_smul_electricField {m : ℕ} {z : Fin m → ℂ} {q : Fin m → ℝ}
    {γ : ℝ → ℂ} {γ' : ℂ} {t r : ℝ}
    (hγ : HasDerivAt γ γ' t)
    (hw : ∀ k : Fin m, γ t ≠ z k)
    (hr : 0 < r)
    (hprod : fieldMerom z q (γ t) * γ' = (r : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt γ (c • electricField z q (γ t)) t := by
  have hf_ne : fieldMerom z q (γ t) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (Complex.ofReal_ne_zero.mpr hr.ne') hprod.symm
  have hnorm_pos : 0 < ‖fieldMerom z q (γ t)‖ ^ 2 := by
    positivity
  refine ⟨r / ‖fieldMerom z q (γ t)‖ ^ 2, div_pos hr hnorm_pos, ?_⟩
  convert hγ using 1
  rw [electricField_eq_conj_fieldMerom z q hw, Complex.real_smul]
  have hnorm_eq : ((‖fieldMerom z q (γ t)‖ ^ 2 : ℝ) : ℂ) =
      fieldMerom z q (γ t) * starRingEnd ℂ (fieldMerom z q (γ t)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hγ'_eq : γ' = (r : ℂ) / fieldMerom z q (γ t) :=
    eq_div_of_mul_eq hf_ne (by rwa [mul_comm])
  rw [hγ'_eq, Complex.ofReal_div, hnorm_eq]
  have hconj_ne : starRingEnd ℂ (fieldMerom z q (γ t)) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hf_ne
  field_simp [hf_ne, hconj_ne]

private lemma one_sub_mul_mem_slitPlane {a ζ : ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ‖a‖ < M) (hζ : ‖ζ‖ < M⁻¹) :
    1 - a * ζ ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hmul : ‖a * ζ‖ < 1 := by
    rw [norm_mul]
    calc ‖a‖ * ‖ζ‖ < M * M⁻¹ := by
          exact mul_lt_mul'' ha hζ (norm_nonneg a) (norm_nonneg ζ)
      _ = 1 := mul_inv_cancel₀ hM.ne'
  have hre : (a * ζ).re ≤ ‖a * ζ‖ := Complex.re_le_norm (a * ζ)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mul_ne_zero {a ζ : ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ‖a‖ < M) (hζ : ‖ζ‖ < M⁻¹) :
    1 - a * ζ ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hM ha hζ)

private lemma inv_ne_of_norm_lt {a ζ : ℂ} {M : ℝ} (hM : 0 < M)
    (ha : ‖a‖ < M) (hζ : ‖ζ‖ < M⁻¹) (hζ0 : ζ ≠ 0) :
    ζ⁻¹ ≠ a := by
  intro heq
  have h1 : M < ‖ζ⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hM (norm_pos_iff.mpr hζ0)).mpr hζ
  rw [heq] at h1
  linarith

/-- Logarithmic potential term `L(ζ) = ∑ k, q_k * log(1 - z_k * ζ)` near `ζ = 0`. -/
noncomputable def logPot {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) (ζ : ℂ) : ℂ :=
  ∑ k : Fin m, (q k : ℂ) * Complex.log (1 - z k * ζ)

/-- Derivative of `logPot` near `ζ = 0`. -/
noncomputable def logPotDeriv {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) (ζ : ℂ) : ℂ :=
  ∑ k : Fin m, (q k : ℂ) * (-z k / (1 - z k * ζ))

private lemma logPot_zero {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) :
    logPot z q 0 = 0 := by
  simp [logPot]

private lemma hasStrictDerivAt_logPot {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {M : ℝ} (hM : 0 < M) (hz : ∀ k : Fin m, ‖z k‖ < M)
    {ζ : ℂ} (hζ : ‖ζ‖ < M⁻¹) :
    HasStrictDerivAt (logPot z q) (logPotDeriv z q ζ) ζ := by
  unfold logPot logPotDeriv
  refine HasStrictDerivAt.fun_sum fun k _ => ?_
  have hlin : HasStrictDerivAt (fun w : ℂ => 1 - z k * w) (-z k) ζ := by
    have h1 := (hasStrictDerivAt_id ζ).const_mul (z k)
    have h2 := (hasStrictDerivAt_const ζ (1 : ℂ)).sub h1
    simpa [Pi.sub_def] using h2
  have hslit : 1 - z k * ζ ∈ Complex.slitPlane :=
    one_sub_mul_mem_slitPlane hM (hz k) hζ
  have hlog : HasStrictDerivAt (fun w : ℂ => Complex.log (1 - z k * w))
      ((1 - z k * ζ)⁻¹ * (-z k)) ζ := by
    simpa [Function.comp_def] using (Complex.hasStrictDerivAt_log hslit).comp ζ hlin
  have heq : (q k : ℂ) * ((1 - z k * ζ)⁻¹ * -z k) = (q k : ℂ) * (-z k / (1 - z k * ζ)) := by
    rw [div_eq_mul_inv]
    ring
  rw [← heq]
  exact hlog.const_mul (q k : ℂ)

private lemma analyticAt_logPot {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {M : ℝ} (hM : 0 < M) (hz : ∀ k : Fin m, ‖z k‖ < M) :
    AnalyticAt ℂ (logPot z q) 0 := by
  have hdiff : DifferentiableOn ℂ (logPot z q) (Metric.ball (0 : ℂ) M⁻¹) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact (hasStrictDerivAt_logPot z q hM hz hζ).hasDerivAt.differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (inv_pos.mpr hM)))

private lemma fieldMerom_inv_eq_of_sum_zero {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hQ : ∑ k : Fin m, q k = 0)
    {M : ℝ} (hM : 0 < M) (hz : ∀ k : Fin m, ‖z k‖ < M)
    {ζ : ℂ} (hζ : ‖ζ‖ < M⁻¹) (hζ0 : ζ ≠ 0) :
    fieldMerom z q ζ⁻¹ = -(ζ ^ 2) * logPotDeriv z q ζ := by
  unfold fieldMerom logPotDeriv
  rw [Finset.mul_sum]
  have hQ' : (∑ k : Fin m, (q k : ℂ) * ζ) = 0 := by
    rw [← Finset.sum_mul]
    have : (∑ k : Fin m, (q k : ℂ)) = 0 := by
      exact_mod_cast hQ
    rw [this, zero_mul]
  rw [← sub_zero (∑ k : Fin m, (q k : ℂ) / (ζ⁻¹ - z k)), ← hQ', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : 1 - z k * ζ ≠ 0 := one_sub_mul_ne_zero hM (hz k) hζ
  have h1' : 1 - ζ * z k ≠ 0 := by rwa [mul_comm]
  have h2 : ζ⁻¹ - z k ≠ 0 := sub_ne_zero.mpr (inv_ne_of_norm_lt hM (hz k) hζ hζ0)
  field_simp [hζ0, h1, h1', h2]
  ring

/-- Case 1: Total charge `Q = ∑ k, q k ≠ 0`. -/
private lemma hasUnboundedFieldLine_of_sum_ne_zero {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hQ : ∑ k : Fin m, q k ≠ 0) :
    HasUnboundedFieldLine z q := by
  set Q : ℝ := ∑ k : Fin m, q k
  have hQ_ne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ
  set M : ℝ := (∑ k : Fin m, ‖z k‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ k : Fin m, ‖z k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (z k)
    linarith
  have hz : ∀ k : Fin m, ‖z k‖ < M := by
    intro k
    have hle : ‖z k‖ ≤ ∑ j : Fin m, ‖z j‖ :=
      Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg (z j)) (Finset.mem_univ k)
    linarith
  let φ : ℂ → ℂ := fun ζ => ζ * Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ)
  let φ' : ℂ → ℂ := fun ζ =>
    Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ) * (1 - (Q : ℂ)⁻¹ * ζ * logPotDeriv z q ζ)
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ ζ : ℂ, ‖ζ‖ < M⁻¹ → HasStrictDerivAt φ (φ' ζ) ζ := by
    intro ζ hζ
    have hL := hasStrictDerivAt_logPot z q hM hz hζ
    have harg : HasStrictDerivAt (fun w => -(Q : ℂ)⁻¹ * logPot z q w)
        (-(Q : ℂ)⁻¹ * logPotDeriv z q ζ) ζ := hL.const_mul (-(Q : ℂ)⁻¹)
    have hexp : HasStrictDerivAt (fun w => Complex.exp (-(Q : ℂ)⁻¹ * logPot z q w))
        (Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ) * (-(Q : ℂ)⁻¹ * logPotDeriv z q ζ)) ζ :=
      (Complex.hasStrictDerivAt_exp _).comp ζ harg
    have hmul : HasStrictDerivAt φ
        (1 * Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ) +
          ζ * (Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ) * (-(Q : ℂ)⁻¹ * logPotDeriv z q ζ))) ζ := by
      simpa [φ, Pi.mul_def] using (hasStrictDerivAt_id ζ).mul hexp
    convert hmul using 1
    dsimp only [φ']
    ring
  have hφ'0 : φ' 0 = 1 := by
    simp [φ', logPot_zero]
  have hφ0 : HasStrictDerivAt φ 1 0 := by
    rw [← hφ'0]
    exact hφ_deriv 0 (by simpa using inv_pos.mpr hM)
  let Φ := (hφ0.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph φ
  have hΦ_apply : ∀ ζ, Φ ζ = φ ζ := fun _ => rfl
  have h0_src : (0 : ℂ) ∈ Φ.source :=
    (hφ0.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ Φ.target := by
    rw [← hφ_zero, ← hΦ_apply]
    exact Φ.map_source h0_src
  have hΦ_symm0 : Φ.symm 0 = 0 := by
    have h := Φ.left_inv h0_src
    rwa [hΦ_apply, hφ_zero] at h
  have hφ'_cont : ContinuousAt φ' 0 := by
    have h1 : ContinuousAt (fun ζ => Complex.exp (-(Q : ℂ)⁻¹ * logPot z q ζ)) 0 := by
      have hL0 := (analyticAt_logPot z q hM hz).continuousAt
      exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hL0)
    have h2 : ContinuousAt (logPotDeriv z q) 0 := by
      have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ < M⁻¹ :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using inv_pos.mpr hM)
      have heq : deriv (logPot z q) =ᶠ[𝓝 (0 : ℂ)] logPotDeriv z q := by
        filter_upwards [hball] with ζ hζ
        exact (hasStrictDerivAt_logPot z q hM hz hζ).hasDerivAt.deriv
      exact ((analyticAt_logPot z q hM hz).deriv.continuousAt).congr heq
    exact h1.mul (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul h2))
  have hsymm_cont : ContinuousAt Φ.symm 0 := Φ.symm.continuousAt h0_tgt
  have hev_tgt : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Φ.target := Φ.open_target.mem_nhds h0_tgt
  have hev_ball : ∀ᶠ y in 𝓝 (0 : ℂ), ‖Φ.symm y‖ < M⁻¹ := by
    have hopen : IsOpen {ζ : ℂ | ‖ζ‖ < M⁻¹} := isOpen_lt continuous_norm continuous_const
    have hmem : {ζ : ℂ | ‖ζ‖ < M⁻¹} ∈ 𝓝 (Φ.symm 0) :=
      hopen.mem_nhds (by simp [hΦ_symm0, inv_pos.mpr hM])
    exact hsymm_cont.preimage_mem_nhds hmem
  have hev_ne : ∀ᶠ y in 𝓝 (0 : ℂ), φ' (Φ.symm y) ≠ 0 := by
    have hne0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ' ζ ≠ 0 :=
      hφ'_cont.eventually_ne (by rw [hφ'0]; exact one_ne_zero)
    have hsymm_tendsto : Tendsto Φ.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [hΦ_symm0] using hsymm_cont.tendsto
    exact hsymm_tendsto.eventually hne0
  have hev_all : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ Φ.target ∧ ‖Φ.symm y‖ < M⁻¹ ∧ φ' (Φ.symm y) ≠ 0 :=
    hev_tgt.and (hev_ball.and hev_ne)
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨ε, hε_pos, hε⟩
  let s : ℝ → ℝ := fun t => if Q < 0 then t else ε - t
  let σ : ℝ := if Q < 0 then 1 else -1
  let η : ℝ → ℂ := fun t => Φ.symm (s t : ℂ)
  let γ : ℝ → ℂ := fun t => (η t)⁻¹
  refine ⟨ε, γ, hε_pos, ?_, ?_⟩
  · intro t ht
    have hs_pos : 0 < s t := by
      dsimp only [s]
      split_ifs <;> linarith [ht.1, ht.2]
    have hs_lt : s t < ε := by
      dsimp only [s]
      split_ifs <;> linarith [ht.1, ht.2]
    have hs_dist : dist (s t : ℂ) 0 < ε := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact hs_lt
    obtain ⟨hy_tgt, hη_ball, hφ'_ne⟩ := hε hs_dist
    have hφ_η : φ (η t) = (s t : ℂ) := Φ.right_inv hy_tgt
    have hη_ne : η t ≠ 0 := by
      intro h0
      rw [h0, hφ_zero] at hφ_η
      exact (Complex.ofReal_ne_zero.mpr hs_pos.ne') hφ_η.symm
    have hγ_avoid : ∀ k : Fin m, γ t ≠ z k := fun k =>
      inv_ne_of_norm_lt hM (hz k) hη_ball hη_ne
    refine ⟨hγ_avoid, ?_⟩
    have hs_deriv : HasDerivAt s σ t := by
      dsimp only [s, σ]
      split_ifs
      · exact hasDerivAt_id t
      · simpa [Pi.sub_def] using (hasDerivAt_const t ε).sub (hasDerivAt_id t)
    have hΦ_symm_deriv : HasDerivAt Φ.symm (φ' (η t))⁻¹ (s t : ℂ) :=
      Φ.hasDerivAt_symm hy_tgt hφ'_ne (hφ_deriv (η t) hη_ball).hasDerivAt
    have hη_deriv : HasDerivAt η ((φ' (η t))⁻¹ * (σ : ℂ)) t :=
      hasDerivAt_comp_real hΦ_symm_deriv hs_deriv.ofReal_comp
    have hγ_deriv : HasDerivAt γ (-((η t ^ 2)⁻¹) * ((φ' (η t))⁻¹ * (σ : ℂ))) t :=
      hasDerivAt_comp_real (hasDerivAt_inv hη_ne) hη_deriv
    have hφ'_rel : φ' (η t) = (s t : ℂ) * (Q : ℂ)⁻¹ * (η t ^ 2)⁻¹ * fieldMerom z q (γ t) := by
      have hfactor : φ' (η t) = φ (η t) * ((η t)⁻¹ - (Q : ℂ)⁻¹ * logPotDeriv z q (η t)) := by
        dsimp only [φ', φ]
        field_simp [hη_ne]
      rw [hfactor, hφ_η]
      have hsum : (η t)⁻¹ - (Q : ℂ)⁻¹ * logPotDeriv z q (η t) =
          (Q : ℂ)⁻¹ * (η t ^ 2)⁻¹ * fieldMerom z q (γ t) := by
        unfold logPotDeriv fieldMerom
        have hQ_sum : (Q : ℂ) = ∑ k : Fin m, (q k : ℂ) := by
          simp [Q]
        have h1 : (η t)⁻¹ = (Q : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * (η t)⁻¹ := by
          rw [← Finset.sum_mul, ← hQ_sum]
          field_simp [hQ_ne]
        rw [h1, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1sub : 1 - z k * η t ≠ 0 := one_sub_mul_ne_zero hM (hz k) hη_ball
        have h1sub' : 1 - η t * z k ≠ 0 := by rwa [mul_comm]
        have hsub : (η t)⁻¹ - z k ≠ 0 := sub_ne_zero.mpr (hγ_avoid k)
        dsimp only [γ]
        field_simp [hQ_ne, hη_ne, h1sub, h1sub', hsub]
        ring
      rw [hsum]
      ring
    have hr_pos : 0 < -Q * σ / s t := by
      have hnum : 0 < -Q * σ := by
        dsimp only [σ]
        split_ifs with hlt
        · linarith
        · have hgt : 0 < Q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hQ)
          linarith
      exact div_pos hnum hs_pos
    have hprod : fieldMerom z q (γ t) * (-((η t ^ 2)⁻¹) * ((φ' (η t))⁻¹ * (σ : ℂ))) =
        ((-Q * σ / s t : ℝ) : ℂ) := by
      have hs_ne : (s t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hf_ne : fieldMerom z q (γ t) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hφ'_rel
        exact hφ'_ne hφ'_rel
      rw [hφ'_rel]
      push_cast
      field_simp [hs_ne, hQ_ne, hη_ne, hf_ne]
    exact exists_pos_smul_electricField hγ_deriv hγ_avoid hr_pos hprod
  · intro R
    set δ : ℝ := (max R 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    have hev_small : ∀ᶠ y in 𝓝 (0 : ℂ), ‖Φ.symm y‖ < δ := by
      have hopen : IsOpen {ζ : ℂ | ‖ζ‖ < δ} := isOpen_lt continuous_norm continuous_const
      exact hsymm_cont.preimage_mem_nhds (hopen.mem_nhds (by simp [hΦ_symm0, hδ_pos]))
    rcases Metric.eventually_nhds_iff.mp hev_small with ⟨ρ, hρ_pos, hρ⟩
    set r₀ : ℝ := min (ε / 2) (ρ / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hε_pos) (half_pos hρ_pos)
    have hr₀_lt_ε : r₀ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have hr₀_lt_ρ : r₀ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
    let t₀ : ℝ := if Q < 0 then r₀ else ε - r₀
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := by
      dsimp only [t₀]
      split_ifs <;> constructor <;> linarith
    have hs_t₀ : s t₀ = r₀ := by
      dsimp only [s, t₀]
      split_ifs <;> ring
    have hs_dist_ε : dist (s t₀ : ℂ) 0 < ε := by
      rw [hs_t₀, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact hr₀_lt_ε
    have hs_dist_ρ : dist (s t₀ : ℂ) 0 < ρ := by
      rw [hs_t₀, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact hr₀_lt_ρ
    have hη_lt : ‖η t₀‖ < δ := hρ hs_dist_ρ
    obtain ⟨hy_tgt, _, _⟩ := hε hs_dist_ε
    have hη_ne : η t₀ ≠ 0 := by
      intro h0
      have hφ_η : φ (η t₀) = (s t₀ : ℂ) := Φ.right_inv hy_tgt
      rw [h0, hφ_zero, hs_t₀] at hφ_η
      exact (Complex.ofReal_ne_zero.mpr hr₀_pos.ne') hφ_η.symm
    refine ⟨t₀, ht₀_mem, ?_⟩
    have hγ_norm : max R 1 < ‖γ t₀‖ := by
      dsimp only [γ]
      rw [norm_inv]
      have hmax_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      exact (lt_inv_comm₀ hmax_pos (norm_pos_iff.mpr hη_ne)).mpr hη_lt
    exact lt_of_le_of_lt (le_max_left R 1) hγ_norm

/-- Non-vanishing of `logPot` near `0` when `m > 0`, `z` is injective, `q k ≠ 0`, and `∑ q = 0`. -/
private lemma logPot_not_eventually_zero {m : ℕ} (hm : 0 < m)
    (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hz_inj : Function.Injective z) (hq_ne : ∀ k : Fin m, q k ≠ 0)
    (hQ : ∑ k : Fin m, q k = 0)
    {M : ℝ} (hM : 0 < M) (hz : ∀ k : Fin m, ‖z k‖ < M) :
    ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), logPot z q ζ = 0 := by
  intro hzero
  have hderiv_zero : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv (logPot z q) ζ = 0 := by
    have heq : logPot z q =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := hzero
    filter_upwards [heq.deriv] with ζ hζ
    simpa using hζ
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ < M⁻¹ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using inv_pos.mpr hM)
  have hG'_zero : ∀ᶠ ζ in 𝓝 (0 : ℂ), logPotDeriv z q ζ = 0 := by
    filter_upwards [hderiv_zero, hball] with ζ h1 h2
    rw [← (hasStrictDerivAt_logPot z q hM hz h2).hasDerivAt.deriv]
    exact h1
  rcases Metric.eventually_nhds_iff.mp (hG'_zero.and hball) with ⟨r, hr_pos, hr⟩
  let P : Polynomial ℂ :=
    ∑ k : Fin m, Polynomial.C (q k : ℂ) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (z j))
  have hP_ne : P ≠ 0 := by
    let k₀ : Fin m := ⟨0, hm⟩
    intro hP0
    have heval0 : P.eval (z k₀) = 0 := by rw [hP0, Polynomial.eval_zero]
    have heval : P.eval (z k₀) =
        (q k₀ : ℂ) * ∏ j ∈ Finset.univ.erase k₀, (z k₀ - z j) := by
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.sum_eq_single k₀]
      · intro k _ hk
        have hmem : k₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
        rw [Finset.prod_eq_zero hmem (sub_self (z k₀)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [heval] at heval0
    have hprod_ne : (∏ j ∈ Finset.univ.erase k₀, (z k₀ - z j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hj_ne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (fun heq => hj_ne (hz_inj heq).symm)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hq_ne k₀)) hprod_ne heval0
  have hP_roots_large : ∀ w : ℂ, max r⁻¹ M < ‖w‖ → P.IsRoot w := by
    intro w hw
    have hw_r : r⁻¹ < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
    have hw_M : M < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hw_pos : 0 < ‖w‖ := lt_trans hM hw_M
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hwinv_r : dist w⁻¹ 0 < r := by
      rw [dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hw_pos hr_pos).mpr hw_r
    obtain ⟨hG'0, hwinv_M⟩ := hr hwinv_r
    have hf0 : fieldMerom z q w = 0 := by
      have hrel := fieldMerom_inv_eq_of_sum_zero z q hQ hM hz hwinv_M (inv_ne_zero hw_ne)
      rw [inv_inv, hG'0, mul_zero] at hrel
      exact hrel
    show P.eval w = 0
    have heval : P.eval w = (∏ j : Fin m, (w - z j)) * fieldMerom z q w := by
      simp only [P, fieldMerom, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hwk : w - z k ≠ 0 := by
        intro h0
        have heq : w = z k := sub_eq_zero.mp h0
        have : ‖w‖ < M := heq ▸ hz k
        linarith
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w - z j) (Finset.mem_univ k)]
      field_simp [hwk]
    rw [heval, hf0, mul_zero]
  have hfin : {w : ℂ | P.IsRoot w}.Finite := Polynomial.finite_setOf_isRoot hP_ne
  let g : ℕ → ℂ := fun n => ((max r⁻¹ M + (n : ℝ) + 1 : ℝ) : ℂ)
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 : max r⁻¹ M + (a : ℝ) + 1 = max r⁻¹ M + (b : ℝ) + 1 :=
      Complex.ofReal_injective hab
    have h2 : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective h2
  have hg_mem : ∀ n : ℕ, g n ∈ {w : ℂ | P.IsRoot w} := by
    intro n
    apply hP_roots_large
    have hpos : 0 ≤ max r⁻¹ M + (n : ℝ) + 1 := by
      have : 0 ≤ max r⁻¹ M := le_trans hM.le (le_max_right _ _)
      positivity
    simp only [g, Complex.norm_real, Real.norm_of_nonneg hpos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (Set.infinite_of_injective_forall_mem hg_inj hg_mem) hfin

/-- Case 2: Total charge `∑ k, q k = 0`. -/
private lemma hasUnboundedFieldLine_of_sum_zero {m : ℕ} (hm : 0 < m)
    (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hz_inj : Function.Injective z) (hq_ne : ∀ k : Fin m, q k ≠ 0)
    (hQ : ∑ k : Fin m, q k = 0) :
    HasUnboundedFieldLine z q := by
  set M : ℝ := (∑ k : Fin m, ‖z k‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ k : Fin m, ‖z k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (z k)
    linarith
  have hz : ∀ k : Fin m, ‖z k‖ < M := by
    intro k
    have hle : ‖z k‖ ≤ ∑ j : Fin m, ‖z j‖ :=
      Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg (z j)) (Finset.mem_univ k)
    linarith
  have hG_an : AnalyticAt ℂ (logPot z q) 0 := analyticAt_logPot z q hM hz
  have hG_not0 : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), logPot z q ζ = 0 :=
    logPot_not_eventually_zero hm z q hz_inj hq_ne hQ hM hz
  obtain ⟨d, H, hH_an, hH0_ne, hG_eq⟩ :=
    (hG_an.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hG_not0
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 := hG_eq.self_of_nhds
    simp [hd0, logPot_zero] at h0
    exact hH0_ne h0.symm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  have hd_cast_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  let c₀ : ℂ := Complex.exp (Complex.log (H 0) / (d : ℂ))
  have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hc₀_pow : c₀ ^ d = H 0 := by
    dsimp only [c₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_cast_ne, Complex.exp_log hH0_ne]
  let ψ : ℂ → ℂ := fun ζ => c₀ * Complex.exp (Complex.log (H ζ / H 0) / (d : ℂ))
  let φ : ℂ → ℂ := fun ζ => ζ * ψ ζ
  have hlog_an : AnalyticAt ℂ Complex.log 1 := by
    have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
      (Complex.hasStrictDerivAt_log hw).hasDerivAt.differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hHdiv_an : AnalyticAt ℂ (fun ζ => H ζ / H 0) 0 :=
    hH_an.div analyticAt_const hH0_ne
  have hHdiv0 : H 0 / H 0 = 1 := div_self hH0_ne
  have hlogH_an : AnalyticAt ℂ (fun ζ => Complex.log (H ζ / H 0)) 0 := by
    have hlog_an' : AnalyticAt ℂ Complex.log (H 0 / H 0) := by rwa [hHdiv0]
    exact AnalyticAt.comp (g := Complex.log) hlog_an' hHdiv_an
  have hψ_an : AnalyticAt ℂ ψ 0 := by
    have hdiv_an : AnalyticAt ℂ (fun ζ => Complex.log (H ζ / H 0) / (d : ℂ)) 0 :=
      hlogH_an.div analyticAt_const hd_cast_ne
    have hexp_an : AnalyticAt ℂ Complex.exp (Complex.log (H 0 / H 0) / (d : ℂ)) :=
      Complex.differentiable_exp.analyticAt _
    exact analyticAt_const.mul
      (AnalyticAt.comp (g := Complex.exp) hexp_an hdiv_an)
  have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_id.mul hψ_an
  have hψ0 : ψ 0 = c₀ := by
    simp [ψ, hHdiv0]
  have hφ0_val : φ 0 = 0 := by simp [φ]
  have hφ_deriv0 : HasDerivAt φ c₀ 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).mul hψ_an.differentiableAt.hasDerivAt
    simpa [φ, hψ0, Pi.mul_def] using h1
  have hφ_strict0 : HasStrictDerivAt φ c₀ 0 := by
    have h1 := (hφ_an.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
    rwa [hφ_deriv0.deriv] at h1
  let Φ := (hφ_strict0.hasStrictFDerivAt_equiv hc₀_ne).toOpenPartialHomeomorph φ
  have hΦ_apply : ∀ ζ, Φ ζ = φ ζ := fun _ => rfl
  have h0_src : (0 : ℂ) ∈ Φ.source :=
    (hφ_strict0.hasStrictFDerivAt_equiv hc₀_ne).mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ Φ.target := by
    rw [← hφ0_val, ← hΦ_apply]
    exact Φ.map_source h0_src
  have hΦ_symm0 : Φ.symm 0 = 0 := by
    have h := Φ.left_inv h0_src
    rwa [hΦ_apply, hφ0_val] at h
  have hsymm_cont : ContinuousAt Φ.symm 0 := Φ.symm.continuousAt h0_tgt
  have hev_φ_pow : ∀ᶠ ζ in 𝓝 (0 : ℂ), (φ ζ) ^ d = logPot z q ζ := by
    have hH_ne : ∀ᶠ ζ in 𝓝 (0 : ℂ), H ζ ≠ 0 := hH_an.continuousAt.eventually_ne hH0_ne
    filter_upwards [hG_eq, hH_ne] with ζ hGζ hHζ
    have hdiv_ne : H ζ / H 0 ≠ 0 := div_ne_zero hHζ hH0_ne
    have hpow : (φ ζ) ^ d = ζ ^ d * H ζ := by
      dsimp only [φ, ψ]
      rw [mul_pow, mul_pow, hc₀_pow, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ hd_cast_ne, Complex.exp_log hdiv_ne]
      field_simp [hH0_ne]
    rw [hpow]
    simpa [smul_eq_mul] using hGζ.symm
  have hev_φ_diff : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasDerivAt φ (deriv φ ζ) ζ ∧ deriv φ ζ ≠ 0 := by
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ φ ζ := hφ_an.eventually_analyticAt
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv φ ζ ≠ 0 :=
      hφ_an.deriv.continuousAt.eventually_ne (by rw [hφ_deriv0.deriv]; exact hc₀_ne)
    filter_upwards [h1, h2] with ζ hζ1 hζ2
    exact ⟨hζ1.differentiableAt.hasDerivAt, hζ2⟩
  have hev_ball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ < M⁻¹ :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using inv_pos.mpr hM)
  have hev_good_ζ : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      ‖ζ‖ < M⁻¹ ∧ (φ ζ) ^ d = logPot z q ζ ∧ HasDerivAt φ (deriv φ ζ) ζ ∧ deriv φ ζ ≠ 0 :=
    hev_ball.and (hev_φ_pow.and hev_φ_diff)
  have hev_good_y : ∀ᶠ y in 𝓝 (0 : ℂ),
      y ∈ Φ.target ∧ ‖Φ.symm y‖ < M⁻¹ ∧ (φ (Φ.symm y)) ^ d = logPot z q (Φ.symm y) ∧
      HasDerivAt φ (deriv φ (Φ.symm y)) (Φ.symm y) ∧ deriv φ (Φ.symm y) ≠ 0 := by
    have hsymm_tendsto : Tendsto Φ.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [hΦ_symm0] using hsymm_cont.tendsto
    exact Filter.Eventually.and (Φ.open_target.mem_nhds h0_tgt) (hsymm_tendsto.eventually hev_good_ζ)
  rcases Metric.eventually_nhds_iff.mp hev_good_y with ⟨δ, hδ_pos, hδ⟩
  set ε : ℝ := δ ^ d
  have hε_pos : 0 < ε := pow_pos hδ_pos d
  let u : ℝ → ℝ := fun t => Real.rpow t ((d : ℝ)⁻¹)
  let η : ℝ → ℂ := fun t => Φ.symm (u t : ℂ)
  let γ : ℝ → ℂ := fun t => (η t)⁻¹
  have hu_lt : ∀ t ∈ Set.Ioo (0 : ℝ) ε, u t < δ := by
    intro t ht
    have hu_pos : 0 ≤ u t := Real.rpow_nonneg ht.1.le _
    have hpow_lt : (u t) ^ d < δ ^ d := by
      have h1 : (u t) ^ d = t := Real.rpow_inv_natCast_pow ht.1.le hd_ne
      rw [h1]
      exact ht.2
    by_contra hge
    push_neg at hge
    have : δ ^ d ≤ (u t) ^ d := pow_le_pow_left₀ hδ_pos.le hge d
    linarith
  have hG_η_eq : ∀ t ∈ Set.Ioo (0 : ℝ) ε, logPot z q (η t) = (t : ℂ) := by
    intro t ht
    have hu_pos : 0 < u t := Real.rpow_pos_of_pos ht.1 _
    have hu_dist : dist (u t : ℂ) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      exact hu_lt t ht
    obtain ⟨hy_tgt, _, hφ_pow, _, _⟩ := hδ hu_dist
    rw [← hφ_pow, ← hΦ_apply, Φ.right_inv hy_tgt]
    have hpow : (u t) ^ d = t := Real.rpow_inv_natCast_pow ht.1.le hd_ne
    exact_mod_cast hpow
  refine ⟨ε, γ, hε_pos, ?_, ?_⟩
  · intro t ht
    have hu_pos : 0 < u t := Real.rpow_pos_of_pos ht.1 _
    have hu_dist : dist (u t : ℂ) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      exact hu_lt t ht
    obtain ⟨hy_tgt, hη_ball, _, hφ_diff, hφ'_ne⟩ := hδ hu_dist
    have hφ_η : φ (η t) = (u t : ℂ) := Φ.right_inv hy_tgt
    have hη_ne : η t ≠ 0 := by
      intro h0
      rw [h0, hφ0_val] at hφ_η
      exact (Complex.ofReal_ne_zero.mpr hu_pos.ne') hφ_η.symm
    have hγ_avoid : ∀ k : Fin m, γ t ≠ z k := fun k =>
      inv_ne_of_norm_lt hM (hz k) hη_ball hη_ne
    refine ⟨hγ_avoid, ?_⟩
    have hu_deriv : HasDerivAt u ((d : ℝ)⁻¹ * Real.rpow t ((d : ℝ)⁻¹ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have hΦ_symm_deriv : HasDerivAt Φ.symm (deriv φ (η t))⁻¹ (u t : ℂ) :=
      Φ.hasDerivAt_symm hy_tgt hφ'_ne hφ_diff
    let η' : ℂ := (deriv φ (η t))⁻¹ * (((d : ℝ)⁻¹ * Real.rpow t ((d : ℝ)⁻¹ - 1) : ℝ) : ℂ)
    have hη_deriv : HasDerivAt η η' t :=
      hasDerivAt_comp_real hΦ_symm_deriv hu_deriv.ofReal_comp
    have hγ_deriv : HasDerivAt γ (-((η t ^ 2)⁻¹) * η') t :=
      hasDerivAt_comp_real (hasDerivAt_inv hη_ne) hη_deriv
    have hG_comp_deriv : HasDerivAt (fun s => logPot z q (η s)) (logPotDeriv z q (η t) * η') t :=
      hasDerivAt_comp_real (hasStrictDerivAt_logPot z q hM hz hη_ball).hasDerivAt hη_deriv
    have hG_eq_id : (fun s => logPot z q (η s)) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hG_η_eq s hs
    have hG_comp_one : HasDerivAt (fun s => logPot z q (η s)) 1 t :=
      ((hasDerivAt_id t).ofReal_comp).congr_of_eventuallyEq hG_eq_id
    have hG'_η' : logPotDeriv z q (η t) * η' = 1 :=
      hG_comp_deriv.unique hG_comp_one
    have hprod : fieldMerom z q (γ t) * (-((η t ^ 2)⁻¹) * η') = (1 : ℂ) := by
      have hf_eq := fieldMerom_inv_eq_of_sum_zero z q hQ hM hz hη_ball hη_ne
      dsimp only [γ]
      rw [hf_eq]
      have hη2 : η t ^ 2 ≠ 0 := pow_ne_zero 2 hη_ne
      calc (-(η t ^ 2) * logPotDeriv z q (η t)) * (-((η t ^ 2)⁻¹) * η')
          = ((η t ^ 2) * (η t ^ 2)⁻¹) * (logPotDeriv z q (η t) * η') := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hη2, hG'_η']
        _ = 1 := one_mul 1
    exact exists_pos_smul_electricField hγ_deriv hγ_avoid zero_lt_one (by simpa using hprod)
  · intro R
    set ρ₀ : ℝ := (max R 1)⁻¹
    have hρ₀_pos : 0 < ρ₀ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
    have hev_small : ∀ᶠ y in 𝓝 (0 : ℂ), ‖Φ.symm y‖ < ρ₀ := by
      have hopen : IsOpen {ζ : ℂ | ‖ζ‖ < ρ₀} := isOpen_lt continuous_norm continuous_const
      exact hsymm_cont.preimage_mem_nhds (hopen.mem_nhds (by simp [hΦ_symm0, hρ₀_pos]))
    rcases Metric.eventually_nhds_iff.mp hev_small with ⟨ρ, hρ_pos, hρ⟩
    set r₀ : ℝ := min (δ / 2) (ρ / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (half_pos hρ_pos)
    have hr₀_lt_δ : r₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hr₀_lt_ρ : r₀ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
    set t₀ : ℝ := r₀ ^ d
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := by
      refine ⟨pow_pos hr₀_pos d, ?_⟩
      exact pow_lt_pow_left₀ hr₀_lt_δ hr₀_pos.le hd_ne
    have hu_t₀ : u t₀ = r₀ := by
      dsimp only [u, t₀]
      exact Real.pow_rpow_inv_natCast hr₀_pos.le hd_ne
    have hu_dist_δ : dist (u t₀ : ℂ) 0 < δ := by
      rw [hu_t₀, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact hr₀_lt_δ
    have hu_dist_ρ : dist (u t₀ : ℂ) 0 < ρ := by
      rw [hu_t₀, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact hr₀_lt_ρ
    have hη_lt : ‖η t₀‖ < ρ₀ := hρ hu_dist_ρ
    obtain ⟨hy_tgt, _, _, _, _⟩ := hδ hu_dist_δ
    have hη_ne : η t₀ ≠ 0 := by
      intro h0
      have hφ_η : φ (η t₀) = (u t₀ : ℂ) := Φ.right_inv hy_tgt
      rw [h0, hφ0_val, hu_t₀] at hφ_η
      exact (Complex.ofReal_ne_zero.mpr hr₀_pos.ne') hφ_η.symm
    refine ⟨t₀, ht₀_mem, ?_⟩
    have hγ_norm : max R 1 < ‖γ t₀‖ := by
      dsimp only [γ]
      rw [norm_inv]
      have hmax_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      exact (lt_inv_comm₀ hmax_pos (norm_pos_iff.mpr hη_ne)).mpr hη_lt
    exact lt_of_le_of_lt (le_max_left R 1) hγ_norm

end OMA.P_mo_222768

theorem OMA.solution : type_of% @OMA.S_mo_222768.main := by
  intro m hm z q hz_inj hq_ne
  by_cases hQ : ∑ k : Fin m, q k = 0
  · exact OMA.P_mo_222768.hasUnboundedFieldLine_of_sum_zero hm z q hz_inj hq_ne hQ
  · exact OMA.P_mo_222768.hasUnboundedFieldLine_of_sum_ne_zero z q hQ
