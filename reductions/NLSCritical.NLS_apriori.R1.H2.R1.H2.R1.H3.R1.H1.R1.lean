import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H1.R1` of the simultaneous
continuous-scale tightness step `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H1` for the 3D
energy-critical defocusing NLS.
Credit: @ssydyc2
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H1_R1

open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal BigOperators RealInnerProductSpace

/-- Simultaneous continuous-scale tightness with arbitrarily large `L^{10}` norm on `[a, b]`. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    (∀ ε > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ E + ε ∧ M < NLSCritical.L10_local l s.u) →
    (∀ η > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
      ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + ε →
        ∀ t ∈ Set.Icc (-l) l,
          B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
          B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
          ∃ x : R3, ∃ N : ℝ, 0 < N ∧
            (∫ y in {y | R / N ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
    ∃ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) ∧
      ∀ η₀ > 0, ∀ M : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, 0 < N t) ∧
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
          (∀ t ∈ Set.Icc a b, NLSCritical.energy (s.u t) ≤ (6 / 5) * E) ∧
          M ≤ ∫ t in Set.Icc a b, ∫ y, ‖s.u t y‖ ^ 10 ∧
          ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)

/-- Quartic `L^{10}_t L^{30/13}_x` gradient Strichartz bound for `u(τ) - U(τ - t₀) u(t₀)`. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  ∃ δ₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ t₀ T : ℝ, -l ≤ t₀ → t₀ < T → T ≤ l →
      (∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10 ≤ δ₁) →
      ∀ j : Fin 3,
        ∫⁻ τ in Set.Icc t₀ T,
          (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun x => s.u τ x - U (τ - t₀) (s.u t₀) x) y
            (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) ≤
        ENNReal.ofReal (C₁ * (NLSCritical.energy (s.u t₀)) ^ 5 *
          (∫ τ in Set.Icc t₀ T, ∫ y, ‖s.u τ y‖ ^ 10) ^ 4)

/-- Compactly supported 3D `W^{1,30/13} ↪ L^{10}` Sobolev inequality and free `L^{10}` Strichartz
bound for Schwartz initial data. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  (∀ f : R3 → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
    ∫ x, ‖f x‖ ^ 10 ≤ (20 / 3 : ℝ) ^ 10 *
      (∑ j : Fin 3, (∫ x, ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ^ 10) ∧
  (∃ C_S > (0 : ℝ), ∀ ψ : SchwartzMap R3 ℂ,
    (∀ τ : ℝ, Integrable (fun x => ‖U τ ψ x‖ ^ 2) volume) ∧
    Integrable (fun τ : ℝ => ∫ x, ‖U τ ψ x‖ ^ 10) volume ∧
    ∫ τ : ℝ, ∫ x, ‖U τ ψ x‖ ^ 10 ≤
      C_S * (∑ j : Fin 3, ∫ x, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2) ^ 5)

lemma norm_add_pow10_le (z w : ℂ) : ‖z + w‖ ^ 10 ≤ 2 ^ 10 * ‖z‖ ^ 10 + 2 ^ 10 * ‖w‖ ^ 10 := by
  have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
  have h2 : ‖z + w‖ ^ 10 ≤ (‖z‖ + ‖w‖) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) h1 10
  have h3 : (‖z‖ + ‖w‖) ^ 10 ≤ 2 ^ 10 * ‖z‖ ^ 10 + 2 ^ 10 * ‖w‖ ^ 10 := by
    rcases le_total ‖z‖ ‖w‖ with hle | hle
    · have h4 : (‖z‖ + ‖w‖) ^ 10 ≤ (2 * ‖w‖) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
      have h5 : (2 * ‖w‖) ^ 10 = 2 ^ 10 * ‖w‖ ^ 10 := by ring
      nlinarith [pow_nonneg (norm_nonneg z) 10, pow_nonneg (norm_nonneg w) 10]
    · have h4 : (‖z‖ + ‖w‖) ^ 10 ≤ (2 * ‖z‖) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
      have h5 : (2 * ‖z‖) ^ 10 = 2 ^ 10 * ‖z‖ ^ 10 := by ring
      nlinarith [pow_nonneg (norm_nonneg z) 10, pow_nonneg (norm_nonneg w) 10]
  linarith

lemma exists_cutoff_family :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 < R →
      ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ R → χ x = 1) ∧
        (∀ j : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.single j 1)| ≤ M / R) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, by norm_num⟩
  have hb_cd : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin 3) → ℝ) := b.contDiff (n := 1)
  have hb_cs : HasCompactSupport (b : EuclideanSpace ℝ (Fin 3) → ℝ) := b.hasCompactSupport
  have hfd_cont : Continuous (fun x => ‖fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) x‖) :=
    (hb_cd.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hb_cs.isCompact.exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR => ?_⟩
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => b (R⁻¹ • x)
  refine ⟨χ, hb_cd.comp (contDiff_id.const_smul R⁻¹), ?_, fun x => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * R)) ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have h0 : χ x = 0 := b.zero_of_le_dist (by
      simp only [b, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, le_inv_mul_iff₀ hR]
      linarith)
    exact hx h0
  · intro x hx
    apply b.one_of_mem_closedBall
    simp only [b, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
    exact hx
  · intro j x
    have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => R⁻¹ • y)
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hcomp := (hb_cd.differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x hsc
    have hfeq : fderiv ℝ χ x (EuclideanSpace.single j 1) =
        R⁻¹ * fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x) (EuclideanSpace.single j 1) := by
      change fderiv ℝ ((b : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ fun y => R⁻¹ • y) x _ = _
      rw [hcomp.fderiv]; simp [smul_eq_mul]
    rw [hfeq, abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hR.le
    have h1 : |fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x) (EuclideanSpace.single j 1)| ≤
        ‖fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x)‖ := by
      calc |fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x) (EuclideanSpace.single j 1)|
          = ‖fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x) (EuclideanSpace.single j 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x)‖ * ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R⁻¹ • x)‖ := by simp
    refine h1.trans ?_
    by_cases hm : R⁻¹ • x ∈ tsupport (b : EuclideanSpace ℝ (Fin 3) → ℝ)
    · have hb1 := hC (R⁻¹ • x) hm
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb1
      exact hb1.trans (le_max_left _ _)
    · have hev : (b : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hm] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) (R⁻¹ • x)).fderiv, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)

lemma sobolev_3d_L10_v
    (hsob_c : ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, ‖f x‖ ^ 10 ≤ (20 / 3 : ℝ) ^ 10 *
        (∑ j : Fin 3, (∫ x, ‖fderiv ℝ f x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ^ 10)
    (v : EuclideanSpace ℝ (Fin 3) → ℂ) (hv_cd : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M)
    (hv_L2 : Integrable (fun x => ‖v x‖ ^ 2) volume) :
    ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 10) ≤
      ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
        (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) := by
  by_cases htop : ∃ j : Fin 3, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) = ⊤
  · obtain ⟨j, hj⟩ := htop
    have hsum_top : ∑ k : Fin 3,
        (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single k 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) = ⊤ := by
      rw [eq_top_iff]
      have hle := Finset.single_le_sum (f := fun k : Fin 3 =>
        (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single k 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ j)
      rw [hj, ENNReal.top_rpow_of_pos (by norm_num)] at hle
      exact hle
    rw [hsum_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  push Not at htop
  have hfin : ∀ j : Fin 3, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) < ⊤ :=
    fun j => lt_top_iff_ne_top.mpr (htop j)
  obtain ⟨M_v, hMv_nn, hMv⟩ := hv_bdd
  obtain ⟨M_c, hMc_pos, hMc⟩ := exists_cutoff_family
  have hv_p : Integrable (fun x => ‖v x‖ ^ (30 / 13 : ℝ)) volume := by
    refine (hv_L2.const_mul (M_v ^ (4 / 13 : ℝ))).mono'
      (hv_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    by_cases h0 : ‖v x‖ = 0
    · rw [h0, Real.zero_rpow (by norm_num)]; positivity
    · have hpos : 0 < ‖v x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : ‖v x‖ ^ (30 / 13 : ℝ) = ‖v x‖ ^ (4 / 13 : ℝ) * ‖v x‖ ^ 2 := by
        rw [← rpow_natCast ‖v x‖ 2, ← rpow_add hpos]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (hMv x) (by norm_num)) (sq_nonneg _)
  set V : ℝ := (∫ x, ‖v x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)
  have hV_nn : 0 ≤ V := rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRn_pos : ∀ n : ℕ, 0 < Rn n := fun n => by dsimp only [Rn]; positivity
  let χn : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n => (hMc (Rn n) (hRn_pos n)).choose
  have hχn : ∀ n : ℕ, ContDiff ℝ 1 (χn n) ∧ HasCompactSupport (χn n) ∧
      (∀ x, 0 ≤ χn n x ∧ χn n x ≤ 1) ∧ (∀ x, ‖x‖ ≤ Rn n → χn n x = 1) ∧
      (∀ j : Fin 3, ∀ x, |fderiv ℝ (χn n) x (EuclideanSpace.single j 1)| ≤ M_c / Rn n) :=
    fun n => (hMc (Rn n) (hRn_pos n)).choose_spec
  let vn : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun n x => ((χn n x : ℝ) : ℂ) * v x
  have hvn_cd : ∀ n : ℕ, ContDiff ℝ 1 (vn n) := fun n =>
    (Complex.ofRealCLM.contDiff.comp (hχn n).1).mul hv_cd
  have hvn_cs : ∀ n : ℕ, HasCompactSupport (vn n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact (hχn n).2.1.isCompact fun x hx => ?_
    by_contra hnot
    have h0 : χn n x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [vn, h0] at hx
  have hvn_fderiv : ∀ n : ℕ, ∀ j : Fin 3, ∀ x,
      ‖fderiv ℝ (vn n) x (EuclideanSpace.single j 1)‖ ≤
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ + (M_c / Rn n) * ‖v x‖ := by
    intro n j x
    have hd_c : DifferentiableAt ℝ (χn n) x := ((hχn n).1.differentiable one_ne_zero) x
    have hd_v : DifferentiableAt ℝ v x := (hv_cd.differentiable one_ne_zero) x
    have hprod := (Complex.ofRealCLM.hasFDerivAt.comp x hd_c.hasFDerivAt).mul hd_v.hasFDerivAt
    have hfeq : fderiv ℝ (vn n) x (EuclideanSpace.single j 1) =
        ((χn n x : ℝ) : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          ((fderiv ℝ (χn n) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * v x := by
      change fderiv ℝ ((Complex.ofRealCLM ∘ χn n) * v) x _ = _
      rw [hprod.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply]
      ring
    rw [hfeq]
    have h1 := norm_add_le (((χn n x : ℝ) : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1))
      (((fderiv ℝ (χn n) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * v x)
    have h2 : ‖((χn n x : ℝ) : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤
        ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hχn n).2.2.1 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχn n).2.2.1 x).2
    have h3 : ‖((fderiv ℝ (χn n) x (EuclideanSpace.single j 1) : ℝ) : ℂ) * v x‖ ≤ (M_c / Rn n) * ‖v x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hχn n).2.2.2.2 j x) (norm_nonneg _)
    linarith
  let D : Fin 3 → ℝ := fun j =>
    ((∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))).toReal) ^ (13 / 30 : ℝ)
  have hD_nn : ∀ j, 0 ≤ D j := fun j => rpow_nonneg ENNReal.toReal_nonneg _
  have hvn_bound : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal (‖vn n x‖ ^ 10) ≤
        ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10) := by
    intro n
    have hsob := hsob_c (vn n) (hvn_cd n) (hvn_cs n)
    have hvn_int10 : Integrable (fun x => ‖vn n x‖ ^ 10) volume := by
      have hcs : HasCompactSupport (fun x => ‖vn n x‖ ^ 10) := by
        refine HasCompactSupport.of_support_subset_isCompact (hvn_cs n).isCompact fun x hx => ?_
        by_contra hnot; simp [image_eq_zero_of_notMem_tsupport hnot] at hx
      exact ((hvn_cd n).continuous.norm.pow 10).integrable_of_hasCompactSupport hcs
    rw [← ofReal_integral_eq_lintegral_ofReal hvn_int10 (Eventually.of_forall fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal (hsob.trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
      rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _) ?_ 10) (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    have hdj_int : Integrable (fun x => ‖fderiv ℝ (vn n) x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) volume := by
      have hcs : HasCompactSupport (fun x => ‖fderiv ℝ (vn n) x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (hvn_cs n).isCompact fun x hx => ?_
        by_contra hnot
        have hev : vn n =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport (vn n)).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : fderiv ℝ (vn n) x (EuclideanSpace.single j 1) = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]; rfl
        simp only [Function.mem_support, h0, norm_zero] at hx
        exact hx (Real.zero_rpow (by norm_num))
      exact (((((hvn_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).norm).rpow_const
        fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport hcs
    have henn : ENNReal.ofReal ((∫ x, ‖fderiv ℝ (vn n) x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ≤
        ENNReal.ofReal (D j + (M_c / Rn n) * V) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) (by norm_num),
        ofReal_integral_eq_lintegral_ofReal hdj_int (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
      have hpt : ∀ x, ENNReal.ofReal (‖fderiv ℝ (vn n) x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ≤
          (ENNReal.ofReal ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ + ENNReal.ofReal ((M_c / Rn n) * ‖v x‖)) ^ (30 / 13 : ℝ) := fun x => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hvn_fderiv n j x)) (by norm_num)
      have hm1 : AEMeasurable (fun x => ENNReal.ofReal ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖) volume :=
        (((hv_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.measurable.ennreal_ofReal).aemeasurable
      have hm2 : AEMeasurable (fun x => ENNReal.ofReal ((M_c / Rn n) * ‖v x‖)) volume :=
        ((continuous_const.mul hv_cd.continuous.norm).measurable.ennreal_ofReal).aemeasurable
      have hmink := ENNReal.lintegral_Lp_add_le hm1 hm2 (by norm_num : (1 : ℝ) ≤ 30 / 13)
      rw [show (1 : ℝ) / (30 / 13) = 13 / 30 by norm_num] at hmink
      refine (ENNReal.rpow_le_rpow (lintegral_mono hpt) (by norm_num)).trans (hmink.trans ?_)
      have h1 : (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) =
          ENNReal.ofReal (D j) := by
        have hcongr : ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ) =
            ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ)) :=
          lintegral_congr fun x => (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)).symm.symm
        rw [hcongr, ← ENNReal.ofReal_toReal (hfin j).ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
      have h2 : (∫⁻ x, ENNReal.ofReal ((M_c / Rn n) * ‖v x‖) ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) =
          ENNReal.ofReal ((M_c / Rn n) * V) := by
        have hcongr : ∫⁻ x, ENNReal.ofReal ((M_c / Rn n) * ‖v x‖) ^ (30 / 13 : ℝ) =
            ENNReal.ofReal ((M_c / Rn n) ^ (30 / 13 : ℝ)) * ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ (30 / 13 : ℝ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hv_p (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          mul_rpow (by positivity) (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _),
          ← rpow_mul (by positivity), show (30 / 13 : ℝ) * (13 / 30) = 1 by norm_num, rpow_one]
      rw [h1, h2, ENNReal.ofReal_add (hD_nn j) (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
  have hfatou : ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 10) ≤
      atTop.liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (‖vn n x‖ ^ 10)) := by
    have hpt : ∀ x, ENNReal.ofReal (‖v x‖ ^ 10) = atTop.liminf (fun n : ℕ => ENNReal.ofReal (‖vn n x‖ ^ 10)) := fun x => by
      have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖vn n x‖ ^ 10) = ENNReal.ofReal (‖v x‖ ^ 10) := by
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hle : ‖x‖ ≤ Rn n := by
          have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp only [Rn]; linarith
        simp only [vn, (hχn n).2.2.2.1 x hle, Complex.ofReal_one, one_mul]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq.symm
    simp_rw [hpt]
    exact lintegral_liminf_le fun n => ((hvn_cd n).continuous.norm.pow 10).measurable.ennreal_ofReal
  have hrhs_lim : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10))
      atTop (𝓝 (ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun n : ℕ => M_c / Rn n * V) atTop (𝓝 0) := by
      have hmul := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M_c).mul_const V
      rw [mul_zero, zero_mul] at hmul
      exact hmul.congr fun n => by dsimp only [Rn]; ring
    have hsum : Tendsto (fun n : ℕ => ∑ j : Fin 3, (D j + (M_c / Rn n) * V)) atTop (𝓝 (∑ j : Fin 3, D j)) := by
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      simpa only [add_zero] using tendsto_const_nhds.add h1
    exact (hsum.pow 10).const_mul _
  have hle_sum : ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 10) ≤
      ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10) := by
    calc ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 10)
        ≤ atTop.liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (‖vn n x‖ ^ 10)) := hfatou
      _ ≤ atTop.liminf (fun n : ℕ => ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10)) :=
          Filter.liminf_le_liminf (Eventually.of_forall hvn_bound)
      _ = ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10) := hrhs_lim.liminf_eq
  have hsum10 : (∑ j : Fin 3, D j) ^ 10 ≤ 3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := by
    set m : ℝ := max (D 0) (max (D 1) (D 2))
    have hm_nn : 0 ≤ m := (hD_nn 0).trans (le_max_left _ _)
    have hsum_le : ∑ j : Fin 3, D j ≤ 3 * m := by
      rw [Fin.sum_univ_three]
      linarith [le_max_left (D 0) (max (D 1) (D 2)),
        (le_max_left (D 1) (D 2)).trans (le_max_right (D 0) _),
        (le_max_right (D 1) (D 2)).trans (le_max_right (D 0) _)]
    have hm10_le : m ^ 10 ≤ ∑ j : Fin 3, (D j) ^ 10 := by
      rw [Fin.sum_univ_three]; dsimp only [m]
      have h0 : 0 ≤ D 0 ^ 10 := pow_nonneg (hD_nn 0) 10
      have h1 : 0 ≤ D 1 ^ 10 := pow_nonneg (hD_nn 1) 10
      have h2 : 0 ≤ D 2 ^ 10 := pow_nonneg (hD_nn 2) 10
      rcases le_total (D 1) (D 2) with h12 | h21
      · rw [max_eq_right h12]
        rcases le_total (D 0) (D 2) with h02 | h20
        · rw [max_eq_right h02]; linarith
        · rw [max_eq_left h20]; linarith
      · rw [max_eq_left h21]
        rcases le_total (D 0) (D 1) with h01 | h10
        · rw [max_eq_right h01]; linarith
        · rw [max_eq_left h10]; linarith
    calc (∑ j : Fin 3, D j) ^ 10 ≤ (3 * m) ^ 10 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hD_nn j) hsum_le 10
      _ = 3 ^ 10 * m ^ 10 := by ring
      _ ≤ 3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := mul_le_mul_of_nonneg_left hm10_le (by positivity)
  refine hle_sum.trans ((ENNReal.ofReal_le_ofReal (by
    calc (20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10
        ≤ (20 / 3 : ℝ) ^ 10 * (3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10) := mul_le_mul_of_nonneg_left hsum10 (by positivity)
      _ = 20 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := by ring)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg (hD_nn j) 10]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [D]
  rw [← rpow_natCast (_ ^ (13 / 30 : ℝ)) 10, ← rpow_mul ENNReal.toReal_nonneg,
    show (13 / 30 : ℝ) * (10 : ℕ) = 13 / 3 by norm_num,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal (hfin j).ne]

lemma U_schwartz_basic (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    (∀ τ : ℝ, ContDiff ℝ 1 (U τ ψ)) ∧
    Continuous (Function.uncurry (fun τ x => U τ ψ x)) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ τ x, ‖U τ ψ x‖ ≤ B) := by
  intro R3 U
  let Fψ : SchwartzMap R3 ℂ := FourierTransform.fourier ψ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = Fψ ξ := fun _ => rfl
  have hU_eq : ∀ τ x, U τ ψ x = ∫ ξ : R3,
      Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) := by
    intro τ x
    dsimp only [U]
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hF_eq]
  have hnorm_e1 : ∀ a : ℝ, ‖Complex.exp ((a : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hU_cd : ∀ τ : ℝ, ContDiff ℝ 1 (U τ ψ) := fun τ => by
    have h1 := VectorFourier.contDiff_fourierIntegral (V := R3) (W := R3) (E := ℂ) (N := 1)
      (μ := volume) (-innerSL ℝ)
      (f := fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) (fun n _ => by
        refine (Fψ.integrable_pow_mul volume n).congr (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [norm_mul, hnorm_e1, one_mul])
    have heq : VectorFourier.fourierIntegral Real.fourierChar volume (-innerSL ℝ).toLinearMap₁₂
        (fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) = U τ ψ := by
      ext x; rw [hU_eq τ x]; unfold VectorFourier.fourierIntegral
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [Fψ, Circle.smul_def, Real.fourierChar_apply]
    rwa [heq] at h1
  have hU_cont : Continuous (Function.uncurry (fun τ x => U τ ψ x)) := by
    have hfun : Function.uncurry (fun τ x => U τ ψ x) = fun p : ℝ × R3 =>
        ∫ ξ : R3, Complex.exp (((2 * Real.pi * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((-(4 * Real.pi ^ 2 * p.1 * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) := by
      ext ⟨τ, x⟩; exact hU_eq τ x
    rw [hfun]
    refine continuous_of_dominated (bound := fun ξ => ‖Fψ ξ‖) ?_ ?_ Fψ.integrable.norm ?_
    · intro p
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fψ.continuous)).aestronglyMeasurable
    · intro p; refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_mul, hnorm_e1, hnorm_e1, one_mul, one_mul]
    · refine Eventually.of_forall fun ξ => ?_
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_snd))).mul continuous_const)).mul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)).mul continuous_const)
  have hU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ x, ‖U τ ψ x‖ ≤ B := by
    refine ⟨∫ ξ : R3, ‖Fψ ξ‖, integral_nonneg fun _ => norm_nonneg _, fun τ x => ?_⟩
    rw [hU_eq τ x]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ Fψ.integrable.norm fun ξ => ?_)
    · refine Fψ.integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fψ.continuous)).norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, hnorm_e1, hnorm_e1, one_mul, one_mul]
    · rw [norm_mul, norm_mul, hnorm_e1, hnorm_e1, one_mul, one_mul]
  exact ⟨hU_cd, hU_cont, hU_bdd⟩

lemma U_schwartz_D1 (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (j : Fin 3) :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ∃ D1 : ℝ → R3 → ℂ, Continuous (Function.uncurry D1) ∧
      ∀ τ x, fderiv ℝ (U τ ψ) x (EuclideanSpace.single j 1) = D1 τ x := by
  intro R3 U
  have hU_cd : ∀ τ : ℝ, ContDiff ℝ 1 (U τ ψ) := (U_schwartz_basic ψ).1
  let Fψ : SchwartzMap R3 ℂ := FourierTransform.fourier ψ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = Fψ ξ := fun _ => rfl
  have hU_eq : ∀ τ x, U τ ψ x = ∫ ξ : R3,
      Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) := by
    intro τ x; dsimp only [U]; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hF_eq]
  have hnorm_e1 : ∀ a : ℝ, ‖Complex.exp ((a : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  let D1 : ℝ → R3 → ℂ := fun τ x => ∫ ξ : R3,
    Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
      ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ))
  have hD1_cont : Continuous (Function.uncurry D1) := by
    have hdom : Integrable (fun ξ : R3 => (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖Fψ ξ‖)) volume :=
      (Fψ.integrable_pow_mul volume 1).const_mul (2 * Real.pi)
    refine continuous_of_dominated (bound := fun ξ => (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖Fψ ξ‖)) ?_ ?_ hdom ?_
    · intro p
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
        (((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const).mul
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fψ.continuous))).aestronglyMeasurable
    · intro p; refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_e1, hnorm_e1, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), one_mul, mul_one, one_mul, pow_one]
      have hcoord : |ξ j| ≤ ‖ξ‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have : 2 * Real.pi * |ξ j| * ‖Fψ ξ‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖Fψ ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord (by positivity)) (norm_nonneg _)
      linarith
    · refine Eventually.of_forall fun ξ => ?_
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_snd))).mul continuous_const)).mul
        (continuous_const.mul ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)).mul continuous_const))
  refine ⟨D1, hD1_cont, fun τ x => ?_⟩
  have hline : HasDerivAt (fun r : ℝ => x + r • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
        ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    rw [one_smul] at h1
    exact h1.const_add x
  have hfd : HasFDerivAt (U τ ψ) (fderiv ℝ (U τ ψ) x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact ((hU_cd τ).differentiable one_ne_zero x).hasFDerivAt
  have hder1 := hfd.comp_hasDerivAt 0 hline
  have hdom : Integrable (fun ξ : R3 => (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖Fψ ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2 * Real.pi)
  have hcont_base : Continuous (fun ξ : R3 =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fψ.continuous
  have hcont_F : ∀ r : ℝ, Continuous (fun ξ : R3 =>
      Complex.exp (((2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ)) := fun r =>
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul hcont_base
  have hcont_F' : Continuous (fun ξ : R3 =>
      Complex.exp (((2 * Real.pi * inner ℝ ξ (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ))) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
      (((Complex.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul
        continuous_const).mul hcont_base)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (F := fun r ξ => Complex.exp (((2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ))
    (F' := fun r ξ => Complex.exp (((2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
      ((((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ)))
    (bound := fun ξ => (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖Fψ ξ‖))
    (Eventually.of_forall fun r => (hcont_F r).aestronglyMeasurable)
    (Fψ.integrable.norm.mono' (hcont_F 0).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_mul, hnorm_e1, hnorm_e1, one_mul, one_mul]))
    hcont_F'.aestronglyMeasurable
    (Eventually.of_forall fun ξ r _ => by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_e1, hnorm_e1, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), one_mul, mul_one, one_mul, pow_one]
      have hcoord : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have : 2 * Real.pi * |ξ j| * ‖Fψ ξ‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖Fψ ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord (by positivity)) (norm_nonneg _)
      linarith)
    hdom
    (Eventually.of_forall fun ξ r _ => by
      have harg : HasDerivAt (fun s : ℝ => ((2 * Real.pi * inner ℝ ξ (x + s • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I) r := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * inner ℝ ξ (x + s • EuclideanSpace.single j (1 : ℝ)))
            (2 * Real.pi * ξ j) r := by
          have heq : (fun s : ℝ => 2 * Real.pi * inner ℝ ξ (x + s • EuclideanSpace.single j (1 : ℝ))) =
              fun s => 2 * Real.pi * inner ℝ ξ x + (2 * Real.pi * ξ j) * s := by
            ext s
            rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
            simp only [starRingEnd_apply, star_trivial]; ring
          rw [heq]
          simpa using ((hasDerivAt_id r).const_mul (2 * Real.pi * ξ j)).const_add (2 * Real.pi * inner ℝ ξ x)
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hlin).mul_const Complex.I
      have h2 := (harg.cexp).mul_const (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ)
      simpa only [mul_assoc] using h2)
  have hder2 : HasDerivAt (fun r : ℝ => U τ ψ (x + r • EuclideanSpace.single j (1 : ℝ))) (D1 τ x) 0 := by
    have hfun : (fun r : ℝ => U τ ψ (x + r • EuclideanSpace.single j (1 : ℝ))) =
        fun r => ∫ ξ : R3, Complex.exp (((2 * Real.pi * inner ℝ ξ (x + r • EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fψ ξ) := by
      ext r; exact hU_eq τ _
    rw [hfun]
    simpa only [zero_smul, add_zero] using hres.2
  exact hder1.unique hder2

lemma deriv_conj_apply (g : ℝ → ℂ) (t : ℝ) :
    deriv (fun τ : ℝ => starRingEnd ℂ (g τ)) t = starRingEnd ℂ (deriv g t) := by
  by_cases hdiff : DifferentiableAt ℝ g t
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun τ : ℝ => starRingEnd ℂ (g τ)) t := by
      intro hd
      have hc := Complex.conjCLE.differentiableAt.comp t hd
      have hfun : (Complex.conjCLE ∘ fun τ : ℝ => starRingEnd ℂ (g τ)) = g := by ext τ; simp
      exact hdiff (hfun ▸ hc)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff, map_zero]

lemma deriv_time_rev (g : ℝ → ℂ) (t : ℝ) :
    deriv (fun τ : ℝ => starRingEnd ℂ (g (-τ))) t = -starRingEnd ℂ (deriv g (-t)) := by
  by_cases hdiff : DifferentiableAt ℝ g (-t)
  · have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) t := hasDerivAt_neg t
    have h1 : HasDerivAt (fun τ => g (-τ)) (-deriv g (-t)) t := by
      simpa only [Function.comp_def, neg_one_smul] using hdiff.hasDerivAt.scomp t hneg
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    change deriv (Complex.conjCLE ∘ fun τ => g (-τ)) t = _
    rw [h2.deriv, map_neg]; rfl
  · have hndiff : ¬ DifferentiableAt ℝ (fun τ : ℝ => starRingEnd ℂ (g (-τ))) t := by
      intro hd
      have hd1 : DifferentiableAt ℝ (fun τ : ℝ => g (-τ)) t := by
        have hcomp := Complex.conjCLE.differentiableAt.comp t hd
        have hfun : (Complex.conjCLE ∘ fun τ : ℝ => starRingEnd ℂ (g (-τ))) = fun τ => g (-τ) := by ext τ; simp
        rwa [hfun] at hcomp
      have hd2 : DifferentiableAt ℝ (fun τ : ℝ => g (-τ)) (-(-t)) := by rwa [neg_neg]
      have hcomp := hd2.comp (-t) (hasDerivAt_neg (-t)).differentiableAt
      have hfun : ((fun τ : ℝ => g (-τ)) ∘ fun s : ℝ => -s) = g := by ext s; simp
      exact hdiff (hfun ▸ hcomp)
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff, map_zero, neg_zero]

lemma revSolution_exists {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l) :
    ∃ s' : NLSCritical.LocalSchwartzSolution l, ∀ t x, s'.u t x = starRingEnd ℂ (s.u (-t) x) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let rU : ℝ → R3 → ℂ := fun t x => starRingEnd ℂ (s.u (-t) x)
  have hmap : ∀ t ∈ Icc (-l) l, -t ∈ Icc (-l) l := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry rU) (Icc (-l) l ×ˢ univ) := by
    let φ : ℝ × R3 → ℝ × R3 := fun p => (-p.1, p.2)
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := contDiff_fst.neg.prodMk contDiff_snd
    have hm : MapsTo φ (Icc (-l) l ×ˢ univ) (Icc (-l) l ×ˢ univ) := fun p hp => ⟨hmap p.1 hp.1, mem_univ _⟩
    exact Complex.conjCLE.contDiff.comp_contDiffOn (s.smooth.comp hφ.contDiffOn hm)
  have hschwartz : ∀ t ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, rU t = f := by
    intro t ht; obtain ⟨ψ, hψ⟩ := s.schwartz (-t) (hmap t ht)
    let sc : SchwartzMap R3 ℂ :=
      { toFun := fun x => starRingEnd ℂ (ψ x)
        smooth' := Complex.conjCLE.contDiff.comp ψ.smooth'
        decay' := fun k n => by
          obtain ⟨C, hC⟩ := ψ.decay' k n
          refine ⟨C, fun x => ?_⟩
          have hnorm : ‖iteratedFDeriv ℝ n (fun y => starRingEnd ℂ (ψ y)) x‖ ≤
              ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := by
            have hcomp := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
              ((ψ.smooth n).contDiffAt (x := x)) (i := n) le_rfl
            change ‖iteratedFDeriv ℝ n ((Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ ψ) x‖ ≤ _
            rw [hcomp]
            have h1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
              Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ n (ψ : R3 → ℂ) x)
            have h2 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
              apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro z; simp
            calc ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (ψ : R3 → ℂ) x)‖
                ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := h1
              _ ≤ 1 * ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
              _ = ‖iteratedFDeriv ℝ n (ψ : R3 → ℂ) x‖ := one_mul _
          exact le_trans (mul_le_mul_of_nonneg_left hnorm (by positivity)) (hC x) }
    refine ⟨sc, ?_⟩; ext x; change starRingEnd ℂ (s.u (-t) x) = starRingEnd ℂ (ψ x); rw [hψ]
  have hL10_loc : IntegrableOn (fun t => ∫ x : R3, ‖rU t x‖ ^ 10) (Icc (-l) l) volume := by
    have hfun : (fun t => ∫ x : R3, ‖rU t x‖ ^ 10) = fun t => ∫ x : R3, ‖s.u (-t) x‖ ^ 10 := by
      ext t; congr 1; ext x; simp [rU]
    rw [hfun, ← integrable_indicator_iff measurableSet_Icc]
    have h1 := ((integrable_indicator_iff measurableSet_Icc).mpr s.L10_loc).comp_neg
    refine h1.congr (Eventually.of_forall fun t => ?_); dsimp only
    by_cases ht : t ∈ Icc (-l) l
    · rw [indicator_of_mem ht, indicator_of_mem (hmap t ht)]
    · have hnt : -t ∉ Icc (-l) l := fun h => ht (by simpa using hmap (-t) h)
      rw [indicator_of_notMem ht, indicator_of_notMem hnt]
  have hC0H1 : ∃ v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ),
      ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (rU t) x = v' t x := by
    obtain ⟨v, hv⟩ := s.C0H1
    let conjCLM : (R3 →L[ℝ] ℂ) →L[ℝ] (R3 →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ R3 ℂ ℂ Complex.conjCLE.toContinuousLinearMap
    let v' : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ) :=
      ⟨fun t => conjCLM.compLp (v (-t)), (conjCLM.compLpL 2 volume).continuous.comp (v.continuous.comp continuous_neg)⟩
    refine ⟨v', fun t ht => ?_⟩
    have hnt : -t ∈ Icc (-l) l := hmap t ht
    obtain ⟨ψ, hψ⟩ := s.schwartz (-t) hnt
    filter_upwards [hv (-t) hnt, conjCLM.coeFn_compLp (v (-t))] with x hx1 hx2
    change fderiv ℝ (rU t) x = (conjCLM.compLp (v (-t)) : R3 → R3 →L[ℝ] ℂ) x
    rw [hx2]
    have hdiff : DifferentiableAt ℝ (s.u (-t)) x := by rw [hψ]; exact ψ.differentiableAt
    have hfd := Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt
    change fderiv ℝ (Complex.conjCLE ∘ s.u (-t)) x = _
    rw [hfd.fderiv, hx1]; rfl
  have hpde : ∀ t ∈ Icc (-l) l, ∀ x : R3,
      Complex.I * deriv (fun τ => rU τ x) t + Laplacian.laplacian (rU t) x = (‖rU t x‖ : ℂ) ^ 4 * rU t x := by
    intro t ht x
    have hnt : -t ∈ Icc (-l) l := hmap t ht
    have hpde0 := s.solution (-t) hnt x
    have hdt : deriv (fun τ => rU τ x) t = -starRingEnd ℂ (deriv (fun τ => s.u τ x) (-t)) :=
      deriv_time_rev (fun τ => s.u τ x) t
    obtain ⟨ψ, hψ⟩ := s.schwartz (-t) hnt
    have hC2_orig : ContDiff ℝ 2 (s.u (-t)) := by rw [hψ]; exact ψ.smooth 2
    have hC2_rev : ContDiff ℝ 2 (rU t) := Complex.conjCLE.contDiff.comp hC2_orig
    have hlap : Laplacian.laplacian (rU t) x = starRingEnd ℂ (Laplacian.laplacian (s.u (-t)) x) := by
      have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (rU t)
        (EuclideanSpace.basisFun (Fin 3) ℝ)) x
      have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (s.u (-t))
        (EuclideanSpace.basisFun (Fin 3) ℝ)) x
      rw [h1, h2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomp := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
        (hC2_orig.contDiffAt (x := x)) (i := 2) le_rfl
      change iteratedFDeriv ℝ 2 ((Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) ∘ s.u (-t)) x _ = _
      rw [hcomp]; rfl
    rw [hdt, hlap]
    have hconj := congr_arg (starRingEnd ℂ) hpde0
    simp only [map_add, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, rU, Complex.norm_conj] at hconj ⊢
    linear_combination hconj
  exact ⟨⟨rU, hsmooth, hschwartz, hL10_loc, hC0H1, hpde⟩, fun _ _ => rfl⟩

lemma U_revU_norm (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ‖U τ (fun z => starRingEnd ℂ (ψ z)) y‖ = ‖U (-τ) (ψ : R3 → ℂ) y‖ := by
  intro R3 U
  have hF_conj : ∀ ξ : R3, FourierTransform.fourier (fun z => starRingEnd ℂ (ψ z)) ξ =
      starRingEnd ℂ (FourierTransform.fourier (ψ : R3 → ℂ) (-ξ)) := by
    intro ξ
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul]
    congr 1
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1; rw [inner_neg_right, neg_neg]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hU_eq : U τ (fun z => starRingEnd ℂ (ψ z)) y = starRingEnd ℂ (U (-τ) (ψ : R3 → ℂ) y) := by
    dsimp only [U]
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj]
    have hchg := integral_neg_eq_self (fun ξ : R3 =>
      starRingEnd ℂ (Real.fourierChar (inner ℝ ξ y) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ))) (volume : Measure R3)
    rw [← hchg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hF_conj ξ]
    simp only [Circle.smul_def, smul_eq_mul, map_mul]
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj, ← Complex.exp_conj]
    congr 1
    · congr 1; rw [inner_neg_left]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    · congr 1; congr 1; rw [norm_neg]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [hU_eq, Complex.norm_conj]


lemma short_forward_bound (h2 : H2) (h3 : H3) (E' : ℝ) (hE : 0 < E') :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ∃ δ₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ t₀ T₁ : ℝ, -l ≤ t₀ → t₀ ≤ T₁ → T₁ ≤ l → NLSCritical.energy (s.u t₀) ≤ E' →
        (∫ τ in Icc (0 : ℝ) (T₁ - t₀), ∫ y, ‖U τ (s.u t₀) y‖ ^ 10 ≤ δ₀) →
          ∫ τ in Icc t₀ T₁, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀ := by
  intro R3 U
  obtain ⟨δ₁, hδ₁_pos, C₁, hC₁_pos, hgrad⟩ := h2
  obtain ⟨hsob_c, ⟨_, _, hfree⟩⟩ := h3
  set K_E : ℝ := 2 ^ 10 * 3 * 20 ^ 10 * C₁ * E' ^ 5
  have hKE_pos : 0 < K_E := by positivity
  set C₀ : ℝ := min δ₁ ((1 / (4 * K_E)) ^ (1 / 3 : ℝ))
  have hC₀_pos : 0 < C₀ := lt_min hδ₁_pos (rpow_pos_of_pos (by positivity) _)
  set δ₀ : ℝ := C₀ / (4 * 2 ^ 10)
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀_pos, C₀, hC₀_pos, fun l hl s t₀ T₁ ht₀_l ht₀T₁ hT₁_l hE_le hU_small => ?_⟩
  have ht₀ : t₀ ∈ Icc (-l) l := ⟨ht₀_l, ht₀T₁.trans hT₁_l⟩
  by_cases heq : t₀ = T₁
  · subst heq
    have : ∫ τ in Icc t₀ t₀, ∫ y : R3, ‖s.u τ y‖ ^ 10 = 0 := by
      rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
    rw [this]; exact hC₀_pos.le
  have ht₀_lt : t₀ < T₁ := lt_of_le_of_ne ht₀T₁ heq
  by_contra hgt; push Not at hgt
  have hcont_seg : ContinuousOn (fun T : ℝ => ∫ τ in Icc t₀ T, ∫ y : R3, ‖s.u τ y‖ ^ 10) (Icc t₀ T₁) := by
    have hI : IntervalIntegrable (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) volume (-l) l :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr s.L10_loc
    have ht₀_u : t₀ ∈ uIcc (-l) l := by rw [uIcc_of_le (by linarith)]; exact ht₀
    have h1 := intervalIntegral.continuousOn_primitive_interval' hI ht₀_u
    rw [uIcc_of_le (by linarith)] at h1
    refine (h1.mono (Icc_subset_Icc ht₀_l hT₁_l)).congr fun T hT => ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.1]
  have hseg0 : ∫ τ in Icc t₀ t₀, ∫ y : R3, ‖s.u τ y‖ ^ 10 = 0 := by
    rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
  obtain ⟨T, hT_icc, hT_eq⟩ := intermediate_value_Icc ht₀_lt.le hcont_seg ⟨by linarith, hgt.le⟩
  dsimp only at hT_eq
  have hT_gt : t₀ < T := by
    refine lt_of_le_of_ne hT_icc.1 ?_
    intro h0; rw [← h0, hseg0] at hT_eq; linarith
  have hT_le_δ₁ : ∫ τ in Icc t₀ T, ∫ y : R3, ‖s.u τ y‖ ^ 10 ≤ δ₁ := hT_eq.le.trans (min_le_left _ _)
  obtain ⟨f₀, hf₀⟩ := s.schwartz t₀ ht₀
  obtain ⟨hU_cd, hU_cont, ⟨B₀, hB₀_nn, hB₀⟩⟩ := U_schwartz_basic f₀
  obtain ⟨hU_L2, hU_int_t, _⟩ := hfree f₀
  have hsub : Icc t₀ T ⊆ Icc (-l) l := Icc_subset_Icc ht₀_l (hT_icc.2.trans hT₁_l)
  -- Measurability of the Sobolev RHS integrand
  have hsum_m : ∀ j : Fin 3, AEMeasurable (fun τ : ℝ =>
      (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (fun y => s.u τ y - U (τ - t₀) (s.u t₀) y) x
        (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ))
      (volume.restrict (Icc t₀ T)) := fun j => by
    obtain ⟨D1, hD1_cont, hD1_eq⟩ := U_schwartz_D1 f₀ j
    have hopen : IsOpen (Ioo t₀ T ×ˢ (univ : Set R3)) := isOpen_Ioo.prod isOpen_univ
    have hu_cd1 : ContDiffOn ℝ 1 (Function.uncurry s.u) (Ioo t₀ T ×ˢ univ) :=
      (s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (Set.prod_mono_left (Ioo_subset_Icc_self.trans hsub))
    have hfd_cont : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (Function.uncurry s.u) p (0, EuclideanSpace.single j 1) -
        D1 (p.1 - t₀) p.2) (Ioo t₀ T ×ˢ univ) := by
      have h1 : ContinuousOn (fderiv ℝ (Function.uncurry s.u)) (Ioo t₀ T ×ˢ univ) :=
        (hu_cd1.continuousOn_fderivWithin hopen.uniqueDiffOn (by simp)).congr fun p hp =>
          (fderivWithin_of_isOpen hopen hp).symm
      have h2 : Continuous (fun p : ℝ × R3 => D1 (p.1 - t₀) p.2) :=
        hD1_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
      exact (h1.clm_apply continuousOn_const).sub h2.continuousOn
    let F : ℝ × R3 → ℝ≥0∞ := (Ioo t₀ T ×ˢ (univ : Set R3)).indicator
      (fun p => ENNReal.ofReal (‖fderiv ℝ (Function.uncurry s.u) p (0, EuclideanSpace.single j 1) -
        D1 (p.1 - t₀) p.2‖ ^ (30 / 13 : ℝ)))
    have hF_m : Measurable F := by
      have hc : ContinuousOn (fun p : ℝ × R3 =>
          ENNReal.ofReal (‖fderiv ℝ (Function.uncurry s.u) p (0, EuclideanSpace.single j 1) -
            D1 (p.1 - t₀) p.2‖ ^ (30 / 13 : ℝ))) (Ioo t₀ T ×ˢ univ) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          ((continuous_norm.comp_continuousOn hfd_cont).rpow_const fun _ _ => Or.inr (by norm_num))
      classical
      refine measurable_of_isOpen fun V hV => ?_
      have hpre : F ⁻¹' V = ((Ioo t₀ T ×ˢ (univ : Set R3)) ∩
          (fun p : ℝ × R3 => ENNReal.ofReal (‖fderiv ℝ (Function.uncurry s.u) p (0, EuclideanSpace.single j 1) -
            D1 (p.1 - t₀) p.2‖ ^ (30 / 13 : ℝ))) ⁻¹' V) ∪
          (if (0 : ℝ≥0∞) ∈ V then (Ioo t₀ T ×ˢ (univ : Set R3))ᶜ else ∅) := by
        ext p; simp only [F, mem_preimage, mem_union, mem_inter_iff]
        by_cases hp : p ∈ Ioo t₀ T ×ˢ (univ : Set R3)
        · rw [indicator_of_mem hp]; split_ifs <;> simp [hp]
        · rw [indicator_of_notMem hp]; split_ifs with h0V <;> simp [hp, h0V]
      rw [hpre]
      refine (hc.isOpen_inter_preimage hopen hV).measurableSet.union ?_
      split_ifs
      · exact hopen.measurableSet.compl
      · exact MeasurableSet.empty
    have hlint_m : Measurable (fun τ : ℝ => (∫⁻ x : R3, F (τ, x)) ^ (13 / 3 : ℝ)) :=
      hF_m.lintegral_prod_right'.pow_const (13 / 3 : ℝ)
    have hae_ioo : ∀ᵐ τ ∂volume.restrict (Icc t₀ T), τ ∈ Ioo t₀ T := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hsub_fin : {τ : ℝ | ¬(τ ∈ Icc t₀ T → τ ∈ Ioo t₀ T)} ⊆ ({t₀, T} : Set ℝ) := fun τ hτ => by
        simp only [mem_ofPred_eq, Classical.not_imp, mem_Icc, mem_Ioo] at hτ
        simp only [mem_insert_iff, mem_singleton_iff]
        by_cases h1 : t₀ < τ
        · right; have h2 : ¬ τ < T := fun hlt => hτ.2 ⟨h1, hlt⟩; linarith [hτ.1.2]
        · left; linarith [hτ.1.1]
      exact measure_mono_null hsub_fin (Set.Finite.measure_zero (Set.toFinite _) volume)
    refine hlint_m.aemeasurable.congr ?_
    filter_upwards [hae_ioo] with τ hτ
    congr 1; refine lintegral_congr fun x => ?_
    dsimp only [F]; rw [indicator_of_mem (show (τ, x) ∈ Ioo t₀ T ×ˢ univ from ⟨hτ, mem_univ x⟩)]
    congr 3
    have hdiff : DifferentiableAt ℝ (Function.uncurry s.u) (τ, x) :=
      (hu_cd1.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hτ, mem_univ x⟩)
    have hcomp : HasFDerivAt (s.u τ) ((fderiv ℝ (Function.uncurry s.u) (τ, x)).comp
        ((0 : R3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ R3))) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_const τ x |>.prodMk (hasFDerivAt_id x))
    have hfd_u : fderiv ℝ (s.u τ) x (EuclideanSpace.single j 1) =
        fderiv ℝ (Function.uncurry s.u) (τ, x) (0, EuclideanSpace.single j 1) := by rw [hcomp.fderiv]; rfl
    have hds : DifferentiableAt ℝ (U (τ - t₀) f₀) x := (hU_cd (τ - t₀)).differentiable one_ne_zero x
    have hfd_v : fderiv ℝ (fun y => s.u τ y - U (τ - t₀) (s.u t₀) y) x (EuclideanSpace.single j 1) =
        fderiv ℝ (s.u τ) x (EuclideanSpace.single j 1) - fderiv ℝ (U (τ - t₀) f₀) x (EuclideanSpace.single j 1) := by
      rw [hf₀]
      have hsub_fd : HasFDerivAt (fun y : R3 => s.u τ y - U (τ - t₀) f₀ y)
          (fderiv ℝ (s.u τ) x - fderiv ℝ (U (τ - t₀) f₀) x) x :=
        hcomp.differentiableAt.hasFDerivAt.sub hds.hasFDerivAt
      rw [hsub_fd.fderiv]; rfl
    rw [hfd_v, hfd_u, hD1_eq]
  -- Bound ∫_{t₀}^T ∫ ‖v‖^10
  have hv_L10 : ∫⁻ τ in Icc t₀ T, ∫⁻ x : R3, ENNReal.ofReal (‖s.u τ x - U (τ - t₀) (s.u t₀) x‖ ^ 10) ≤
      ENNReal.ofReal (3 * 20 ^ 10 * C₁ * E' ^ 5 * C₀ ^ 4) := by
    have hpt_v : ∀ τ ∈ Icc t₀ T, ∫⁻ x : R3, ENNReal.ofReal (‖s.u τ x - U (τ - t₀) (s.u t₀) x‖ ^ 10) ≤
        ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
          (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (fun y => s.u τ y - U (τ - t₀) (s.u t₀) y) x
            (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) := by
      intro τ hτ
      obtain ⟨f, hf⟩ := s.schwartz τ (hsub hτ)
      have hv_cd : ContDiff ℝ 1 (fun y => s.u τ y - U (τ - t₀) (s.u t₀) y) := by
        rw [hf, hf₀]; exact (f.smooth 1).sub (hU_cd (τ - t₀))
      have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, ‖s.u τ x - U (τ - t₀) (s.u t₀) x‖ ≤ M := by
        obtain ⟨C₂, hC₂⟩ := f.decay' 0 0
        refine ⟨max C₂ 0 + B₀, by positivity, fun x => ?_⟩
        rw [hf, hf₀]
        have h1 : ‖(f : R3 → ℂ) x‖ ≤ max C₂ 0 := by
          have hx := hC₂ x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx; exact hx.trans (le_max_left _ _)
        linarith [norm_sub_le ((f : R3 → ℂ) x) (U (τ - t₀) f₀ x), hB₀ (τ - t₀) x]
      have hv_L2 : Integrable (fun x : R3 => ‖s.u τ x - U (τ - t₀) (s.u t₀) x‖ ^ 2) volume := by
        have hu2 : Integrable (fun x : R3 => ‖s.u τ x‖ ^ 2) volume := by
          rw [hf]; exact (f.memLp 2 volume).norm.integrable_sq
        have hs2 : Integrable (fun x : R3 => ‖U (τ - t₀) (s.u t₀) x‖ ^ 2) volume := by
          rw [hf₀]; exact hU_L2 (τ - t₀)
        refine ((hu2.const_mul 2).add (hs2.const_mul 2)).mono'
          (hv_cd.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_sub_le (s.u τ x) (U (τ - t₀) (s.u t₀) x)
        nlinarith [sq_nonneg (‖s.u τ x‖ - ‖U (τ - t₀) (s.u t₀) x‖), norm_nonneg (s.u τ x - U (τ - t₀) (s.u t₀) x)]
      exact sobolev_3d_L10_v hsob_c _ hv_cd hv_bdd hv_L2
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt_v)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun j _ => hsum_m j]
    have hE_nn : 0 ≤ NLSCritical.energy (s.u t₀) :=
      integral_nonneg fun _ => add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    have hsum_le : ∑ j : Fin 3, ∫⁻ τ in Icc t₀ T,
        (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (fun y => s.u τ y - U (τ - t₀) (s.u t₀) y) x
          (EuclideanSpace.single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) ≤
        ∑ _j : Fin 3, ENNReal.ofReal (C₁ * E' ^ 5 * C₀ ^ 4) :=
      Finset.sum_le_sum fun j _ => (hgrad l hl s t₀ T ht₀_l hT_gt (hT_icc.2.trans hT₁_l) hT_le_δ₁ j).trans (ENNReal.ofReal_le_ofReal (by
        rw [hT_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE_nn hE_le 5) hC₁_pos.le) (by positivity)))
    refine (mul_le_mul' le_rfl hsum_le).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Bound ∫_{t₀}^T ∫ ‖U(τ - t₀)(s.u t₀)‖^10 ≤ δ₀
  have hU_seg : ∫⁻ τ in Icc t₀ T, ∫⁻ x : R3, ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) x‖ ^ 10) ≤ ENNReal.ofReal δ₀ := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) t₀
    have hpre : (fun σ => t₀ + σ) ⁻¹' Icc t₀ T = Icc 0 (T - t₀) := by
      ext σ; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have hsh : ∫⁻ τ in Icc t₀ T, ∫⁻ x : R3, ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) x‖ ^ 10) =
        ∫⁻ σ in Icc 0 (T - t₀), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) := by
      rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft t₀)]
      refine lintegral_congr fun σ => lintegral_congr fun x => ?_
      rw [add_sub_cancel_left]
    rw [hsh]
    have hle_ici : ∫⁻ σ in Icc 0 (T - t₀), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) ≤
        ∫⁻ σ in Icc (0 : ℝ) (T₁ - t₀), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) :=
      lintegral_mono_set (Icc_subset_Icc le_rfl (sub_le_sub_right hT_icc.2 t₀))
    have hU_int_x : ∀ σ : ℝ, Integrable (fun x : R3 => ‖U σ (s.u t₀) x‖ ^ 10) volume := fun σ => by
      rw [hf₀]
      refine ((hU_L2 σ).const_mul (B₀ ^ 8)).mono'
        (((hU_cd σ).continuous.norm.pow 10)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖U σ f₀ x‖ ^ 10 = ‖U σ f₀ x‖ ^ 8 * ‖U σ f₀ x‖ ^ 2 := by ring
        _ ≤ B₀ ^ 8 * ‖U σ f₀ x‖ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB₀ σ x) 8) (sq_nonneg _)
    have hU_eq : ∫⁻ σ in Icc (0 : ℝ) (T₁ - t₀), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) =
        ENNReal.ofReal (∫ σ in Icc (0 : ℝ) (T₁ - t₀), ∫ x : R3, ‖U σ (s.u t₀) x‖ ^ 10) := by
      have hint_t : IntegrableOn (fun σ => ∫ x : R3, ‖U σ (s.u t₀) x‖ ^ 10) (Icc (0 : ℝ) (T₁ - t₀)) volume := by
        rw [hf₀]; exact hU_int_t.integrableOn
      rw [ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
      refine lintegral_congr fun σ => (ofReal_integral_eq_lintegral_ofReal (hU_int_x σ) (Eventually.of_forall fun _ => by positivity)).symm
    exact hle_ici.trans (hU_eq.le.trans (ENNReal.ofReal_le_ofReal hU_small))
  -- Combine via (a + b)^10 ≤ 2^10 (a^10 + b^10)
  have hcomb : ENNReal.ofReal C₀ ≤ ENNReal.ofReal (2 ^ 10 * δ₀ + K_E * C₀ ^ 4) := by
    conv_lhs => rw [← hT_eq]
    rw [ofReal_integral_eq_lintegral_ofReal (s.L10_loc.mono_set hsub)
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
    have hlhs : ∫⁻ τ in Icc t₀ T, ENNReal.ofReal (∫ y : R3, ‖s.u τ y‖ ^ 10) =
        ∫⁻ τ in Icc t₀ T, ∫⁻ y : R3, ENNReal.ofReal (‖s.u τ y‖ ^ 10) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
      obtain ⟨f, hf⟩ := s.schwartz τ (hsub hτ)
      have hint : Integrable (fun y : R3 => ‖s.u τ y‖ ^ 10) volume := by
        rw [hf]; exact (f.memLp 10 volume).integrable_norm_pow (by norm_num)
      exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)
    rw [hlhs]
    have hpt : ∀ τ ∈ Icc t₀ T, ∫⁻ y : R3, ENNReal.ofReal (‖s.u τ y‖ ^ 10) ≤
        ENNReal.ofReal (2 ^ 10) * (∫⁻ y : R3, ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) y‖ ^ 10)) +
        ENNReal.ofReal (2 ^ 10) * (∫⁻ y : R3, ENNReal.ofReal (‖s.u τ y - U (τ - t₀) (s.u t₀) y‖ ^ 10)) := by
      intro τ _
      have h1 : ∀ y : R3, ENNReal.ofReal (‖s.u τ y‖ ^ 10) ≤
          ENNReal.ofReal (2 ^ 10) * ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) y‖ ^ 10) +
          ENNReal.ofReal (2 ^ 10) * ENNReal.ofReal (‖s.u τ y - U (τ - t₀) (s.u t₀) y‖ ^ 10) := fun y => by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have heq' : s.u τ y = U (τ - t₀) (s.u t₀) y + (s.u τ y - U (τ - t₀) (s.u t₀) y) := by ring
        conv_lhs => rw [heq']
        exact norm_add_pow10_le _ _
      refine (lintegral_mono h1).trans ?_
      have hm1 : Measurable (fun y : R3 => ENNReal.ofReal (2 ^ 10) * ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) y‖ ^ 10)) := by
        rw [hf₀]; exact measurable_const.mul ((hU_cd (τ - t₀)).continuous.norm.pow 10).measurable.ennreal_ofReal
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmU : Measurable (fun τ : ℝ => ENNReal.ofReal (2 ^ 10) * ∫⁻ y : R3, ENNReal.ofReal (‖U (τ - t₀) (s.u t₀) y‖ ^ 10)) := by
      rw [hf₀]
      have hc : Continuous (fun p : ℝ × R3 => ENNReal.ofReal (‖U (p.1 - t₀) f₀ p.2‖ ^ 10)) :=
        ENNReal.continuous_ofReal.comp
          (((hU_cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm).pow 10)
      exact measurable_const.mul hc.measurable.lintegral_prod_right'
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans ?_
    rw [lintegral_add_left hmU, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul' le_rfl hU_seg) (mul_le_mul' le_rfl hv_L10)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [K_E]; ring
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have h1 : 2 ^ 10 * δ₀ = C₀ / 4 := by dsimp only [δ₀]; ring
  have h2 : K_E * C₀ ^ 4 ≤ C₀ / 4 := by
    have hC3 : C₀ ^ 3 ≤ 1 / (4 * K_E) := by
      have hle : C₀ ≤ (1 / (4 * K_E)) ^ (1 / 3 : ℝ) := min_le_right _ _
      calc C₀ ^ 3 ≤ ((1 / (4 * K_E)) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hC₀_pos.le hle 3
        _ = 1 / (4 * K_E) := by rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]; norm_num
    have hKC3 : K_E * C₀ ^ 3 ≤ 1 / 4 := by
      calc K_E * C₀ ^ 3 ≤ K_E * (1 / (4 * K_E)) := mul_le_mul_of_nonneg_left hC3 hKE_pos.le
        _ = 1 / 4 := by field_simp [hKE_pos.ne']
    calc K_E * C₀ ^ 4 = C₀ * (K_E * C₀ ^ 3) := by ring
      _ ≤ C₀ * (1 / 4) := mul_le_mul_of_nonneg_left hKC3 hC₀_pos.le
      _ = C₀ / 4 := by ring
  linarith



lemma setIntegral_Icc_add {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : IntegrableOn f (Icc a c) volume) (h2 : IntegrableOn f (Icc c b) volume) :
    ∫ τ in Icc a b, f τ = (∫ τ in Icc a c, f τ) + ∫ τ in Icc c b, f τ := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hac.trans hcb),
    ← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le hcb]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr h2)).symm

lemma short_twosided_bound (h2 : H2) (h3 : H3) (E' : ℝ) (hE : 0 < E') :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ∃ δ₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ t₀ t_star t₁ : ℝ, -l ≤ t₀ → t₀ ≤ t_star → t_star ≤ t₁ → t₁ ≤ l →
        NLSCritical.energy (s.u t_star) ≤ E' →
        (∫ τ in Icc (-(t₁ - t₀)) (t₁ - t₀), ∫ y : R3, ‖U τ (s.u t_star) y‖ ^ 10 ≤ δ₀) →
        ∫ τ in Icc t₀ t₁, ∫ y : R3, ‖s.u τ y‖ ^ 10 ≤ 2 * C₀ := by
  intro R3 U
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hfwd⟩ := short_forward_bound h2 h3 E' hE
  obtain ⟨_, _, _, hfree⟩ := h3
  refine ⟨δ₀, hδ₀, C₀, hC₀, fun l hl s t₀ t_star t₁ ht₀_l ht₀s hst₁ ht₁_l hE_le hU_le => ?_⟩
  have hts_icc : t_star ∈ Icc (-l) l := ⟨ht₀_l.trans ht₀s, hst₁.trans ht₁_l⟩
  obtain ⟨ψ, hψ⟩ := s.schwartz t_star hts_icc
  have hU_int : Integrable (fun τ : ℝ => ∫ y : R3, ‖U τ (s.u t_star) y‖ ^ 10) volume := by
    rw [hψ]; exact (hfree ψ).2.1
  have hU_fwd : ∫ τ in Icc (0 : ℝ) (t₁ - t_star), ∫ y : R3, ‖U τ (s.u t_star) y‖ ^ 10 ≤ δ₀ := by
    refine le_trans (setIntegral_mono_set hU_int.integrableOn
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
      (Eventually.of_forall (Icc_subset_Icc (by linarith) (by linarith)))) hU_le
  have hfwd_res : ∫ τ in Icc t_star t₁, ∫ y : R3, ‖s.u τ y‖ ^ 10 ≤ C₀ :=
    hfwd l hl s t_star t₁ (ht₀_l.trans ht₀s) hst₁ ht₁_l hE_le hU_fwd
  obtain ⟨s', hs'⟩ := revSolution_exists s
  have hE' : NLSCritical.energy (s'.u (-t_star)) ≤ E' := by
    have heq : NLSCritical.energy (s'.u (-t_star)) = NLSCritical.energy (s.u t_star) := by
      unfold NLSCritical.energy
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hdiff : DifferentiableAt ℝ (s.u t_star) x := by rw [hψ]; exact ψ.differentiableAt
      have hfun : s'.u (-t_star) = Complex.conjCLE ∘ s.u t_star := by ext y; rw [hs']; simp
      have hfd : fderiv ℝ (s'.u (-t_star)) x = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t_star) x) := by
        rw [hfun]; exact (Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have hnorm_j : ∀ j : Fin 3, ‖fderiv ℝ (s'.u (-t_star)) x (EuclideanSpace.single j 1)‖ =
          ‖fderiv ℝ (s.u t_star) x (EuclideanSpace.single j 1)‖ := fun j => by rw [hfd]; simp
      simp only [hnorm_j, hs', neg_neg, Complex.norm_conj]
    rw [heq]; exact hE_le
  have hU_bwd : ∫ τ in Icc (0 : ℝ) (-t₀ - (-t_star)), ∫ y : R3, ‖U τ (s'.u (-t_star)) y‖ ^ 10 ≤ δ₀ := by
    have heq_f : (fun τ : ℝ => ∫ y : R3, ‖U τ (s'.u (-t_star)) y‖ ^ 10) =
        fun τ => ∫ y : R3, ‖U (-τ) (s.u t_star) y‖ ^ 10 := by
      ext τ; congr 1; ext y
      have h1 : s'.u (-t_star) = fun z => starRingEnd ℂ (ψ z) := by ext z; rw [hs', neg_neg, hψ]
      dsimp only [U]; rw [h1, hψ, U_revU_norm ψ τ y]
    rw [heq_f]
    let G : ℝ → ℝ := fun τ => ∫ y : R3, ‖U τ (s.u t_star) y‖ ^ 10
    have hchg : ∫ τ in Icc (0 : ℝ) (-t₀ - (-t_star)), G (-τ) = ∫ τ in Icc (-(t_star - t₀)) 0, G τ := by
      have h1 := integral_neg_eq_self (fun τ : ℝ => (Icc (-(t_star - t₀)) 0).indicator G τ) (volume : Measure ℝ)
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
      congr 1; ext τ
      by_cases hτ : τ ∈ Icc (0 : ℝ) (-t₀ - (-t_star))
      · rw [indicator_of_mem hτ, indicator_of_mem (show -τ ∈ Icc (-(t_star - t₀)) 0 from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show -τ ∉ Icc (-(t_star - t₀)) 0 from fun h => hτ ⟨by linarith [h.2], by linarith [h.1]⟩)]
    rw [show (∫ τ in Icc (0 : ℝ) (-t₀ - (-t_star)), ∫ y : R3, ‖U (-τ) (s.u t_star) y‖ ^ 10) =
        ∫ τ in Icc (-(t_star - t₀)) 0, G τ from hchg]
    refine le_trans (setIntegral_mono_set hU_int.integrableOn
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
      (Eventually.of_forall (Icc_subset_Icc (by linarith) (by linarith)))) hU_le
  have hbwd_s' : ∫ τ in Icc (-t_star) (-t₀), ∫ y : R3, ‖s'.u τ y‖ ^ 10 ≤ C₀ :=
    hfwd l hl s' (-t_star) (-t₀) (by linarith) (by linarith) (by linarith) hE' hU_bwd
  have hbwd_res : ∫ τ in Icc t₀ t_star, ∫ y : R3, ‖s.u τ y‖ ^ 10 ≤ C₀ := by
    let H : ℝ → ℝ := fun τ => ∫ y : R3, ‖s.u τ y‖ ^ 10
    have hchg_s : ∫ τ in Icc t₀ t_star, H τ = ∫ τ in Icc (-t_star) (-t₀), ∫ y : R3, ‖s'.u τ y‖ ^ 10 := by
      have h1 := integral_neg_eq_self (fun τ : ℝ => (Icc t₀ t_star).indicator H τ) (volume : Measure ℝ)
      have hrhs : (fun τ : ℝ => ∫ y : R3, ‖s'.u τ y‖ ^ 10) = fun τ => H (-τ) := by
        ext τ; dsimp only [H]; congr 1; ext y; rw [hs']; simp
      rw [hrhs, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
      congr 1; ext τ
      by_cases hτ : τ ∈ Icc (-t_star) (-t₀)
      · rw [indicator_of_mem hτ, indicator_of_mem (show -τ ∈ Icc t₀ t_star from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show -τ ∉ Icc t₀ t_star from fun h => hτ ⟨by linarith [h.2], by linarith [h.1]⟩)]
    exact hchg_s.le.trans hbwd_s'
  have hsplit : ∫ τ in Icc t₀ t₁, ∫ y : R3, ‖s.u τ y‖ ^ 10 =
      (∫ τ in Icc t₀ t_star, ∫ y : R3, ‖s.u τ y‖ ^ 10) +
      (∫ τ in Icc t_star t₁, ∫ y : R3, ‖s.u τ y‖ ^ 10) := by
    have hint1 : IntegrableOn (fun τ => ∫ y : R3, ‖s.u τ y‖ ^ 10) (Icc t₀ t_star) volume :=
      s.L10_loc.mono_set (Icc_subset_Icc ht₀_l (hst₁.trans ht₁_l))
    have hint2 : IntegrableOn (fun τ => ∫ y : R3, ‖s.u τ y‖ ^ 10) (Icc t_star t₁) volume :=
      s.L10_loc.mono_set (Icc_subset_Icc (ht₀_l.trans ht₀s) ht₁_l)
    exact setIntegral_Icc_add ht₀s hst₁ hint1 hint2
  linarith

lemma hasCompactSupport_toSchwartz (g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hcs : HasCompactSupport g) :
    ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, ∀ x, (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x = g x := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hzero : ∀ (n : ℕ) (x : R3), x ∉ tsupport g → iteratedFDeriv ℝ n g x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      ext v
      simp [iteratedFDeriv_zero_apply, image_eq_zero_of_notMem_tsupport hx]
    | succ k ih =>
      intro x hx
      have hev : iteratedFDeriv ℝ k g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
        exact ih y hy
      have hfd : fderiv ℝ (iteratedFDeriv ℝ k g) x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hev]
        exact (hasFDerivAt_const (0 : _) x).fderiv
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfd]; simp
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : R3, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    intro k n
    have hcont : Continuous (fun x : R3 => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (continuous_norm.pow k).mul (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport g
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (by positivity)] at h1
      exact h1.trans (le_max_left _ _)
    · rw [hzero n x hx, norm_zero, mul_zero]; exact le_max_right _ _
  exact ⟨⟨g, hcd, hdec⟩, fun _ => rfl⟩

lemma integral_norm_sq_eq_toLp_norm_sq (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖(ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2 := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hmem : MemLp (ψ : R3 → ℂ) 2 volume := ψ.memLp 2 volume
  have h_ae : (ψ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (ψ : R3 → ℂ) := hmem.coeFn_toLp
  have hnorm : ‖ψ.toLp 2 volume‖ = (eLpNorm (ψ : R3 → ℂ) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae h_ae]
  rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hint : Integrable (fun x : R3 => ‖(ψ : R3 → ℂ) x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hint.aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma plancherel_schwartz (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖(ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Fψ : SchwartzMap R3 ℂ := FourierTransform.fourier ψ
  have hF : (fun ξ : R3 => ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) =
      fun ξ => ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 := by
    ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  rw [hF, integral_norm_sq_eq_toLp_norm_sq Fψ, integral_norm_sq_eq_toLp_norm_sq ψ]
  dsimp only [Fψ]
  rw [← SchwartzMap.toLp_fourier_eq ψ]
  change ‖Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume)‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2
  rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]

lemma plancherel_kinetic_schwartz (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Fψ : SchwartzMap R3 ℂ := FourierTransform.fourier ψ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = Fψ ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fψ.decay' 0 0
    have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (by simpa [norm_iteratedFDeriv_zero] using hC 0)
    refine ((Fψ.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fψ.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fψ : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fψ.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djψ : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (EuclideanSpace.single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)
    change ∫ x : R3, ‖(djψ : R3 → ℂ) x‖ ^ 2 = _
    rw [← plancherel_schwartz djψ]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djψ : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (ψ : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ = djψ := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ)
        (SchwartzMap.fourier_lineDerivOp_eq ψ (EuclideanSpace.single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djψ : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djψ : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djψ) ξ
      have h2 : (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) = ξ j := by
        rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (EuclideanSpace.single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (EuclideanSpace.single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe ψ) ξ]
      rw [Complex.real_smul]; ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djψ : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ
      rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]
  congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]
  congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma volume_cube_R3 (M : ℝ) (hM : 0 ≤ M) :
    volume {ξ : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |ξ i| ≤ M} = ENNReal.ofReal ((2 * M) ^ 3) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : e ⁻¹' (Set.univ.pi (fun _ : Fin 3 => Icc (-M) M)) =
      {ξ : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |ξ i| ≤ M} := by
    ext ξ; simp only [mem_preimage, mem_univ_pi, mem_Icc, mem_setOf_eq, abs_le]; rfl
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi (fun _ : Fin 3 => Icc (-M) M)) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

lemma annular_cutoff_exists {R₁ N : ℝ} (hR₁ : 1 ≤ R₁) (hN : 0 < N) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      HasCompactSupport χ ∧
      (∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧
      (∀ ξ, ‖ξ‖ ≤ N / (2 * R₁) → χ ξ = 0) ∧
      (∀ ξ, 2 * R₁ * N ≤ ‖ξ‖ → χ ξ = 0) ∧
      (∀ ξ, N / R₁ < ‖ξ‖ → ‖ξ‖ < R₁ * N → χ ξ = 1) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hR₁_pos : 0 < R₁ := by linarith
  let b : ContDiffBump (0 : R3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let L₁ : R3 →L[ℝ] R3 := (R₁ * N)⁻¹ • ContinuousLinearMap.id ℝ R3
  let L₂ : R3 →L[ℝ] R3 := (2 * R₁ / N) • ContinuousLinearMap.id ℝ R3
  let χ : R3 → ℝ := fun ξ => b (L₁ ξ) - b (L₂ ξ)
  have hL1 : ∀ ξ : R3, L₁ ξ = (R₁ * N)⁻¹ • ξ := fun _ => rfl
  have hL2 : ∀ ξ : R3, L₂ ξ = (2 * R₁ / N) • ξ := fun _ => rfl
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (b.contDiff.comp L₁.contDiff).sub (b.contDiff.comp L₂.contDiff)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R₁ * N)) fun ξ hξ => ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have h1 : b (L₁ ξ) = 0 := by
      rw [hL1]; apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    have h2 : b (L₂ ξ) = 0 := by
      rw [hL2]; apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : 2 * R₁ / N * (2 * R₁ * N) = 4 * R₁ ^ 2 := by field_simp; ring
      nlinarith [mul_lt_mul_of_pos_left hgt (by positivity : 0 < 2 * R₁ / N)]
    simp [χ, h1, h2] at hξ
  · intro ξ; dsimp only [χ]; rw [hL1, hL2]
    by_cases h2 : b ((2 * R₁ / N) • ξ) = 0
    · rw [h2, sub_zero]; exact ⟨b.nonneg, b.le_one⟩
    · have hlt : dist ((2 * R₁ / N) • ξ) 0 < 2 := by
        by_contra hge; push Not at hge; exact h2 (b.zero_of_le_dist hge)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hlt
      have hle1 : ‖(R₁ * N)⁻¹ • ξ‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul, div_le_one (by positivity)]
        have hξ_lt : ‖ξ‖ < N / R₁ := by
          rw [lt_div_iff₀ hR₁_pos]
          have : 2 * R₁ / N * ‖ξ‖ * N = 2 * R₁ * ‖ξ‖ := by field_simp
          nlinarith [mul_lt_mul_of_pos_right hlt hN]
        have : N / R₁ ≤ R₁ * N := by
          rw [div_le_iff₀ hR₁_pos]
          have hR2 : 1 ≤ R₁ * R₁ := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hR2 hN.le]
        linarith
      have h1 : b ((R₁ * N)⁻¹ • ξ) = 1 := b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hle1)
      have hb_le : b ((2 * R₁ / N) • ξ) ≤ 1 := b.le_one
      have hb_nn : 0 ≤ b ((2 * R₁ / N) • ξ) := b.nonneg
      rw [h1]; exact ⟨by linarith, by linarith⟩
  · intro ξ hξ; dsimp only [χ]; rw [hL1, hL2]
    have hle2 : ‖(2 * R₁ / N) • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : 2 * R₁ / N * (N / (2 * R₁)) = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2 * R₁ / N)]
    have hle1 : ‖(R₁ * N)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_inv_mul, div_le_one (by positivity)]
      have : N / (2 * R₁) ≤ R₁ * N := by
        rw [div_le_iff₀ (by positivity)]
        have hR2 : 1 ≤ 2 * R₁ * R₁ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hR2 hN.le]
      linarith
    rw [b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hle1),
      b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hle2), sub_self]
  · intro ξ hξ; dsimp only [χ]; rw [hL1, hL2]
    have h1 : b ((R₁ * N)⁻¹ • ξ) = 0 := by
      apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
    have h2 : b ((2 * R₁ / N) • ξ) = 0 := by
      apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : 2 * R₁ / N * (2 * R₁ * N) = 4 * R₁ ^ 2 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2 * R₁ / N)]
    rw [h1, h2, sub_self]
  · intro ξ hlo hhi; dsimp only [χ]; rw [hL1, hL2]
    have h1 : b ((R₁ * N)⁻¹ • ξ) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        ← div_eq_inv_mul, div_le_one (by positivity)]; linarith)
    have h2 : b ((2 * R₁ / N) • ξ) = 0 := by
      apply b.zero_of_le_dist; rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : 2 * R₁ / N * (N / R₁) = 2 := by field_simp
      nlinarith [mul_lt_mul_of_pos_left hlo (by positivity : 0 < 2 * R₁ / N)]
    rw [h1, h2, sub_zero]

lemma sq_le_of_amgm {v A K : ℝ} (hv : 0 ≤ v) (hA : 0 < A) (hK : 0 ≤ K)
    (h : ∀ c : ℝ, 0 < c → v ≤ A / c + (c / 2) * K) : v ^ 2 ≤ 2 * A * K := by
  by_cases hK0 : K = 0
  · have h0 : v = 0 := by
      by_contra hne
      have hpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
      have hbig := h ((2 * A) / v) (by positivity)
      rw [hK0, mul_zero, add_zero] at hbig
      have hsimp : A / ((2 * A) / v) = v / 2 := by field_simp [hpos.ne', hA.ne']
      linarith
    rw [h0, zero_pow (by norm_num)]; positivity
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    set c := Real.sqrt (2 * A / K)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = 2 * A / K := Real.sq_sqrt (by positivity)
    have hsq := pow_le_pow_left₀ hv (h c hc_pos) 2
    refine hsq.trans_eq ?_
    have h1 : (A / c + c / 2 * K) ^ 2 = A ^ 2 / c ^ 2 + A * K + c ^ 2 * K ^ 2 / 4 := by
      field_simp [hc_pos.ne']; ring
    rw [h1, hc_sq]
    field_simp [hK_pos.ne', hA.ne']; ring

lemma annular_mid_Linf_sq (ψ ψ_mid_hat φ_σ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) {R₁ N : ℝ}
    (hR₁ : 1 ≤ R₁) (hN : 0 < N) (σ : ℝ)
    (hχ_bounds : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1)
    (hχ_zero_lo : ∀ ξ, ‖ξ‖ ≤ N / (2 * R₁) → χ ξ = 0)
    (hχ_zero_hi : ∀ ξ, 2 * R₁ * N ≤ ‖ξ‖ → χ ξ = 0)
    (hψ_mid_hat : ∀ ξ, (ψ_mid_hat : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = (χ ξ : ℂ) * FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)
    (hφ_σ : ∀ ξ, (φ_σ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ =
      Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * ψ_mid_hat ξ)
    (hint_K : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) volume)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(FourierTransform.fourierInv φ_σ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) x‖ ^ 2 ≤
      256 * R₁ ^ 5 * N * (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hR₁_pos : 0 < R₁ := by linarith
  set K : ℝ := ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2
  have hK_nn : 0 ≤ K := integral_nonneg fun _ => by positivity
  have hU_le_int : ‖(FourierTransform.fourierInv φ_σ : SchwartzMap R3 ℂ) x‖ ≤ ∫ ξ : R3, ‖(φ_σ : R3 → ℂ) ξ‖ := by
    rw [congrFun (SchwartzMap.fourierInv_coe φ_σ) x, Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnorm_g : ∀ ξ : R3, ‖(φ_σ : R3 → ℂ) ξ‖ = |χ ξ| * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ := fun ξ => by
    rw [hφ_σ ξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hψ_mid_hat ξ,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let Q : Set R3 := {ξ : R3 | ∀ i : Fin 3, |ξ i| ≤ 2 * R₁ * N}
  have hQ_eq : Q = ⋂ i : Fin 3, {ξ : R3 | |ξ i| ≤ 2 * R₁ * N} := by ext ξ; simp [Q]
  have hQ_meas : MeasurableSet Q := by
    rw [hQ_eq]
    exact MeasurableSet.iInter fun i => (isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const).measurableSet
  have hQ_vol : volume Q = ENNReal.ofReal ((4 * R₁ * N) ^ 3) := by
    simpa [show 2 * (2 * R₁ * N) = 4 * R₁ * N by ring] using volume_cube_R3 (2 * R₁ * N) (by positivity)
  have hint_ind : Integrable (Q.indicator fun _ : R3 => (1 : ℝ)) volume := by
    rw [integrable_indicator_iff hQ_meas]
    exact integrableOn_const (by rw [hQ_vol]; exact ENNReal.ofReal_lt_top.ne)
  have hAMGM : ∀ c : ℝ, 0 < c → ‖(FourierTransform.fourierInv φ_σ : SchwartzMap R3 ℂ) x‖ ≤ (128 * R₁ ^ 5 * N) / c + (c / 2) * K := fun c hc => by
    have hpt : ∀ ξ : R3, ‖(φ_σ : R3 → ℂ) ξ‖ ≤
        ((2 * R₁ ^ 2) / (c * N ^ 2)) * (Q.indicator (fun _ => (1 : ℝ)) ξ) +
        (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := fun ξ => by
      rw [hnorm_g ξ]
      by_cases hlo : ‖ξ‖ ≤ N / (2 * R₁)
      · rw [hχ_zero_lo ξ hlo, abs_zero, zero_mul]
        exact add_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)
      · by_cases hhi : 2 * R₁ * N ≤ ‖ξ‖
        · rw [hχ_zero_hi ξ hhi, abs_zero, zero_mul]
          exact add_nonneg (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity)
        · push Not at hlo hhi
          have hmemQ : ξ ∈ Q := fun i => by
            have hi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
            linarith
          rw [indicator_of_mem hmemQ, mul_one]
          have hχ1 : |χ ξ| ≤ 1 := by rw [abs_of_nonneg (hχ_bounds ξ).1]; exact (hχ_bounds ξ).2
          have hξ_pos : 0 < ‖ξ‖ := lt_trans (by positivity) hlo
          have hinv_le : ‖ξ‖⁻¹ ≤ 2 * R₁ / N := by
            rw [inv_le_comm₀ hξ_pos (by positivity)]
            have : (2 * R₁ / N)⁻¹ = N / (2 * R₁) := by field_simp
            linarith
          have hsq_le : ‖ξ‖⁻¹ ^ 2 ≤ 4 * R₁ ^ 2 / N ^ 2 := by
            calc ‖ξ‖⁻¹ ^ 2 ≤ (2 * R₁ / N) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
              _ = 4 * R₁ ^ 2 / N ^ 2 := by ring
          set Fv : ℝ := ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖
          have hFv_nn : 0 ≤ Fv := norm_nonneg _
          have h1 : Fv = ‖ξ‖⁻¹ * (‖ξ‖ * Fv) := by field_simp [hξ_pos.ne']
          have h2 : ‖ξ‖⁻¹ * (‖ξ‖ * Fv) ≤ (1 / (2 * c)) * ‖ξ‖⁻¹ ^ 2 + (c / 2) * (‖ξ‖ * Fv) ^ 2 := by
            have hsq0 : 0 ≤ (‖ξ‖⁻¹ / Real.sqrt c - Real.sqrt c * (‖ξ‖ * Fv)) ^ 2 := sq_nonneg _
            have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
            have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
            have hexp : (‖ξ‖⁻¹ / Real.sqrt c - Real.sqrt c * (‖ξ‖ * Fv)) ^ 2 =
                ‖ξ‖⁻¹ ^ 2 / c - 2 * (‖ξ‖⁻¹ * (‖ξ‖ * Fv)) + c * (‖ξ‖ * Fv) ^ 2 := by
              have hdiv : (‖ξ‖⁻¹ / Real.sqrt c) ^ 2 = ‖ξ‖⁻¹ ^ 2 / c := by rw [div_pow, hsc]
              have hmul : (Real.sqrt c * (‖ξ‖ * Fv)) ^ 2 = c * (‖ξ‖ * Fv) ^ 2 := by rw [mul_pow, hsc]
              have hcross : ‖ξ‖⁻¹ / Real.sqrt c * (Real.sqrt c * (‖ξ‖ * Fv)) = ‖ξ‖⁻¹ * (‖ξ‖ * Fv) := by
                field_simp [hsc_ne]
              linarith [sub_sq (‖ξ‖⁻¹ / Real.sqrt c) (Real.sqrt c * (‖ξ‖ * Fv))]
            have hhalf : ‖ξ‖⁻¹ ^ 2 / c = 2 * ((1 / (2 * c)) * ‖ξ‖⁻¹ ^ 2) := by field_simp [hc.ne']
            linarith
          have h3 : (1 / (2 * c)) * ‖ξ‖⁻¹ ^ 2 ≤ (2 * R₁ ^ 2) / (c * N ^ 2) := by
            calc (1 / (2 * c)) * ‖ξ‖⁻¹ ^ 2 ≤ (1 / (2 * c)) * (4 * R₁ ^ 2 / N ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq_le (by positivity)
              _ = (2 * R₁ ^ 2) / (c * N ^ 2) := by ring
          calc |χ ξ| * Fv ≤ 1 * Fv := mul_le_mul_of_nonneg_right hχ1 hFv_nn
            _ = ‖ξ‖⁻¹ * (‖ξ‖ * Fv) := by rw [one_mul]; exact h1
            _ ≤ (1 / (2 * c)) * ‖ξ‖⁻¹ ^ 2 + (c / 2) * (‖ξ‖ * Fv) ^ 2 := h2
            _ ≤ (2 * R₁ ^ 2) / (c * N ^ 2) + (c / 2) * (‖ξ‖ ^ 2 * Fv ^ 2) := by rw [mul_pow]; linarith
    have hint_rhs : Integrable (fun ξ : R3 =>
        ((2 * R₁ ^ 2) / (c * N ^ 2)) * (Q.indicator (fun _ => (1 : ℝ)) ξ) +
        (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2)) volume :=
      (hint_ind.const_mul _).add (hint_K.const_mul _)
    refine hU_le_int.trans ((integral_mono φ_σ.integrable.norm hint_rhs hpt).trans_eq ?_)
    rw [integral_add (hint_ind.const_mul _) (hint_K.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator_const (1 : ℝ) hQ_meas, smul_eq_mul, mul_one,
      Measure.real_def, hQ_vol, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hc.ne', hN.ne']; ring
  have hres := sq_le_of_amgm (norm_nonneg _) (by positivity : 0 < 128 * R₁ ^ 5 * N) hK_nn hAMGM
  simpa only [show 2 * (128 * R₁ ^ 5 * N) * K = 256 * R₁ ^ 5 * N * K by ring] using hres

lemma annular_mid_pt_bound (ψ ψ_mid ψ_mid_hat : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) {E' R₁ N : ℝ}
    (hE' : 0 < E') (hR₁ : 1 ≤ R₁) (hN : 0 < N)
    (hχ_cs : HasCompactSupport χ)
    (hχ_bounds : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1)
    (hχ_zero_lo : ∀ ξ, ‖ξ‖ ≤ N / (2 * R₁) → χ ξ = 0)
    (hχ_zero_hi : ∀ ξ, 2 * R₁ * N ≤ ‖ξ‖ → χ ξ = 0)
    (hψ_mid_hat : ∀ ξ, (ψ_mid_hat : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = (χ ξ : ℂ) * FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)
    (hF_mid : ∀ ξ, FourierTransform.fourier (ψ_mid : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = (ψ_mid_hat : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)
    (hint_K : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) volume)
    (hK_le : ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 ≤ E')
    (σ : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
      ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ_mid : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) x‖ ^ 10 ≤
      4 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * N ^ 2 := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  have hR₁_pos : 0 < R₁ := by linarith
  set K : ℝ := ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2
  have hK_nn : 0 ≤ K := integral_nonneg fun _ => by positivity
  let g_σ : R3 → ℂ := fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * ψ_mid_hat ξ
  have hgσ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_σ := by
    have hnsq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ : R3 => ‖ξ‖ ^ 2) := by
      have : (fun ξ : R3 => ‖ξ‖ ^ 2) = fun ξ => inner ℝ ξ ξ := by ext ξ; rw [real_inner_self_eq_norm_sq]
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hnsq).neg).mul contDiff_const)).mul ψ_mid_hat.smooth'
  have hgσ_cs : HasCompactSupport g_σ := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun ξ hξ => ?_
    by_contra hnot
    have h0 : (ψ_mid_hat : R3 → ℂ) ξ = 0 := by rw [hψ_mid_hat]; simp [image_eq_zero_of_notMem_tsupport hnot]
    simp [g_σ, h0] at hξ
  obtain ⟨φ_σ, hφ_σ⟩ := hasCompactSupport_toSchwartz g_σ hgσ_cd hgσ_cs
  let u_σ : SchwartzMap R3 ℂ := FourierTransform.fourierInv φ_σ
  have hu_eq : ∀ x : R3, U σ ψ_mid x = u_σ x := fun x => by
    dsimp only [U, u_σ]
    rw [congrFun (SchwartzMap.fourierInv_coe φ_σ) x]
    refine congrFun (congrArg FourierTransform.fourierInv (funext fun ξ => ?_)) x
    rw [hF_mid ξ, hφ_σ ξ]
  have hL2_mid : ∫ x : R3, ‖U σ ψ_mid x‖ ^ 2 ≤ (2 * R₁ / N) ^ 2 * K := by
    simp_rw [hu_eq]
    rw [← plancherel_schwartz u_σ]
    have hFu : ∀ ξ : R3, FourierTransform.fourier (u_σ : R3 → ℂ) ξ = g_σ ξ := fun ξ => by
      rw [← congrFun (SchwartzMap.fourier_coe u_σ) ξ]
      have hinv : FourierTransform.fourier u_σ = φ_σ := FourierInvPair.fourier_fourierInv_eq φ_σ
      rw [hinv, hφ_σ]
    simp_rw [hFu]
    have hint_g : Integrable (fun ξ : R3 => ‖g_σ ξ‖ ^ 2) volume := by
      have hfun : (fun ξ : R3 => ‖g_σ ξ‖ ^ 2) = fun ξ => ‖(φ_σ : R3 → ℂ) ξ‖ ^ 2 := by ext ξ; rw [hφ_σ]
      rw [hfun]; exact (φ_σ.memLp 2 volume).norm.integrable_sq
    rw [← integral_const_mul]
    refine integral_mono hint_g (hint_K.const_mul _) fun ξ => ?_
    dsimp only [g_σ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hψ_mid_hat ξ,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hlo : ‖ξ‖ ≤ N / (2 * R₁)
    · rw [hχ_zero_lo ξ hlo, abs_zero, zero_pow (by norm_num), zero_mul]; positivity
    · push Not at hlo
      have hχ1 : |χ ξ| ^ 2 ≤ 1 := by
        rw [abs_of_nonneg (hχ_bounds ξ).1]; nlinarith [(hχ_bounds ξ).1, (hχ_bounds ξ).2]
      have h1 : (1 : ℝ) ≤ (2 * R₁ / N) ^ 2 * ‖ξ‖ ^ 2 := by
        have h2 : 1 ≤ (2 * R₁ / N) * ‖ξ‖ := by
          have := mul_lt_mul_of_pos_left hlo (by positivity : 0 < 2 * R₁ / N)
          have hsimp : 2 * R₁ / N * (N / (2 * R₁)) = 1 := by field_simp
          linarith
        nlinarith
      calc |χ ξ| ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2
          ≤ 1 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hχ1 (sq_nonneg _)
        _ ≤ ((2 * R₁ / N) ^ 2 * ‖ξ‖ ^ 2) * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (2 * R₁ / N) ^ 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by ring
  have hLinf_sq : ∀ x : R3, ‖U σ ψ_mid x‖ ^ 2 ≤ 256 * R₁ ^ 5 * N * K := fun x => by
    rw [hu_eq x]
    exact annular_mid_Linf_sq ψ ψ_mid_hat φ_σ χ hR₁ hN σ hχ_bounds hχ_zero_lo hχ_zero_hi hψ_mid_hat hφ_σ hint_K x
  have hint10 : Integrable (fun x : R3 => ‖U σ ψ_mid x‖ ^ 10) volume := by
    simp_rw [hu_eq]; exact (u_σ.memLp 10 volume).integrable_norm_pow (by norm_num)
  have hint2 : Integrable (fun x : R3 => ‖U σ ψ_mid x‖ ^ 2) volume := by
    simp_rw [hu_eq]; exact (u_σ.memLp 2 volume).norm.integrable_sq
  have hpt10 : ∀ x : R3, ‖U σ ψ_mid x‖ ^ 10 ≤ (256 * R₁ ^ 5 * N * K) ^ 4 * ‖U σ ψ_mid x‖ ^ 2 := fun x => by
    have h8 : ‖U σ ψ_mid x‖ ^ 8 ≤ (256 * R₁ ^ 5 * N * K) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hLinf_sq x) 4
    calc ‖U σ ψ_mid x‖ ^ 10 = ‖U σ ψ_mid x‖ ^ 8 * ‖U σ ψ_mid x‖ ^ 2 := by ring
      _ ≤ (256 * R₁ ^ 5 * N * K) ^ 4 * ‖U σ ψ_mid x‖ ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  calc ∫ x : R3, ‖U σ ψ_mid x‖ ^ 10
      ≤ ∫ x : R3, (256 * R₁ ^ 5 * N * K) ^ 4 * ‖U σ ψ_mid x‖ ^ 2 := integral_mono hint10 (hint2.const_mul _) hpt10
    _ = (256 * R₁ ^ 5 * N * K) ^ 4 * ∫ x : R3, ‖U σ ψ_mid x‖ ^ 2 := integral_const_mul _ _
    _ ≤ (256 * R₁ ^ 5 * N * K) ^ 4 * ((2 * R₁ / N) ^ 2 * K) := mul_le_mul_of_nonneg_left hL2_mid (by positivity)
    _ = 4 * 256 ^ 4 * R₁ ^ 22 * K ^ 5 * N ^ 2 := by field_simp [hN.ne']; ring
    _ ≤ 4 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * N ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK_nn hK_le 5) (by positivity)) (by positivity)

lemma annular_free_L10_bound {C_S : ℝ} (hCS_pos : 0 < C_S)
    (hfree : ∀ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      (∀ τ : ℝ, Integrable (fun x => ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) x‖ ^ 2) volume) ∧
      Integrable (fun τ : ℝ => ∫ x, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) x‖ ^ 10) volume ∧
      ∫ τ : ℝ, ∫ x, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) x‖ ^ 10 ≤
        C_S * (∑ j : Fin 3, ∫ x, ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2) ^ 5)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
    {E' R₁ N η_star Δt : ℝ} (hE' : 0 < E') (hR₁ : 1 ≤ R₁) (hN : 0 < N) (hη : 0 < η_star) (hΔt : 0 ≤ Δt)
    (hE_le : NLSCritical.energy (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ≤ E')
    (htight : ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R₁ ∨ R₁ * N ≤ ‖ξ‖},
      ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 ≤ η_star) :
    ∫ σ in Icc (-Δt) Δt, ∫ x : EuclideanSpace ℝ (Fin 3),
      ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) x‖ ^ 10 ≤
      2 ^ 10 * (8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * (Δt * N ^ 2) + C_S * (4 * Real.pi ^ 2 * η_star) ^ 5) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_bounds, hχ_zero_lo, hχ_zero_hi, hχ_one_mid⟩ := annular_cutoff_exists hR₁ hN
  let Fψ : SchwartzMap R3 ℂ := FourierTransform.fourier ψ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = Fψ ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  let g_mid_hat : R3 → ℂ := fun ξ => (χ ξ : ℂ) * Fψ ξ
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_mid_hat :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).mul Fψ.smooth'
  have hg_cs : HasCompactSupport g_mid_hat := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun ξ hξ => ?_
    by_contra hnot; simp [g_mid_hat, image_eq_zero_of_notMem_tsupport hnot] at hξ
  obtain ⟨ψ_mid_hat, hψ_mid_hat⟩ := hasCompactSupport_toSchwartz g_mid_hat hg_cd hg_cs
  let ψ_mid : SchwartzMap R3 ℂ := FourierTransform.fourierInv ψ_mid_hat
  let ψ_out : SchwartzMap R3 ℂ := ψ - ψ_mid
  have hF_mid_hat : ∀ ξ : R3, (ψ_mid_hat : R3 → ℂ) ξ = (χ ξ : ℂ) * FourierTransform.fourier (ψ : R3 → ℂ) ξ := fun ξ => by
    rw [hψ_mid_hat ξ, hF_eq ξ]
  have hF_mid : ∀ ξ : R3, FourierTransform.fourier (ψ_mid : R3 → ℂ) ξ = (ψ_mid_hat : R3 → ℂ) ξ := fun ξ => by
    have h1 := congrFun (SchwartzMap.fourier_coe ψ_mid) ξ
    have h2 : FourierTransform.fourier ψ_mid = ψ_mid_hat := FourierInvPair.fourier_fourierInv_eq ψ_mid_hat
    rw [← h1, h2]
  have hF_out : ∀ ξ : R3, FourierTransform.fourier (ψ_out : R3 → ℂ) ξ = ((1 - χ ξ : ℝ) : ℂ) * Fψ ξ := fun ξ => by
    have h1 := congrFun (SchwartzMap.fourier_coe ψ_out) ξ
    have h2 : FourierTransform.fourier ψ_out = Fψ - FourierTransform.fourier ψ_mid := by
      change (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) (ψ - ψ_mid) = _
      exact map_sub (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) ψ ψ_mid
    rw [← h1, h2]
    change Fψ ξ - (FourierTransform.fourier ψ_mid : SchwartzMap R3 ℂ) ξ = _
    rw [congrFun (SchwartzMap.fourier_coe ψ_mid) ξ, hF_mid ξ, hψ_mid_hat ξ]
    push_cast; ring
  have hint_K : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fψ.decay' 0 0
    refine ((Fψ.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fψ.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fψ : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
  have hK_le : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 ≤ E' := by
    have hkin := plancherel_kinetic_schwartz ψ
    have hgrad_le : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 ≤ 2 * E' := by
      have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2) volume := fun j =>
        ((SchwartzMap.evalCLM ℝ R3 ℂ (EuclideanSpace.single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)).memLp 2 volume).norm.integrable_sq
      have hE_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) x‖ ^ 6) volume :=
        ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
          (((ψ.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)
      have hle1 : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 ≤
          NLSCritical.energy (ψ : R3 → ℂ) := by
        rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
        exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _) hE_int
          fun x => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) x‖ ^ 6 by positivity]
      linarith
    have hpi : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hK_nn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 :=
      integral_nonneg fun _ => by positivity
    nlinarith
  have h_out_L10 : ∫ σ in Icc (-Δt) Δt, ∫ x : R3, ‖U σ ψ_out x‖ ^ 10 ≤ C_S * (4 * Real.pi ^ 2 * η_star) ^ 5 := by
    have h_all := (hfree ψ_out).2.2
    have h_int_out := (hfree ψ_out).2.1
    have hgrad_out : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ_out : R3 → ℂ) x (EuclideanSpace.single j 1)‖ ^ 2 ≤
        4 * Real.pi ^ 2 * η_star := by
      rw [plancherel_kinetic_schwartz ψ_out]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let S_out : Set R3 := {ξ : R3 | ‖ξ‖ ≤ N / R₁ ∨ R₁ * N ≤ ‖ξ‖}
      have hS_meas : MeasurableSet S_out :=
        (isClosed_le continuous_norm continuous_const).measurableSet.union
          (isClosed_le continuous_const continuous_norm).measurableSet
      have hint_out : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ_out : R3 → ℂ) ξ‖ ^ 2) volume := by
        refine hint_K.mono'
          (by simp_rw [hF_out]; exact ((continuous_norm.pow 2).mul (((Complex.continuous_ofReal.comp (continuous_const.sub hχ_cd.continuous)).mul Fψ.continuous).norm.pow 2)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity), hF_out, hF_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have hab : |1 - χ ξ| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds ξ).2], by linarith [(hχ_bounds ξ).1]⟩
        have hsq : |1 - χ ξ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (1 - χ ξ)]
        calc ‖ξ‖ ^ 2 * (|1 - χ ξ| ^ 2 * ‖Fψ ξ‖ ^ 2)
            ≤ ‖ξ‖ ^ 2 * (1 * ‖Fψ ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (sq_nonneg _)
          _ = ‖ξ‖ ^ 2 * ‖Fψ ξ‖ ^ 2 := by ring
      have hle_ind : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ_out : R3 → ℂ) ξ‖ ^ 2 ≤
          ∫ ξ in S_out, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 := by
        rw [← integral_indicator hS_meas]
        refine integral_mono hint_out (hint_K.indicator hS_meas) fun ξ => ?_
        by_cases hm : ξ ∈ S_out
        · rw [indicator_of_mem hm, hF_out, hF_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have hab : |1 - χ ξ| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds ξ).2], by linarith [(hχ_bounds ξ).1]⟩
          have hsq : |1 - χ ξ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (1 - χ ξ)]
          calc ‖ξ‖ ^ 2 * (|1 - χ ξ| ^ 2 * ‖Fψ ξ‖ ^ 2)
              ≤ ‖ξ‖ ^ 2 * (1 * ‖Fψ ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (sq_nonneg _)
            _ = ‖ξ‖ ^ 2 * ‖Fψ ξ‖ ^ 2 := by ring
        · rw [indicator_of_notMem hm]
          have hnot : N / R₁ < ‖ξ‖ ∧ ‖ξ‖ < R₁ * N := by
            simp only [S_out, mem_setOf_eq, not_or, not_le] at hm; exact hm
          rw [hF_out, hχ_one_mid ξ hnot.1 hnot.2, sub_self, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by norm_num), mul_zero]
      exact hle_ind.trans htight
    have hseg : ∫ σ in Icc (-Δt) Δt, ∫ x : R3, ‖U σ ψ_out x‖ ^ 10 ≤ ∫ σ : ℝ, ∫ x : R3, ‖U σ ψ_out x‖ ^ 10 := by
      have h := setIntegral_mono_set (f := fun σ => ∫ x : R3, ‖U σ ψ_out x‖ ^ 10)
        (s := Icc (-Δt) Δt) (t := univ) h_int_out.integrableOn
        (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
        (Eventually.of_forall (subset_univ (Icc (-Δt) Δt)))
      rwa [Measure.restrict_univ] at h
    exact hseg.trans (h_all.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_out 5) hCS_pos.le))
  have h_mid_pt : ∀ σ : ℝ, ∫ x : R3, ‖U σ ψ_mid x‖ ^ 10 ≤ 4 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * N ^ 2 :=
    annular_mid_pt_bound ψ ψ_mid ψ_mid_hat χ hE' hR₁ hN hχ_cs hχ_bounds hχ_zero_lo hχ_zero_hi
      hF_mid_hat hF_mid hint_K hK_le
  have h_mid_L10 : ∫ σ in Icc (-Δt) Δt, ∫ x : R3, ‖U σ ψ_mid x‖ ^ 10 ≤
      8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * (Δt * N ^ 2) := by
    have h_int_mid : IntegrableOn (fun σ : ℝ => ∫ x : R3, ‖U σ ψ_mid x‖ ^ 10) (Icc (-Δt) Δt) volume :=
      (hfree ψ_mid).2.1.integrableOn
    have hconst : IntegrableOn (fun _ : ℝ => 4 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * N ^ 2) (Icc (-Δt) Δt) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    refine (setIntegral_mono_on h_int_mid hconst measurableSet_Icc fun σ _ => h_mid_pt σ).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hint_U_integrand : ∀ (φ : SchwartzMap R3 ℂ) (σ : ℝ) (x : R3),
      Integrable (fun ξ : R3 => Real.fourierChar (inner ℝ ξ x) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (φ : R3 → ℂ) ξ)) volume := fun φ σ x => by
    let Fφ : SchwartzMap R3 ℂ := FourierTransform.fourier φ
    have hFφ : ∀ ξ, FourierTransform.fourier (φ : R3 → ℂ) ξ = Fφ ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
    refine Fφ.integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · simp_rw [hFφ]
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fφ.continuous)).aestronglyMeasurable
    · rw [hFφ, Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hU_add : ∀ σ : ℝ, ∀ x : R3, U σ ψ x = U σ ψ_mid x + U σ ψ_out x := fun σ x => by
    have hF_sum : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ =
        FourierTransform.fourier (ψ_mid : R3 → ℂ) ξ + FourierTransform.fourier (ψ_out : R3 → ℂ) ξ := fun ξ => by
      rw [hF_mid ξ, hψ_mid_hat ξ, hF_out ξ, hF_eq]; push_cast; ring
    dsimp only [U]
    rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
    have hmul_add : (fun ξ : R3 => Real.fourierChar (inner ℝ ξ x) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ : R3 → ℂ) ξ)) =
        fun ξ => Real.fourierChar (inner ℝ ξ x) •
          (Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ_mid : R3 → ℂ) ξ) +
          Real.fourierChar (inner ℝ ξ x) •
          (Complex.exp ((-(4 * Real.pi ^ 2 * σ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier (ψ_out : R3 → ℂ) ξ) := by
      ext ξ; rw [hF_sum ξ, mul_add, smul_add]
    rw [hmul_add]
    exact integral_add (hint_U_integrand ψ_mid σ x) (hint_U_integrand ψ_out σ x)
  have hint_U10 : ∀ (φ : SchwartzMap R3 ℂ) (σ : ℝ), Integrable (fun x : R3 => ‖U σ φ x‖ ^ 10) volume := fun φ σ => by
    obtain ⟨hcd, _, B, hB_nn, hB⟩ := U_schwartz_basic φ
    refine (((hfree φ).1 σ).const_mul (B ^ 8)).mono'
      (((hcd σ).continuous.norm.pow 10)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖U σ φ x‖ ^ 10 = ‖U σ φ x‖ ^ 8 * ‖U σ φ x‖ ^ 2 := by ring
      _ ≤ B ^ 8 * ‖U σ φ x‖ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB σ x) 8) (sq_nonneg _)
  have hpt_σ : ∀ σ : ℝ, ∫ x : R3, ‖U σ ψ x‖ ^ 10 ≤
      2 ^ 10 * (∫ x : R3, ‖U σ ψ_mid x‖ ^ 10) + 2 ^ 10 * (∫ x : R3, ‖U σ ψ_out x‖ ^ 10) := fun σ => by
    have h1 := integral_mono (hint_U10 ψ σ)
      (((hint_U10 ψ_mid σ).const_mul (2 ^ 10)).add ((hint_U10 ψ_out σ).const_mul (2 ^ 10)))
      fun x => by rw [hU_add σ x]; exact norm_add_pow10_le _ _
    simp only [Pi.add_apply] at h1
    rwa [integral_add ((hint_U10 ψ_mid σ).const_mul _) ((hint_U10 ψ_out σ).const_mul _),
      integral_const_mul, integral_const_mul] at h1
  have htot : ∫ σ in Icc (-Δt) Δt, ∫ x : R3, ‖U σ ψ x‖ ^ 10 ≤
      ∫ σ in Icc (-Δt) Δt, (2 ^ 10 * (∫ x : R3, ‖U σ ψ_mid x‖ ^ 10) + 2 ^ 10 * (∫ x : R3, ‖U σ ψ_out x‖ ^ 10)) :=
    setIntegral_mono_on (hfree ψ).2.1.integrableOn
      ((((hfree ψ_mid).2.1.integrableOn).const_mul (2 ^ 10)).add (((hfree ψ_out).2.1.integrableOn).const_mul (2 ^ 10)))
      measurableSet_Icc fun σ _ => hpt_σ σ
  rw [integral_add (((hfree ψ_mid).2.1.integrableOn).const_mul _) (((hfree ψ_out).2.1.integrableOn).const_mul _),
    integral_const_mul, integral_const_mul] at htot
  change ∫ σ in Icc (-Δt) Δt, ∫ x : R3, ‖U σ ψ x‖ ^ 10 ≤ _
  linarith

lemma L10_le_of_int_Nsq_le {l a₀ b₀ : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    (ha₀ : -l ≤ a₀) (hb₀ : b₀ ≤ l)
    {N : ℝ → ℝ} {ε₀ C₀ : ℝ} (hε₀ : 0 < ε₀) (hC₀ : 0 < C₀)
    (hstep : ∀ u v : ℝ, a₀ ≤ u → u < v → v ≤ b₀ →
      ContinuousOn N (Icc u v) → (∀ t ∈ Icc u v, 0 < N t) →
      (∫ τ in Icc u v, N τ ^ 2 ≤ ε₀) →
      ∫ τ in Icc u v, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10 ≤ 2 * C₀) :
    ∀ n : ℕ, ∀ a b : ℝ, a₀ ≤ a → a < b → b ≤ b₀ →
      ContinuousOn N (Icc a b) → (∀ t ∈ Icc a b, 0 < N t) →
      (∫ τ in Icc a b, N τ ^ 2 ≤ (n : ℝ) * ε₀) →
      ∫ τ in Icc a b, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10 ≤ (n : ℝ) * (2 * C₀) := by
  intro n
  induction n with
  | zero =>
    intro a b _ hab _ hN_cont hN_pos hle
    obtain ⟨t_m, htm_mem, htm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hN_cont
    have hm_pos : 0 < N t_m := hN_pos t_m htm_mem
    have hcont_sq : ContinuousOn (fun τ => N τ ^ 2) (Icc a b) := hN_cont.pow 2
    have hpos_int : (b - a) * N t_m ^ 2 ≤ ∫ τ in Icc a b, N τ ^ 2 := by
      have hc : IntegrableOn (fun _ : ℝ => N t_m ^ 2) (Icc a b) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      have h1 := setIntegral_mono_on hc (hcont_sq.integrableOn_Icc) measurableSet_Icc fun τ hτ =>
        pow_le_pow_left₀ hm_pos.le (htm_min hτ) 2
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at h1
      exact h1
    have hba_pos : 0 < (b - a) * N t_m ^ 2 := mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hm_pos)
    simp only [Nat.cast_zero, zero_mul] at hle
    linarith
  | succ k ih =>
    intro a b ha hab hb hN_cont hN_pos hle
    by_cases hsmall : ∫ τ in Icc a b, N τ ^ 2 ≤ ε₀
    · have h1 := hstep a b ha hab hb hN_cont hN_pos hsmall
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast; nlinarith
    · push Not at hsmall
      have hN_int : IntegrableOn (fun τ => N τ ^ 2) (Icc a b) volume := (hN_cont.pow 2).integrableOn_Icc
      let F : ℝ → ℝ := fun T => ∫ τ in Icc a T, N τ ^ 2
      have hF_cont : ContinuousOn F (Icc a b) := by
        have hF_eq : ∀ T ∈ Icc a b, F T = ∫ τ in a..T, N τ ^ 2 := fun T hT => by
          dsimp only [F]; rw [intervalIntegral.integral_of_le hT.1, integral_Icc_eq_integral_Ioc]
        have hi : IntervalIntegrable (fun τ => N τ ^ 2) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hN_int
        have hci : ContinuousOn (fun T => ∫ τ in a..T, N τ ^ 2) (Icc a b) := by
          have ha_u : a ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩
          have h1 := intervalIntegral.continuousOn_primitive_interval' hi ha_u
          rwa [uIcc_of_le hab.le] at h1
        exact hci.congr hF_eq
      have hFa : F a = 0 := by
        dsimp only [F]; rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
      have hmem : ε₀ ∈ Icc (F a) (F b) := ⟨by linarith, hsmall.le⟩
      obtain ⟨c, hc_icc, hc_eq⟩ := intermediate_value_Icc hab.le hF_cont hmem
      have hac : a < c := by
        by_contra hle'; push Not at hle'
        have heq : c = a := le_antisymm hle' hc_icc.1
        rw [heq, hFa] at hc_eq; linarith
      have hcb : c < b := by
        by_contra hle'; push Not at hle'
        have heq : c = b := le_antisymm hc_icc.2 hle'
        rw [heq] at hc_eq; dsimp only [F] at hc_eq; linarith
      have hsplit_N : ∫ τ in Icc a b, N τ ^ 2 = (∫ τ in Icc a c, N τ ^ 2) + (∫ τ in Icc c b, N τ ^ 2) :=
        setIntegral_Icc_add hc_icc.1 hc_icc.2
          (hN_int.mono_set (Icc_subset_Icc le_rfl hc_icc.2)) (hN_int.mono_set (Icc_subset_Icc hc_icc.1 le_rfl))
      have hcb_le : ∫ τ in Icc c b, N τ ^ 2 ≤ (k : ℝ) * ε₀ := by
        dsimp only [F] at hc_eq; push_cast at hle; linarith
      have h1 := hstep a c ha hac (hc_icc.2.trans hb) (hN_cont.mono (Icc_subset_Icc le_rfl hc_icc.2))
        (fun t ht => hN_pos t ⟨ht.1, ht.2.trans hc_icc.2⟩) (by dsimp only [F] at hc_eq; exact hc_eq.le)
      have h2 := ih c b (ha.trans hc_icc.1) hcb hb (hN_cont.mono (Icc_subset_Icc hc_icc.1 le_rfl))
        (fun t ht => hN_pos t ⟨hc_icc.1.trans ht.1, ht.2⟩) hcb_le
      have hsplit_L10 : ∫ τ in Icc a b, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10 =
          (∫ τ in Icc a c, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10) +
          (∫ τ in Icc c b, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10) :=
        setIntegral_Icc_add hc_icc.1 hc_icc.2
          (s.L10_loc.mono_set (Icc_subset_Icc (ha₀.trans ha) ((hc_icc.2.trans hb).trans hb₀)))
          (s.L10_loc.mono_set (Icc_subset_Icc (ha₀.trans (ha.trans hc_icc.1)) (hb.trans hb₀)))
      push_cast; linarith

theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 E hE hsub hblow hpre
  obtain ⟨R, hR_ge1, hH1⟩ := h1 E hE hsub hblow hpre
  set E' : ℝ := (6 / 5 : ℝ) * E
  have hE' : 0 < E' := by dsimp only [E']; positivity
  obtain ⟨δ₀, hδ₀, C₀, hC₀, htwo⟩ := short_twosided_bound h2 h3 E' hE'
  obtain ⟨_, C_S, hCS_pos, hfree⟩ := h3
  set η_star : ℝ := (δ₀ / (2 * 2 ^ 10 * C_S)) ^ (1 / 5 : ℝ) / (4 * Real.pi ^ 2)
  have hη_star : 0 < η_star := div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
  have hη_bound : 2 ^ 10 * (C_S * (4 * Real.pi ^ 2 * η_star) ^ 5) = δ₀ / 2 := by
    have hmul : 4 * Real.pi ^ 2 * η_star = (δ₀ / (2 * 2 ^ 10 * C_S)) ^ (1 / 5 : ℝ) := by
      dsimp only [η_star]; field_simp [Real.pi_ne_zero]
    rw [hmul, ← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
      show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one]
    field_simp [hCS_pos.ne']
  set R₁ : ℝ := R η_star
  have hR₁ : 1 ≤ R₁ := hR_ge1 η_star hη_star
  have hR₁_pos : 0 < R₁ := by linarith
  set ε₀ : ℝ := δ₀ / (2 * 2 ^ 10 * 8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5)
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  refine ⟨R, hR_ge1, fun η₀ hη₀ L => ?_⟩
  set η₁ : ℝ := min η₀ η_star
  have hη₁ : 0 < η₁ := lt_min hη₀ hη_star
  set n : ℕ := Nat.ceil (max L 0 / ε₀) + 1
  set M : ℝ := (n : ℝ) * (2 * C₀) + 1
  obtain ⟨l, hl, s, a, b, ha, hab, hb, N, hN_cont, hN_pos, hE_lo, hE_hi, hE_ab, hL10_M, htight⟩ := hH1 η₁ hη₁ M
  refine ⟨l, hl, s, a, b, ha, hab, hb, N, hN_cont, hN_pos, hE_lo, hE_hi, ?_,
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht⟩
  by_contra hlt; push Not at hlt
  have hS_le : ∫ t in Icc a b, N t ^ 2 ≤ (n : ℝ) * ε₀ := by
    have h1 : max L 0 / ε₀ ≤ (Nat.ceil (max L 0 / ε₀) : ℝ) := Nat.le_ceil _
    have h2 : max L 0 ≤ (Nat.ceil (max L 0 / ε₀) : ℝ) * ε₀ := (div_le_iff₀ hε₀).mp h1
    have h3 : (Nat.ceil (max L 0 / ε₀) : ℝ) * ε₀ ≤ (n : ℝ) * ε₀ := by
      dsimp only [n]; push_cast; linarith
    linarith [le_max_left L 0]
  have hstep : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      ContinuousOn N (Icc u v) → (∀ t ∈ Icc u v, 0 < N t) →
      (∫ τ in Icc u v, N τ ^ 2 ≤ ε₀) →
      ∫ τ in Icc u v, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10 ≤ 2 * C₀ := by
    intro u v hu huv hv hNu_cont hNu_pos hNu_le
    obtain ⟨t_star, hts_uv, hts_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hNu_cont
    have hts_ab : t_star ∈ Icc a b := ⟨hu.trans hts_uv.1, hts_uv.2.trans hv⟩
    have hts_l : t_star ∈ Icc (-l) l := ⟨ha.trans hts_ab.1, hts_ab.2.trans hb⟩
    have hNts_pos : 0 < N t_star := hNu_pos t_star hts_uv
    have hΔN_le : (v - u) * N t_star ^ 2 ≤ ε₀ := by
      have hc : IntegrableOn (fun _ : ℝ => N t_star ^ 2) (Icc u v) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      have h1 := setIntegral_mono_on hc (hNu_cont.pow 2).integrableOn_Icc measurableSet_Icc fun τ hτ =>
        pow_le_pow_left₀ hNts_pos.le (hts_min hτ) 2
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)] at h1
      exact h1.trans hNu_le
    obtain ⟨ψ, hψ⟩ := s.schwartz t_star hts_l
    obtain ⟨_, _, hfreq_ts⟩ := htight η_star (min_le_right _ _) t_star hts_ab
    have hann := annular_free_L10_bound hCS_pos hfree ψ hE' hR₁ hNts_pos hη_star (sub_nonneg.mpr huv.le)
      (hψ ▸ hE_ab t_star hts_ab) (hψ ▸ hfreq_ts)
    have hU_le : ∫ τ in Icc (-(v - u)) (v - u), ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (s.u t_star) ξ) y‖ ^ 10 ≤ δ₀ := by
      rw [hψ]
      refine hann.trans ?_
      have hmid_le : 2 ^ 10 * (8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * ((v - u) * N t_star ^ 2)) ≤ δ₀ / 2 := by
        calc 2 ^ 10 * (8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * ((v - u) * N t_star ^ 2))
            ≤ 2 ^ 10 * (8 * 256 ^ 4 * R₁ ^ 22 * E' ^ 5 * ε₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔN_le (by positivity)) (by positivity)
          _ = δ₀ / 2 := by dsimp only [ε₀]; field_simp [hR₁_pos.ne', hE'.ne']
      linarith
    exact htwo l hl s u t_star v (ha.trans hu) hts_uv.1 hts_uv.2 (hv.trans hb) (hE_ab t_star hts_ab) hU_le
  have hL10_le := L10_le_of_int_Nsq_le s ha hb hε₀ hC₀ hstep n a b le_rfl hab le_rfl hN_cont hN_pos hS_le
  dsimp only [M] at hL10_M
  linarith

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H1_R1
