import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H2.R1` of the one-sided small linear
Strichartz scattering step `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H2`.
Credit: @ssydyc2

- `H1` (Quartic gradient Strichartz bootstrap for the nonlinear remainder `v = u - U(· - t₀) u(t₀)`):
  on any subinterval `[t₀, T] ⊆ [-l, l]` with small `L^10` spacetime integral `≤ δ₁`, the
  `L^{10}_t L^{30/13}_x` gradient norm of `u(τ) - U(τ - t₀) u(t₀)` is bounded quartically by
  `C₁ * E(u(t₀))^5 * (∫_{t₀}^T ∫ |u|^{10})^4`.
- `H2` (Compact 3D `L^{10}` Sobolev inequality and free Schrödinger `L^2` / `L^{10}` integrability):
  `C^1` compactly supported functions satisfy the 3D `W^{1,30/13} ↪ L^{10}` Sobolev inequality, and
  for any Schwartz data `ψ`, `U(τ) ψ` is in `L^2_x` at each time and `τ ↦ ∫ |U(τ) ψ|^{10}` is
  integrable on `ℝ`.
- `main`: extends compact Sobolev to `v = u - U(· - t₀) u(t₀)` via smooth cutoffs, closes the
  quartic `L^{10}` continuity bootstrap on `[t₀, l]`, and deduces the backward direction on
  `[-l, t₀]` by time-reversal symmetry `u'(t, x) = conj(u(-t, x))`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-- Quartic `L^{10}_t L^{30/13}_x` gradient Strichartz bound for the nonlinear remainder
`u(τ) - U(τ - t₀) u(t₀)` on intervals with small `L^{10}` norm. -/
def H1 : Prop :=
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

/-- Compactly supported 3D `W^{1,30/13} ↪ L^{10}` Sobolev inequality together with `L^2` and
spacetime `L^{10}` integrability of the free Schrödinger evolution of Schwartz data. -/
def H2 : Prop :=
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

lemma one_sided_forward (h1 : H1) (h2 : H2) (E : ℝ) (hE : 0 < E) :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ∃ δ₀ > (0 : ℝ), ∃ C₀ > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ t₀ ∈ Icc (-l) l, NLSCritical.energy (s.u t₀) ≤ E + 1 →
        (∫ τ in Ici (0 : ℝ), ∫ y, ‖U τ (s.u t₀) y‖ ^ 10 ≤ δ₀) →
          ∫ τ in Icc t₀ l, ∫ y, ‖s.u τ y‖ ^ 10 ≤ C₀ := by
  intro R3 U
  obtain ⟨δ₁, hδ₁_pos, C₁, hC₁_pos, hgrad⟩ := h1
  obtain ⟨hsob_c, ⟨_, _, hfree⟩⟩ := h2
  set K_E : ℝ := 2 ^ 10 * 3 * 20 ^ 10 * C₁ * (E + 1) ^ 5
  have hKE_pos : 0 < K_E := by positivity
  set C₀ : ℝ := min δ₁ ((1 / (4 * K_E)) ^ (1 / 3 : ℝ))
  have hC₀_pos : 0 < C₀ := lt_min hδ₁_pos (rpow_pos_of_pos (by positivity) _)
  set δ₀ : ℝ := C₀ / (4 * 2 ^ 10)
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀_pos, C₀, hC₀_pos, fun l hl s t₀ ht₀ hE_le hU_small => ?_⟩
  by_cases heq : t₀ = l
  · subst heq
    have : ∫ τ in Icc t₀ t₀, ∫ y : R3, ‖s.u τ y‖ ^ 10 = 0 := by
      rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
    rw [this]; exact hC₀_pos.le
  have ht₀_lt : t₀ < l := lt_of_le_of_ne ht₀.2 heq
  by_contra hgt; push Not at hgt
  have hcont_seg : ContinuousOn (fun T : ℝ => ∫ τ in Icc t₀ T, ∫ y : R3, ‖s.u τ y‖ ^ 10) (Icc t₀ l) := by
    have hI : IntervalIntegrable (fun τ => ∫ x : R3, ‖s.u τ x‖ ^ 10) volume (-l) l :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr s.L10_loc
    have ht₀_u : t₀ ∈ uIcc (-l) l := by rw [uIcc_of_le (by linarith)]; exact ht₀
    have h1 := intervalIntegral.continuousOn_primitive_interval' hI ht₀_u
    rw [uIcc_of_le (by linarith)] at h1
    refine (h1.mono (Icc_subset_Icc ht₀.1 le_rfl)).congr fun T hT => ?_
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
  have hsub : Icc t₀ T ⊆ Icc (-l) l := Icc_subset_Icc ht₀.1 hT_icc.2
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
      ENNReal.ofReal (3 * 20 ^ 10 * C₁ * (E + 1) ^ 5 * C₀ ^ 4) := by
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
        ∑ _j : Fin 3, ENNReal.ofReal (C₁ * (E + 1) ^ 5 * C₀ ^ 4) :=
      Finset.sum_le_sum fun j _ => (hgrad l hl s t₀ T ht₀.1 hT_gt hT_icc.2 hT_le_δ₁ j).trans (ENNReal.ofReal_le_ofReal (by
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
        ∫⁻ σ in Ici (0 : ℝ), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) :=
      lintegral_mono_set fun σ hσ => hσ.1
    have hU_int_x : ∀ σ : ℝ, Integrable (fun x : R3 => ‖U σ (s.u t₀) x‖ ^ 10) volume := fun σ => by
      rw [hf₀]
      refine ((hU_L2 σ).const_mul (B₀ ^ 8)).mono'
        (((hU_cd σ).continuous.norm.pow 10)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖U σ f₀ x‖ ^ 10 = ‖U σ f₀ x‖ ^ 8 * ‖U σ f₀ x‖ ^ 2 := by ring
        _ ≤ B₀ ^ 8 * ‖U σ f₀ x‖ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB₀ σ x) 8) (sq_nonneg _)
    have hU_eq : ∫⁻ σ in Ici (0 : ℝ), ∫⁻ x : R3, ENNReal.ofReal (‖U σ (s.u t₀) x‖ ^ 10) =
        ENNReal.ofReal (∫ σ in Ici (0 : ℝ), ∫ x : R3, ‖U σ (s.u t₀) x‖ ^ 10) := by
      have hint_t : IntegrableOn (fun σ => ∫ x : R3, ‖U σ (s.u t₀) x‖ ^ 10) (Ici (0 : ℝ)) volume := by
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

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 E hE
  obtain ⟨δ₀, hδ₀, C₀, _, hfwd⟩ := one_sided_forward h1 h2 E hE
  refine ⟨δ₀, hδ₀, C₀, fun l hl s t₀ ht₀ hE_le => ⟨hfwd l hl s t₀ ht₀ hE_le, fun hbwd => ?_⟩⟩
  obtain ⟨s', hs'⟩ := revSolution_exists s
  obtain ⟨ψ, hψ⟩ := s.schwartz t₀ ht₀
  have hnt₀ : -t₀ ∈ Icc (-l) l := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hE' : NLSCritical.energy (s'.u (-t₀)) ≤ E + 1 := by
    have heq : NLSCritical.energy (s'.u (-t₀)) = NLSCritical.energy (s.u t₀) := by
      unfold NLSCritical.energy
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hdiff : DifferentiableAt ℝ (s.u t₀) x := by rw [hψ]; exact ψ.differentiableAt
      have hfun : s'.u (-t₀) = Complex.conjCLE ∘ s.u t₀ := by ext y; rw [hs']; simp
      have hfd : fderiv ℝ (s'.u (-t₀)) x = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (s.u t₀) x) := by
        rw [hfun]; exact (Complex.conjCLE.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have hnorm_j : ∀ j : Fin 3, ‖fderiv ℝ (s'.u (-t₀)) x (EuclideanSpace.single j 1)‖ =
          ‖fderiv ℝ (s.u t₀) x (EuclideanSpace.single j 1)‖ := fun j => by rw [hfd]; simp
      simp only [hnorm_j, hs', neg_neg, Complex.norm_conj]
    rw [heq]; exact hE_le
  have hU' : ∫ τ in Ici (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin 3), ‖FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (s'.u (-t₀)) ξ) y‖ ^ 10 ≤ δ₀ := by
    have heq_f : (fun τ : ℝ => ∫ y : EuclideanSpace ℝ (Fin 3), ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (s'.u (-t₀)) ξ) y‖ ^ 10) =
        fun τ => ∫ y : EuclideanSpace ℝ (Fin 3), ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (s.u t₀) ξ) y‖ ^ 10 := by
      ext τ; congr 1; ext y
      have h1 : s'.u (-t₀) = fun z => starRingEnd ℂ (ψ z) := by ext z; rw [hs', neg_neg, hψ]
      rw [h1, hψ, U_revU_norm ψ τ y]
    rw [heq_f]
    let G : ℝ → ℝ := fun τ => ∫ y : EuclideanSpace ℝ (Fin 3), ‖FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (s.u t₀) ξ) y‖ ^ 10
    have hchg : ∫ τ in Ici (0 : ℝ), G (-τ) = ∫ τ in Iic (0 : ℝ), G τ := by
      have h1 := integral_neg_eq_self (fun τ : ℝ => (Iic (0 : ℝ)).indicator G τ) (volume : Measure ℝ)
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic, ← h1]
      congr 1; ext τ
      by_cases hτ : τ ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hτ, indicator_of_mem (show -τ ∈ Iic (0 : ℝ) by rw [mem_Iic]; linarith [mem_Ici.mp hτ])]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show -τ ∉ Iic (0 : ℝ) by rw [mem_Iic]; intro h; exact hτ (mem_Ici.mpr (by linarith)))]
    exact hchg.le.trans hbwd
  have hres := hfwd l hl s' (-t₀) hnt₀ hE' hU'
  let H : ℝ → ℝ := fun τ => ∫ y : EuclideanSpace ℝ (Fin 3), ‖s.u τ y‖ ^ 10
  have hchg_s : ∫ τ in Icc (-l) t₀, H τ = ∫ τ in Icc (-t₀) l, ∫ y : EuclideanSpace ℝ (Fin 3), ‖s'.u τ y‖ ^ 10 := by
    have h1 := integral_neg_eq_self (fun τ : ℝ => (Icc (-l) t₀).indicator H τ) (volume : Measure ℝ)
    have hrhs : (fun τ : ℝ => ∫ y : EuclideanSpace ℝ (Fin 3), ‖s'.u τ y‖ ^ 10) = fun τ => H (-τ) := by
      ext τ; dsimp only [H]; congr 1; ext y; rw [hs']; simp
    rw [hrhs, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← h1]
    congr 1; ext τ
    by_cases hτ : τ ∈ Icc (-t₀) l
    · rw [indicator_of_mem hτ, indicator_of_mem (show -τ ∈ Icc (-l) t₀ from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (show -τ ∉ Icc (-l) t₀ from fun h => hτ ⟨by linarith [h.2], by linarith [h.1]⟩)]
  exact hchg_s.le.trans hres

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H2_R1
