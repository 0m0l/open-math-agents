import OMAStatements.S_arxiv_2210_05851
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Guo-Wang-Zhang (arXiv:2210.05851)

We establish the foundational oscillatory-integral analytic infrastructure
(compact support, continuity, uniform L^infty bound, L^infty homogeneity,
bounded-frequency elimination, and exact L^{q_1} -> L^{q_2} Holder interpolation)
and reduce the conjecture to:

- `H1`: The two-dimensional Carleson-Sjolin / Hormander oscillatory integral theorem
  (`m = 1`, `4 < q`) for unit-bounded measurable inputs (without Bourgain's condition).
- `H2`: The higher-dimensional (`m >= 2`) restriction estimate under Bourgain's
  condition, restricted to unit-bounded measurable inputs, large frequencies `N >= N0`,
  and the near-critical exponent strip `2(m+1)/m < q <= 2(m+1)/m + 1`.
-/

namespace OMA.R_arxiv_2210_05851_R1

open MeasureTheory Set
open scoped ContDiff ENNReal
open OMA.S_arxiv_2210_05851
  (Space Domain unitDomain normal frequencyHessian along oscillatory)

def H1 : Prop :=
  ∀ (φ a : Domain 1 → ℝ),
    ContDiffOn ℝ ∞ φ (unitDomain 1) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain 1 →
    (∀ p ∈ unitDomain 1, normal φ p ≠ 0) →
    (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
    ∀ q : ℝ, 4 < q →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℝ), 1 ≤ N →
          ∀ f : Space 1 → ℂ,
            AEStronglyMeasurable f volume →
            (∀ z, ‖f z‖ ≤ 1) →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-2 / q))

def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (φ a : Domain m → ℝ),
    ContDiffOn ℝ ∞ φ (unitDomain m) →
    ContDiff ℝ ∞ a → tsupport a ⊆ unitDomain m →
    (∀ p ∈ unitDomain m, normal φ p ≠ 0) →
    (∀ p ∈ tsupport a, (along (normal φ) (frequencyHessian φ) p).det ≠ 0) →
    (∀ p ∈ unitDomain m, ∃ c : ℝ,
      along (normal φ) (along (normal φ) (frequencyHessian φ)) p =
        c • along (normal φ) (frequencyHessian φ) p) →
    ∀ q : ℝ, 2 * ((m : ℝ) + 1) / (m : ℝ) < q → q ≤ 2 * ((m : ℝ) + 1) / (m : ℝ) + 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℝ, 1 ≤ N0 ∧
        ∀ (N : ℝ), N0 ≤ N →
          ∀ f : Space m → ℂ,
            AEStronglyMeasurable f volume →
            (∀ z, ‖f z‖ ≤ 1) →
            eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
              ENNReal.ofReal (C * Real.rpow N (-((m : ℝ) + 1) / q))

lemma a_eq_zero_of_not_mem_unitDomain {m : ℕ} {a : Domain m → ℝ}
    (hsupp : tsupport a ⊆ unitDomain m) {p : Domain m} (hp : p ∉ unitDomain m) :
    a p = 0 := by
  exact image_eq_zero_of_notMem_tsupport (fun h => hp (hsupp h))

lemma exists_amplitude_bound {m : ℕ} {a : Domain m → ℝ}
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ unitDomain m) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : Domain m, |a p| ≤ M := by
  have hcomp_prod : IsCompact (Metric.closedBall (0 : Space (m + 1)) 1 ×ˢ
      Metric.closedBall (0 : Space m) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsub_closed : tsupport a ⊆ Metric.closedBall (0 : Space (m + 1)) 1 ×ˢ
      Metric.closedBall (0 : Space m) 1 :=
    hsupp.trans (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hcomp : IsCompact (tsupport a) :=
    hcomp_prod.of_isClosed_subset (isClosed_tsupport a) hsub_closed
  have hbdd : BddAbove ((fun p => |a p|) '' tsupport a) :=
    (hcomp.image ha.continuous.abs).bddAbove
  obtain ⟨M0, hM0⟩ := hbdd
  refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun p => ?_⟩
  by_cases hp : p ∈ tsupport a
  · exact le_trans (hM0 ⟨p, hp, rfl⟩) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

lemma oscillatory_eq_zero_of_not_mem_ball {m : ℕ} {φ a : Domain m → ℝ}
    (hsupp : tsupport a ⊆ unitDomain m) (N : ℝ) (f : Space m → ℂ)
    {x : Space (m + 1)} (hx : x ∉ Metric.ball (0 : Space (m + 1)) 1) :
    oscillatory φ a N f x = 0 := by
  unfold oscillatory
  have hzero : ∀ z : Space m,
      Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ) = 0 := by
    intro z
    have hnot : (x, z) ∉ unitDomain m := fun h => hx h.1
    rw [a_eq_zero_of_not_mem_unitDomain hsupp hnot]
    simp
  simp [hzero]

lemma norm_exp_phase (N φval : ℝ) :
    ‖Complex.exp (Complex.I * (N : ℂ) * (φval : ℂ))‖ = 1 := by
  have h : Complex.I * (N : ℂ) * (φval : ℂ) = ((N * φval : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma oscillatory_norm_le {m : ℕ} {φ a : Domain m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (haM : ∀ p : Domain m, |a p| ≤ M)
    (hsupp : tsupport a ⊆ unitDomain m) (N : ℝ) {f : Space m → ℂ}
    (hf_bdd : ∀ z : Space m, ‖f z‖ ≤ 1) (x : Space (m + 1)) :
    ‖oscillatory φ a N f x‖ ≤ M * (volume (Metric.ball (0 : Space m) 1)).toReal := by
  unfold oscillatory
  have hdom : Integrable
      ((Metric.ball (0 : Space m) 1).indicator (fun _ => M)) (volume : Measure (Space m)) :=
    (integrableOn_const (C := M) (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball
  have hpt : ∀ z : Space m,
      ‖Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)‖ ≤
        (Metric.ball (0 : Space m) 1).indicator (fun _ => M) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space m) 1
    · rw [Set.indicator_of_mem hz, norm_mul, norm_mul, norm_exp_phase, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      calc ‖f z‖ * |a (x, z)| ≤ 1 * M :=
            mul_le_mul (hf_bdd z) (haM (x, z)) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · have hnot : (x, z) ∉ unitDomain m := fun h => hz h.2
      rw [Set.indicator_of_notMem hz, a_eq_zero_of_not_mem_unitDomain hsupp hnot]
      simp
  calc ‖∫ z, Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)‖
      ≤ ∫ z, ‖Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (Metric.ball (0 : Space m) 1).indicator (fun _ => M) z := by
        by_cases hint : Integrable
            (fun z => ‖Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)‖)
            (volume : Measure (Space m))
        · exact integral_mono hint hdom hpt
        · rw [integral_undef hint]
          exact integral_nonneg (fun z => Set.indicator_nonneg (fun _ _ => hM) z)
    _ = M * (volume (Metric.ball (0 : Space m) 1)).toReal := by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
          Measure.real, mul_comm]

lemma oscillatory_eLpNorm_le_const {m : ℕ} {φ a : Domain m → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hsupp : tsupport a ⊆ unitDomain m) (N : ℝ) (f : Space m → ℂ)
    (hbound : ∀ x : Space (m + 1), ‖oscillatory φ a N f x‖ ≤ B)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (B * (volume (Metric.ball (0 : Space (m + 1)) 1)).toReal ^ (1 / q)) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, ENNReal.toReal_ofReal hq.le]
  have hpt : ∀ x : Space (m + 1),
      ‖oscillatory φ a N f x‖ₑ ^ q ≤
        (Metric.ball (0 : Space (m + 1)) 1).indicator
          (fun _ => (ENNReal.ofReal B) ^ q) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space (m + 1)) 1
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound x)
    · rw [Set.indicator_of_notMem hx, oscillatory_eq_zero_of_not_mem_ball hsupp N f hx,
        enorm_zero, ENNReal.zero_rpow_of_pos hq]
  have hvol_ne_top : volume (Metric.ball (0 : Space (m + 1)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  calc (∫⁻ x, ‖oscillatory φ a N f x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x, (Metric.ball (0 : Space (m + 1)) 1).indicator
          (fun _ => (ENNReal.ofReal B) ^ q) x) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = ((ENNReal.ofReal B) ^ q * volume (Metric.ball (0 : Space (m + 1)) 1)) ^ (1 / q) := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = ((ENNReal.ofReal B) ^ q) ^ (1 / q) *
          (volume (Metric.ball (0 : Space (m + 1)) 1)) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal B *
          (ENNReal.ofReal (volume (Metric.ball (0 : Space (m + 1)) 1)).toReal) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
          ENNReal.ofReal_toReal hvol_ne_top]
    _ = ENNReal.ofReal (B * (volume (Metric.ball (0 : Space (m + 1)) 1)).toReal ^ (1 / q)) := by
        rw [ENNReal.ofReal_mul hB,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]

lemma eLpNorm_rpow_interp {m : ℕ} (g : Space (m + 1) → ℂ)
    {q1 q2 B K : ℝ} (hq1 : 0 < q1) (hq12 : q1 ≤ q2)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hinf : ∀ x : Space (m + 1), ‖g x‖ ≤ B)
    (hlq1 : eLpNorm g (ENNReal.ofReal q1) volume ≤ ENNReal.ofReal K) :
    eLpNorm g (ENNReal.ofReal q2) volume ≤
      ENNReal.ofReal (B ^ (1 - q1 / q2) * K ^ (q1 / q2)) := by
  have hq2 : 0 < q2 := lt_of_lt_of_le hq1 hq12
  have hp1_0 : ENNReal.ofReal q1 ≠ 0 := (ENNReal.ofReal_pos.mpr hq1).ne'
  have hp1_top : ENNReal.ofReal q1 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp2_0 : ENNReal.ofReal q2 ≠ 0 := (ENNReal.ofReal_pos.mpr hq2).ne'
  have hp2_top : ENNReal.ofReal q2 ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp1_0 hp1_top, ENNReal.toReal_ofReal hq1.le] at hlq1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp2_0 hp2_top, ENNReal.toReal_ofReal hq2.le]
  have hint1 : ∫⁻ x, ‖g x‖ₑ ^ q1 ≤ (ENNReal.ofReal K) ^ q1 := by
    have hpow := ENNReal.rpow_le_rpow hlq1 hq1.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq1.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hsub_nonneg : 0 ≤ q2 - q1 := sub_nonneg.mpr hq12
  have hpt : ∀ x : Space (m + 1),
      ‖g x‖ₑ ^ q2 ≤ (ENNReal.ofReal B) ^ (q2 - q1) * ‖g x‖ₑ ^ q1 := by
    intro x
    have hadd : q2 = (q2 - q1) + q1 := by ring
    calc ‖g x‖ₑ ^ q2 = ‖g x‖ₑ ^ ((q2 - q1) + q1) := by exact congrArg (‖g x‖ₑ ^ ·) hadd
      _ = ‖g x‖ₑ ^ (q2 - q1) * ‖g x‖ₑ ^ q1 :=
        ENNReal.rpow_add_of_nonneg (x := ‖g x‖ₑ) (q2 - q1) q1 hsub_nonneg hq1.le
      _ ≤ (ENNReal.ofReal B) ^ (q2 - q1) * ‖g x‖ₑ ^ q1 := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        refine ENNReal.rpow_le_rpow ?_ hsub_nonneg
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hinf x)
  have h1sub : (q2 - q1) / q2 = 1 - q1 / q2 := by
    field_simp [hq2.ne']
  have h1sub_nonneg : 0 ≤ 1 - q1 / q2 := by
    rw [← h1sub]
    exact div_nonneg hsub_nonneg hq2.le
  calc (∫⁻ x, ‖g x‖ₑ ^ q2) ^ (1 / q2)
      ≤ (∫⁻ x, (ENNReal.ofReal B) ^ (q2 - q1) * ‖g x‖ₑ ^ q1) ^ (1 / q2) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = ((ENNReal.ofReal B) ^ (q2 - q1) * ∫⁻ x, ‖g x‖ₑ ^ q1) ^ (1 / q2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hsub_nonneg ENNReal.ofReal_ne_top)]
    _ ≤ ((ENNReal.ofReal B) ^ (q2 - q1) * (ENNReal.ofReal K) ^ q1) ^ (1 / q2) := by
        gcongr
    _ = ((ENNReal.ofReal B) ^ (q2 - q1)) ^ (1 / q2) * ((ENNReal.ofReal K) ^ q1) ^ (1 / q2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (ENNReal.ofReal B) ^ (1 - q1 / q2) * (ENNReal.ofReal K) ^ (q1 / q2) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div, mul_one_div, h1sub]
    _ = ENNReal.ofReal (B ^ (1 - q1 / q2) * K ^ (q1 / q2)) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _),
          ENNReal.ofReal_rpow_of_nonneg hB h1sub_nonneg,
          ENNReal.ofReal_rpow_of_nonneg hK (by positivity)]

lemma oscillatory_scale_from_unit {m : ℕ} {φ a : Domain m → ℝ} {N q D : ℝ}
    (hunit : ∀ g : Space m → ℂ, AEStronglyMeasurable g volume → (∀ z, ‖g z‖ ≤ 1) →
      eLpNorm (oscillatory φ a N g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal D)
    {f : Space m → ℂ} (hf : MemLp f ⊤ volume) :
    eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal D * eLpNorm f ⊤ volume := by
  by_cases hE0 : eLpNorm f ⊤ volume = 0
  · have hfae : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by simp)).mp hE0
    have hosc0 : oscillatory φ a N f = 0 := by
      funext x
      unfold oscillatory
      have hae : (fun z => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z *
          (a (x, z) : ℂ)) =ᵐ[volume] fun _ => (0 : ℂ) := by
        filter_upwards [hfae] with z hz
        simp [hz]
      rw [integral_congr_ae hae, integral_zero]
      rfl
    rw [hosc0, eLpNorm_zero]
    exact zero_le
  · have hE_ne_top : eLpNorm f ⊤ volume ≠ ⊤ := hf.eLpNorm_lt_top.ne
    have hM_pos : 0 < (eLpNorm f ⊤ volume).toReal :=
      ENNReal.toReal_pos hE0 hE_ne_top
    set M : ℝ := (eLpNorm f ⊤ volume).toReal
    have hE_eq : eLpNorm f ⊤ volume = ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal hE_ne_top).symm
    have hfae_le : ∀ᵐ z ∂(volume : Measure (Space m)), ‖f z‖ ≤ M := by
      have h1 := ae_le_eLpNormEssSup (f := f) (μ := (volume : Measure (Space m)))
      rw [← eLpNorm_exponent_top] at h1
      filter_upwards [h1] with z hz
      rw [hE_eq, ← ofReal_norm] at hz
      exact (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hz
    let g : Space m → ℂ := fun z => if ‖f z‖ ≤ M then ((M⁻¹ : ℝ) : ℂ) * f z else 0
    have hgf_ae : g =ᵐ[volume] fun z => ((M⁻¹ : ℝ) : ℂ) * f z := by
      filter_upwards [hfae_le] with z hz
      simp [g, hz]
    have hg_meas : AEStronglyMeasurable g volume :=
      (hf.aestronglyMeasurable.const_mul ((M⁻¹ : ℝ) : ℂ)).congr hgf_ae.symm
    have hg_bdd : ∀ z : Space m, ‖g z‖ ≤ 1 := by
      intro z
      dsimp only [g]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
        exact (inv_mul_le_iff₀ hM_pos).mpr (by simpa using h)
      · simp
    have hosc_eq : oscillatory φ a N f = fun x => (M : ℂ) • oscillatory φ a N g x := by
      funext x
      unfold oscillatory
      have hae : (fun z => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z *
          (a (x, z) : ℂ)) =ᵐ[volume]
          fun z => (M : ℂ) • (Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * g z *
            (a (x, z) : ℂ)) := by
        filter_upwards [hfae_le] with z hz
        simp only [g, if_pos hz, smul_eq_mul]
        have hMne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
        push_cast
        field_simp [hMne]
      rw [integral_congr_ae hae, integral_smul]
    calc eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume
        = eLpNorm (fun x => (M : ℂ) • oscillatory φ a N g x) (ENNReal.ofReal q) volume := by
          rw [hosc_eq]
      _ = ‖(M : ℂ)‖ₑ * eLpNorm (oscillatory φ a N g) (ENNReal.ofReal q) volume :=
          eLpNorm_const_smul (M : ℂ) (oscillatory φ a N g) (ENNReal.ofReal q) volume
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal D := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
          gcongr
          exact hunit g hg_meas hg_bdd
      _ = ENNReal.ofReal D * eLpNorm f ⊤ volume := by
          rw [mul_comm, hE_eq]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_05851.main := by
  intro hH1 hH2 m hm φ a hφ ha hsupp hnorm hcurv hbourg q hq
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hq4 : 4 < q := by
      have : (2 * ((1 : ℝ) + 1) / (1 : ℝ)) = 4 := by norm_num
      simpa [this] using hq
    obtain ⟨C, hC_pos, hC⟩ := hH1 φ a hφ ha hsupp hnorm hcurv q hq4
    refine ⟨C, hC_pos, fun N hN f hf => ?_⟩
    have hexp : -(((1 : ℕ) : ℝ) + 1) / q = -2 / q := by norm_num
    rw [hexp]
    exact oscillatory_scale_from_unit (fun g hg hgb => hC N hN g hg hgb) hf
  · have hm_ge2 : 2 ≤ m := hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hq_pos : 0 < q := by
      have hcrit_pos : 0 < 2 * ((m : ℝ) + 1) / (m : ℝ) := by positivity
      linarith
    set crit : ℝ := 2 * ((m : ℝ) + 1) / (m : ℝ)
    set q1 : ℝ := min q (crit + 1 / 2)
    have hq1_gt : crit < q1 := lt_min hq (by linarith)
    have hq1_le : q1 ≤ crit + 1 := le_trans (min_le_right _ _) (by linarith)
    have hq1_le_q : q1 ≤ q := min_le_left _ _
    have hq1_pos : 0 < q1 := lt_trans (by positivity) hq1_gt
    obtain ⟨C1, hC1_pos, N0, hN0_ge1, hH2_bound⟩ :=
      hH2 m hm_ge2 φ a hφ ha hsupp hnorm hcurv hbourg q1 hq1_gt hq1_le
    obtain ⟨M, hM_pos, haM⟩ := exists_amplitude_bound ha hsupp
    set vm : ℝ := (volume (Metric.ball (0 : Space m) 1)).toReal
    set vm1 : ℝ := (volume (Metric.ball (0 : Space (m + 1)) 1)).toReal
    have hvm_nonneg : 0 ≤ vm := ENNReal.toReal_nonneg
    have hvm1_nonneg : 0 ≤ vm1 := ENNReal.toReal_nonneg
    set B : ℝ := M * vm + 1
    have hB_pos : 0 < B := by positivity
    set C_large : ℝ := B ^ (1 - q1 / q) * C1 ^ (q1 / q)
    have hC_large_pos : 0 < C_large :=
      mul_pos (Real.rpow_pos_of_pos hB_pos _) (Real.rpow_pos_of_pos hC1_pos _)
    set C_small : ℝ :=
      (B * vm1 ^ (1 / q) + 1) * N0 ^ (((m : ℝ) + 1) / q)
    have hC_small_pos : 0 < C_small := by
      have hN0_pos : 0 < N0 := by linarith
      have h1 : 0 < B * vm1 ^ (1 / q) + 1 := by
        have := Real.rpow_nonneg hvm1_nonneg (1 / q)
        positivity
      exact mul_pos h1 (Real.rpow_pos_of_pos hN0_pos _)
    refine ⟨max C_large C_small, lt_of_lt_of_le hC_large_pos (le_max_left _ _),
      fun N hN f hf => ?_⟩
    have hN_pos : 0 < N := by linarith
    refine oscillatory_scale_from_unit (fun g hg hgb => ?_) hf
    have hginf : ∀ x : Space (m + 1), ‖oscillatory φ a N g x‖ ≤ B := by
      intro x
      have h1 := oscillatory_norm_le (φ := φ) hM_pos.le haM hsupp N hgb x
      linarith
    by_cases hNlarge : N0 ≤ N
    · have h1 := hH2_bound N hNlarge g hg hgb
      have hK_nonneg : 0 ≤ C1 * N ^ (-((m : ℝ) + 1) / q1) :=
        mul_nonneg hC1_pos.le (Real.rpow_nonneg hN_pos.le _)
      have h2 := eLpNorm_rpow_interp (oscillatory φ a N g) hq1_pos hq1_le_q
        hB_pos.le hK_nonneg hginf h1
      have hrpow_eq :
          B ^ (1 - q1 / q) * (C1 * N ^ (-((m : ℝ) + 1) / q1)) ^ (q1 / q) =
            C_large * N ^ (-((m : ℝ) + 1) / q) := by
        rw [Real.mul_rpow hC1_pos.le (Real.rpow_nonneg hN_pos.le _),
          ← Real.rpow_mul hN_pos.le]
        have hexp : -((m : ℝ) + 1) / q1 * (q1 / q) = -((m : ℝ) + 1) / q := by
          field_simp [hq1_pos.ne', hq_pos.ne']
        rw [hexp]
        ring
      rw [hrpow_eq] at h2
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)
    · have hNlt : N < N0 := not_le.mp hNlarge
      have h1 := oscillatory_eLpNorm_le_const hB_pos.le hsupp N g hginf hq_pos
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp_pos : 0 ≤ ((m : ℝ) + 1) / q := by positivity
      have hN_le_N0 : N ^ (((m : ℝ) + 1) / q) ≤ N0 ^ (((m : ℝ) + 1) / q) :=
        Real.rpow_le_rpow hN_pos.le hNlt.le hexp_pos
      have hinv : N ^ (((m : ℝ) + 1) / q) * N ^ (-((m : ℝ) + 1) / q) = 1 := by
        rw [← Real.rpow_add hN_pos]
        have : ((m : ℝ) + 1) / q + -((m : ℝ) + 1) / q = 0 := by ring
        rw [this, Real.rpow_zero]
      have hN0_prod : 1 ≤ N0 ^ (((m : ℝ) + 1) / q) * N ^ (-((m : ℝ) + 1) / q) := by
        calc (1 : ℝ) = N ^ (((m : ℝ) + 1) / q) * N ^ (-((m : ℝ) + 1) / q) := hinv.symm
          _ ≤ N0 ^ (((m : ℝ) + 1) / q) * N ^ (-((m : ℝ) + 1) / q) :=
            mul_le_mul_of_nonneg_right hN_le_N0 (Real.rpow_nonneg hN_pos.le _)
      have hbase_le : B * vm1 ^ (1 / q) ≤ B * vm1 ^ (1 / q) + 1 := by linarith
      have hbase_nonneg : 0 ≤ B * vm1 ^ (1 / q) + 1 := by
        have := Real.rpow_nonneg hvm1_nonneg (1 / q)
        positivity
      calc B * vm1 ^ (1 / q)
          ≤ (B * vm1 ^ (1 / q) + 1) * 1 := by linarith
        _ ≤ (B * vm1 ^ (1 / q) + 1) *
              (N0 ^ (((m : ℝ) + 1) / q) * N ^ (-((m : ℝ) + 1) / q)) :=
            mul_le_mul_of_nonneg_left hN0_prod hbase_nonneg
        _ = C_small * N ^ (-((m : ℝ) + 1) / q) := by ring
        _ ≤ max C_large C_small * N ^ (-((m : ℝ) + 1) / q) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)

end OMA.R_arxiv_2210_05851_R1
