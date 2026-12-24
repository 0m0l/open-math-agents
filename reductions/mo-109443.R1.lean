import OMAStatements.S_mo_109443
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Credit: @bigdegenenergy.
The Gaussian summation is separated from the Fourier evaluations. The Abel
limit on Schwartz functions is common to all three formulas; the remaining
local limits can therefore be matched to it by uniqueness.
-/

namespace OMA.R_mo_109443_R1

open OMA.S_mo_109443
open Filter MeasureTheory Set
open scoped SchwartzMap Topology InnerProductSpace FourierTransform

noncomputable section

/-- The Gamma factors cancel in every positive dimension at quadratic power.
The summation also holds at nonzero purely imaginary damping parameters. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (z : ℂ), z ≠ 0 → ∀ r : ℝ,
    HasSum (fun k : ℕ => radialTermAbove n 2 z r k)
      ((1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ) *
        z ^ (-((n : ℝ) / 2 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) ^ 2 / (4 * z)))

/-- The Fourier evaluation and the local Abel limit for the closed Gaussian formula. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    let G := fun (z : ℂ) (r : ℝ) =>
      (1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ) *
        z ^ (-((n : ℝ) / 2 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) ^ 2 / (4 * z))
    (∀ (z : ℂ), 0 < z.re → ∀ x : Space n,
      G z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 2 z ξ) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ φ : 𝓢(Space n, ℂ), HasCompactSupport φ →
      Tendsto (fun ε : ℝ => ∫ x : Space n, G ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
        (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n, G (-Complex.I * (t : ℂ)) ‖x‖ * φ x)))

/-- The complex Poisson formula for linear power. -/
def H3 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (z : ℂ), 0 < z.re → ∀ x : Space n,
    poissonKernel n z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ

/-- Summation of the two nonclassical series and their local Abel limits. -/
def H4 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : ℝ), 0 < q → q ≠ 1 → q ≠ 2 →
    (∀ (z : ℂ), 0 < z.re → ∀ x : Space n, q < 1 → x ≠ 0 →
      HasSum (fun k : ℕ => radialTermBelow n q z ‖x‖ (k + 1))
        ((1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)) ∧
    (∀ (z : ℂ), 0 < z.re → ∀ x : Space n, 1 < q →
      HasSum (fun k : ℕ => radialTermAbove n q z ‖x‖ k)
        ((1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ φ : 𝓢(Space n, ℂ), HasCompactSupport φ →
      (q < 1 → 0 ∉ tsupport φ) →
      Tendsto (fun ε : ℝ => ∫ x : Space n,
        explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
        (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n,
          explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)))

lemma gaussianSeries : H1 := by
  intro n hn z hz r
  let c : ℂ := (1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ)
  let a : ℂ := ((n : ℝ) / 2 : ℝ)
  let w : ℂ := -(r : ℂ) ^ 2 / (4 * z)
  change HasSum _ (c * z ^ (-a) * Complex.exp w)
  have h := (NormedSpace.expSeries_div_hasSum_exp w).mul_left (c * z ^ (-a))
  rw [Complex.exp_eq_exp_ℂ]
  have hterm (k : ℕ) : radialTermAbove n 2 z r k =
      c * z ^ (-a) * (w ^ k / (k.factorial : ℂ)) := by
    have ha : ((n : ℝ) + 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 + k := by ring
    have hg : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 := by
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      exact (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hc : (2 : ℝ) / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * 2) =
        1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) := by ring
    simp only [radialTermAbove, ha, hc, mul_div_mul_right _ _ hg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_natCast,
      Complex.ofReal_add, Complex.ofReal_ofNat, neg_add_rev]
    have hbase : (1 : ℂ) / (2 ^ n * (Real.pi ^ ((n : ℝ) / 2) : ℝ)) = c := by
      dsimp [c]
      push_cast <;> rfl
    have ha' : (n : ℂ) / 2 = a := by
      dsimp [a]
      push_cast <;> rfl
    rw [Complex.ofReal_one, hbase, ha', Complex.cpow_add _ _ hz, Complex.cpow_neg,
      Complex.cpow_natCast]
    have hw : w = (-(r : ℂ) ^ 2 / 4) * z⁻¹ := by dsimp [w]; ring
    rw [hw, mul_pow, inv_pow]
    ring
  simpa only [hterm] using h

private lemma re_shift (ε t : ℝ) : ((ε : ℂ) - Complex.I * (t : ℂ)).re = ε := by
  simp [Complex.sub_re, Complex.mul_re]

private lemma multiplier_continuous {n : ℕ} {q : ℝ} (hq : 0 < q) (z : ℂ) :
    Continuous (dampedMultiplier (n := n) q z) := by
  unfold dampedMultiplier
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr hq.le))))

private lemma multiplier_norm {n : ℕ} (q : ℝ) (z : ℂ) (ξ : Space n) :
    ‖dampedMultiplier q z ξ‖ = Real.exp (-z.re * ‖ξ‖ ^ q) := by
  simp [dampedMultiplier, Complex.norm_exp, Complex.mul_re]

private lemma multiplier_integrable {n : ℕ} [Nontrivial (Space n)] {q : ℝ}
    (hq : 0 < q) {z : ℂ} (hz : 0 < z.re) :
    Integrable (dampedMultiplier (n := n) q z) := by
  apply Integrable.mono' (g := fun ξ : Space n => Real.exp (-z.re * ‖ξ‖ ^ q))
  · apply (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun y : ℝ => Real.exp (-z.re * y ^ q))).mpr
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := ((Module.finrank ℝ (Space n) - 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) hq hz
    simpa only [Real.rpow_natCast, smul_eq_mul] using h
  · exact (multiplier_continuous hq z).aestronglyMeasurable
  · exact Eventually.of_forall (fun ξ => (multiplier_norm q z ξ).le)

private lemma test_transform_integrable {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    Integrable (fun ξ : Space n => ∫ x : Space n, inversePhase x ξ * φ x) := by
  have h (ξ : Space n) :
      (∫ x : Space n, inversePhase x ξ * φ x) = (𝓕⁻ φ) ((1 / (2 * Real.pi)) • ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      have hp : 2 * Real.pi ≠ 0 := by positivity
      simp only [inversePhase, real_inner_smul_right, smul_eq_mul]
      congr 2
      rw [show 2 * Real.pi * (1 / (2 * Real.pi) * ⟪x, ξ⟫_ℝ) = ⟪x, ξ⟫_ℝ by field_simp]
      exact mul_comm _ _
  simp_rw [h]
  exact (𝓕⁻ φ).integrable.comp_smul (by positivity)

private lemma damped_pair_eq {n : ℕ} [Nontrivial (Space n)] {q : ℝ} (hq : 0 < q)
    {z : ℂ} (hz : 0 < z.re) (φ : 𝓢(Space n, ℂ))
    (he : ∀ x : Space n, x ≠ 0 → explicitKernel n q z ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) :
    (∫ x : Space n, explicitKernel n q z ‖x‖ * φ x) =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n,
        dampedMultiplier q z ξ * ∫ x : Space n, inversePhase x ξ * φ x := by
  let d := dampedMultiplier (n := n) q z
  let c : ℂ := (1 / (2 * Real.pi) ^ n : ℝ)
  have hi : Integrable (Function.uncurry (fun (x ξ : Space n) => inversePhase x ξ * d ξ * φ x))
      ((volume : Measure (Space n)).prod volume) := by
    apply Integrable.mono' (φ.integrable.mul_prod (multiplier_integrable hq hz)).norm
    · change AEStronglyMeasurable (fun p : Space n × Space n =>
          inversePhase p.1 p.2 * d p.2 * φ p.1) _
      have hp : Continuous (fun p : Space n × Space n => inversePhase p.1 p.2) := by
        unfold inversePhase
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)))
      exact ((hp.mul ((multiplier_continuous hq z).comp continuous_snd)).mul
        (φ.continuous.comp continuous_fst)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        simp only [Function.uncurry, norm_mul, inversePhase, Complex.norm_exp_I_mul_ofReal,
          one_mul]
        rw [mul_comm]
  change (∫ x : Space n, explicitKernel n q z ‖x‖ * φ x) =
    c * ∫ ξ : Space n, d ξ * ∫ x : Space n, inversePhase x ξ * φ x
  calc
    _ = ∫ x : Space n, (c * ∫ ξ : Space n, inversePhase x ξ * d ξ) * φ x := by
      apply integral_congr_ae
      filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
      rw [he x hx]
    _ = c * ∫ x : Space n, ∫ ξ : Space n, inversePhase x ξ * d ξ * φ x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change (c * ∫ ξ : Space n, inversePhase x ξ * d ξ) * φ x =
        c * ∫ ξ : Space n, inversePhase x ξ * d ξ * φ x
      rw [integral_mul_const, mul_assoc]
    _ = _ := by
      rw [integral_integral_swap hi]
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      change (∫ x : Space n, inversePhase x ξ * d ξ * φ x) =
        d ξ * ∫ x : Space n, inversePhase x ξ * φ x
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

private lemma abel_of_fourier {n : ℕ} [Nontrivial (Space n)] {q : ℝ} (hq : 0 < q)
    (he : ∀ (z : ℂ), 0 < z.re → ∀ x : Space n, x ≠ 0 → explicitKernel n q z ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)
    (t : ℝ) (φ : 𝓢(Space n, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ)) := by
  let g := fun ξ : Space n => ∫ x : Space n, inversePhase x ξ * φ x
  have hg : Integrable g := test_transform_integrable φ
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[Ioi (0 : ℝ)] 0) (μ := (volume : Measure (Space n)))
    (F := fun ε ξ => dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ * g ξ)
    (f := fun ξ => dampedMultiplier q (-Complex.I * (t : ℂ)) ξ * g ξ)
    (fun ξ => ‖g ξ‖)
    (Eventually.of_forall fun ε => (multiplier_continuous hq _).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Ioi (0 : ℝ))
      exact Eventually.of_forall fun ξ => by
        rw [norm_mul, multiplier_norm, re_shift]
        apply mul_le_of_le_one_left (norm_nonneg _)
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (le_of_lt hε)) (Real.rpow_nonneg (norm_nonneg _) _)))
    hg.norm
    (Eventually.of_forall fun ξ => by
      have hc : Continuous (fun ε : ℝ =>
          dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ * g ξ) := by
        unfold dampedMultiplier
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.sub continuous_const).neg.mul continuous_const)).mul
          continuous_const
      have hc' := hc.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
      unfold ContinuousWithinAt at hc'
      simpa using hc')
  unfold boundaryPair
  apply (tendsto_const_nhds.mul hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Ioi (0 : ℝ))
  have hz : 0 < ((ε : ℂ) - Complex.I * (t : ℂ)).re := by rwa [re_shift]
  exact (damped_pair_eq hq hz φ (he _ hz)).symm

private lemma imaginary_damping_ne_zero {t : ℝ} (ht : t ≠ 0) :
    -Complex.I * (t : ℂ) ≠ 0 := by
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast ht)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_109443.main := by
  intro h₁ h₂ h₃ h₄ n hn α hα
  dsimp only
  let q : ℝ := 2 * α
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  have hq : 0 < q := by dsimp [q]; positivity
  letI : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let G := fun (z : ℂ) (r : ℝ) =>
    (1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ) *
      z ^ (-((n : ℝ) / 2 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) ^ 2 / (4 * z))
  have hG (z : ℂ) (hz : z ≠ 0) (r : ℝ) : explicitKernel n 2 z r = G z r := by
    rw [explicitKernel, if_neg (by norm_num : ¬(2 : ℝ) < 1),
      if_neg (by norm_num : (2 : ℝ) ≠ 1)]
    exact (h₁ n hn z hz r).tsum_eq
  have hlo (z : ℂ) (hz : 0 < z.re) (x : Space n) (h : q < 1) (hx : x ≠ 0) :=
    (h₄ n hn q hq h.ne (by linarith)).1 z hz x h hx
  have hhi (z : ℂ) (hz : 0 < z.re) (x : Space n) (h : 1 < q) (h' : q ≠ 2) :=
    (h₄ n hn q hq h.ne' h').2.1 z hz x h
  have he (z : ℂ) (hz : 0 < z.re) (x : Space n) (hx : 1 ≤ q ∨ x ≠ 0) :
      explicitKernel n q z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ := by
    rcases lt_trichotomy q 1 with h | h | h
    · rw [explicitKernel, if_pos h]
      exact (hlo z hz x h (hx.resolve_left (not_le_of_gt h))).tsum_eq
    · simp only [h, explicitKernel, lt_irrefl, if_false, if_true]
      exact h₃ n hn z hz x
    · by_cases hq2 : q = 2
      · rw [hq2, hG z (by rintro rfl; simpa using hz)]
        exact (h₂ n hn).1 z hz x
      · rw [explicitKernel, if_neg h.not_gt, if_neg h.ne']
        exact (hhi z hz x h hq2).tsum_eq
  have ha := abel_of_fourier hq (fun z hz x hx => he z hz x (Or.inr hx))
  refine ⟨?_, ?_, he, ha, ?_⟩
  · intro z hz x h hx
    exact (hlo z hz x h hx).summable
  · intro z hz x h
    by_cases hq2 : q = 2
    · change Summable (fun k : ℕ => radialTermAbove n q z ‖x‖ k)
      rw [hq2]
      exact (h₁ n hn z (by rintro rfl; simpa using hz) ‖x‖).summable
    · exact (hhi z hz x h hq2).summable
  · intro t ht φ hφ hq1 hφ0
    change boundaryPair q t φ = ∫ x : Space n,
      explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x
    have : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    apply tendsto_nhds_unique (ha t φ)
    by_cases hq2 : q = 2
    · rw [hq2]
      simp_rw [hG _ (imaginary_damping_ne_zero ht)]
      apply ((h₂ n hn).2 t ht φ hφ).congr'
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Ioi (0 : ℝ))
      have hz : ((ε : ℂ) - Complex.I * (t : ℂ)) ≠ 0 := by
        intro hh
        have hh' := congrArg Complex.re hh
        rw [re_shift, Complex.zero_re] at hh'
        exact (ne_of_gt hε) hh'
      simp_rw [hG _ hz]
      rfl
    · exact (h₄ n hn q hq hq1 hq2).2.2 t ht φ hφ hφ0

end

end OMA.R_mo_109443_R1
