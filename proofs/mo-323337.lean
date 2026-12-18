import OMAStatements.S_mo_323337
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Proof of mo-323337 — Example in $L^p_s$-Sobolev spaces.

For every dimension `d ≥ 1`, we take `s₁ = 2` and `p = 4`, and construct a tempered distribution
`f ∈ L^4_2(ℝ^d) ∩ L^2(ℝ^d)` such that `f ∉ H^s(ℝ^d)` for every `0 < s < 1/2` (in fact for every
`s > 0`).

Construction:
Let `η ∈ 𝓢(ℝ^d, ℂ)` be a fixed real-valued nonnegative `ContDiffBump` supported in `closedBall 0 (1/2)`
and equal to `1` on `closedBall 0 (1/4)`. For `m : ℕ`, set
  `R_m = 2^(12(m+1))`,  `λ_m = 2^(m+1)`,  `ξ_m = λ_m e₀`,  `a_m = (m+1)^(-2) R_m^(-d/2)`,
  `fHat_m(ξ) = a_m R_m^d η(R_m (ξ - ξ_m))`,  `fTerm_m = 𝓕⁻ fHat_m ∈ 𝓢(ℝ^d, ℂ)`,
  `gTerm_m = besselPotential 2 fTerm_m = 𝓕⁻[(1 + ‖·‖^2) fHat_m] ∈ 𝓢(ℝ^d, ℂ)`.

1. By exact affine scaling of `𝓕⁻`,
   `fTerm_m(x) = a_m e^{2π i ⟨ξ_m, x⟩} (𝓕⁻ η)(R_m⁻¹ x)`,
   so `‖fTerm_m‖_{L^2} = a_m R_m^{d/2} ‖𝓕⁻ η‖_{L^2} = ‖𝓕⁻ η‖_{L^2} / (m+1)^2`,
   which is summable in `Lp ℂ 2 volume` to a limit `fL2`, giving `f := (fL2 : 𝓢') ∈ L^2`.
2. Expanding `1 + ‖ξ_m + u/R_m‖^2 = (1 + λ_m^2) + (2 λ_m / R_m) ⟨u, e₀⟩ + R_m^(-2) ‖u‖^2`
   expresses `gTerm_m` as a linear combination of the three fixed rescaled Schwartz functions
   `𝓕⁻ η₀, 𝓕⁻ η₁, 𝓕⁻ η₂`, giving
   `‖gTerm_m‖_{L^4} ≤ C a_m λ_m^2 R_m^{d/4} = C (m+1)^(-2) 2^((2 - 3d)(m+1)) ≤ C / (m+1)^2`,
   which is summable in `Lp ℂ 4 volume` to `gL4`. By continuity of `besselPotential 2` and
   `Lp.toTemperedDistributionCLM`, `besselPotential 2 f = gL4`, so `f ∈ L^4_2`.
3. For any `s > 0`, if `f ∈ H^s`, then `smulLeftCLM ⟨·⟩^s (𝓕 f) = h ∈ Lp ℂ 2`. Testing on the
   unit-`L^2`-scaled bump `ψ_k(ξ) = R_k^{d/2} η(R_k (ξ - ξ_k))` gives an upper bound
   `≤ ‖η‖_{L^2} ‖h‖_{L^2}` (uniform in `k`) by Cauchy–Schwarz, whereas positivity of all terms
   `fHat_m ≥ 0` yields a lower bound `≥ vol(B_{1/4}) (2^s)^k / (k+1)^2 → +∞`, contradiction.
-/

namespace OMA.P_mo_323337

open MeasureTheory TemperedDistribution FourierTransform ENNReal Set Filter
open scoped Real InnerProductSpace SchwartzMap Topology

/-- Exact affine shift-and-scale identity for the inverse Fourier transform on `EuclideanSpace`. -/
private lemma fourierInv_shiftScale {d : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {r : ℝ} (hr : 0 < r) (ξ₀ x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ (fun u : EuclideanSpace ℝ (Fin d) =>
      ((r ^ d : ℝ) : ℂ) * ψ (r • (u - ξ₀))) x =
      Complex.exp ((↑(2 * π * inner ℝ ξ₀ x) * Complex.I)) * (𝓕⁻ ψ) (r⁻¹ • x) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [Real.fourierInv_eq', SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  rw [← integral_add_right_eq_self _ ξ₀]
  have h1 : ∀ u : E,
      Complex.exp (↑(2 * π * inner ℝ (u + ξ₀) x) * Complex.I) •
        (((r ^ d : ℝ) : ℂ) * ψ (r • (u + ξ₀ - ξ₀))) =
      (Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) * ((r ^ d : ℝ) : ℂ)) *
        (Complex.exp (↑(2 * π * inner ℝ (r • u) (r⁻¹ • x)) * Complex.I) • ψ (r • u)) := by
    intro u
    rw [add_sub_cancel_right]
    simp only [smul_eq_mul]
    have hinner : inner ℝ (r • u) (r⁻¹ • x) = inner ℝ u x := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hinner, inner_add_left]
    have hexp : Complex.exp (↑(2 * π * (inner ℝ u x + inner ℝ ξ₀ x)) * Complex.I) =
        Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) *
        Complex.exp (↑(2 * π * inner ℝ u x) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [h1]
  rw [integral_const_mul]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun v : E => Complex.exp (↑(2 * π * inner ℝ v (r⁻¹ • x)) * Complex.I) • ψ v)
    r (hR := hr.le)
  rw [hscale, finrank_euclideanSpace_fin]
  rw [Complex.real_smul]
  have hrpow : (r ^ d : ℝ) ≠ 0 := pow_ne_zero d hr.ne'
  have hcancel : ((r ^ d : ℝ) : ℂ) * (((r ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hrpow, Complex.ofReal_one]
  calc (Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) * ((r ^ d : ℝ) : ℂ)) *
        ((((r ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ v : E, Complex.exp (↑(2 * π * inner ℝ v (r⁻¹ • x)) * Complex.I) • ψ v)
      = Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) *
          (((r ^ d : ℝ) : ℂ) * (((r ^ d)⁻¹ : ℝ) : ℂ)) *
          ∫ v : E, Complex.exp (↑(2 * π * inner ℝ v (r⁻¹ • x)) * Complex.I) • ψ v := by ring
    _ = Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) *
          ∫ v : E, Complex.exp (↑(2 * π * inner ℝ v (r⁻¹ • x)) * Complex.I) • ψ v := by
        rw [hcancel, mul_one]

/-- Build a compactly supported Schwartz function `u ↦ ψ (r • (u - ξ₀))` from a compactly
supported Schwartz function `ψ`. -/
private noncomputable def shiftScaleSchwartz {d : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hcs : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ))
    {r : ℝ} (hr : 0 < r) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.subRight ξ₀).trans (Homeomorph.smul (Units.mk0 r hr.ne'))
  have hcs' : HasCompactSupport (fun u => ψ (r • (u - ξ₀))) := by
    have heq : (⇑ψ ∘ ⇑e) = fun u => ψ (r • (u - ξ₀)) := by
      funext u; rfl
    exact heq ▸ hcs.comp_homeomorph e
  have hcd' : ContDiff ℝ (⊤ : ℕ∞) (fun u : EuclideanSpace ℝ (Fin d) => ψ (r • (u - ξ₀))) :=
    (ψ.smooth (⊤ : ℕ∞)).comp ((contDiff_id.sub contDiff_const).const_smul r)
  hcs'.toSchwartzMap hcd'

private lemma shiftScaleSchwartz_apply {d : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hcs : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ))
    {r : ℝ} (hr : 0 < r) (ξ₀ u : EuclideanSpace ℝ (Fin d)) :
    shiftScaleSchwartz ψ hcs hr ξ₀ u = ψ (r • (u - ξ₀)) := rfl

/-- `L^p` norm of a rescaled and modulated Schwartz function `x ↦ c * e^{2π i ⟨ξ₀, x⟩} F (r⁻¹ • x)`. -/
private lemma eLpNorm_comp_inv_smul_le {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {r : ℝ} (hr : 0 < r) :
    (∫ x : EuclideanSpace ℝ (Fin d), ‖F (r⁻¹ • x)‖ ^ p.toReal) ^ p.toReal⁻¹ =
      r ^ ((d : ℝ) / p.toReal) * ‖F.toLp p‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
    (fun x : E => ‖F x‖ ^ p.toReal) hr.le
  rw [hsc, finrank_euclideanSpace_fin, smul_eq_mul]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hnn : 0 ≤ ∫ x : E, ‖F x‖ ^ p.toReal := integral_nonneg (fun _ => by positivity)
  rw [Real.mul_rpow (pow_nonneg hr.le d) hnn, ← Real.rpow_natCast r d,
    ← Real.rpow_mul hr.le, ← div_eq_mul_inv, SchwartzMap.norm_toLp' hp0 hp_top]

/-- `L^2` norm of `x ↦ ψ (r • (x - ξ₀))` scales by `r^(-d/2)`. -/
private lemma norm_toLp_two_shiftScale {d : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hcs : HasCompactSupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ))
    {r : ℝ} (hr : 0 < r) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ‖(shiftScaleSchwartz ψ hcs hr ξ₀).toLp 2‖ = r ^ (-(d : ℝ) / 2) * ‖ψ.toLp 2‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num),
    SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, shiftScaleSchwartz_apply]
  have hshift : (∫ x : E, ‖ψ (r • (x - ξ₀))‖ ^ (2 : ℝ)) = ∫ x : E, ‖ψ (r • x)‖ ^ (2 : ℝ) := by
    rw [← integral_add_right_eq_self (fun x : E => ‖ψ (r • (x - ξ₀))‖ ^ (2 : ℝ)) ξ₀]
    simp only [add_sub_cancel_right]
  rw [hshift]
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun x : E => ‖ψ x‖ ^ (2 : ℝ)) r (hR := hr.le)
  rw [hsc, finrank_euclideanSpace_fin, smul_eq_mul]
  have hnn : 0 ≤ ∫ x : E, ‖ψ x‖ ^ (2 : ℝ) := integral_nonneg (fun _ => by positivity)
  rw [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg hr.le d)) hnn]
  congr 1
  rw [← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
  ring_nf

/-- Exponential beats quadratic: for `1 < b`, `b ^ k / (k + 1)^2` is unbounded as `k → ∞`. -/
private lemma exists_pow_div_sq_gt {b : ℝ} (hb : 1 < b) (M : ℝ) :
    ∃ k : ℕ, M < b ^ k / ((k + 1 : ℝ) ^ 2) := by
  set δ : ℝ := b - 1 with hδ_def
  have hδ : 0 < δ := by linarith
  -- For n = k + 3, (δ + 1)^n ≥ C(n, 3) δ^3 = (k+1)(k+2)(k+3)/6 * δ^3
  have hbinom : ∀ k : ℕ, ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) / 6 * δ ^ 3 ≤ b ^ (k + 3) := by
    intro k
    have h1 : b = δ + 1 := by linarith
    rw [h1, add_pow δ (1 : ℝ) (k + 3)]
    have hmem : (3 : ℕ) ∈ Finset.range (k + 3 + 1) := Finset.mem_range.mpr (by omega)
    have hle : δ ^ 3 * (1 : ℝ) ^ (k + 3 - 3) * ((k + 3).choose 3 : ℝ) ≤
        ∑ i ∈ Finset.range (k + 3 + 1), δ ^ i * (1 : ℝ) ^ (k + 3 - i) * ((k + 3).choose i : ℝ) :=
      Finset.single_le_sum (f := fun i => δ ^ i * (1 : ℝ) ^ (k + 3 - i) * ((k + 3).choose i : ℝ))
        (fun i _ => by positivity) hmem
    have hchoose : ((k + 3).choose 3 : ℝ) = ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) / 6 := by
      have hnat : 6 * (k + 3).choose 3 = (k + 1) * (k + 2) * (k + 3) := by
        have h3 : (k + 3).choose 3 = (k + 3).descFactorial 3 / 6 := by
          rw [Nat.choose_eq_descFactorial_div_factorial]; rfl
        have hdvd : 6 ∣ (k + 3).descFactorial 3 := Nat.factorial_dvd_descFactorial (k + 3) 3
        rw [h3, Nat.mul_div_cancel' hdvd]
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
        rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
        ring
      have hreal : (6 : ℝ) * ((k + 3).choose 3 : ℝ) = (k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [one_pow, mul_one, hchoose] at hle
    linarith [show ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) / 6 * δ ^ 3 =
      δ ^ 3 * (((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) / 6) by ring]
  -- Pick k0 with (k0 + 1) * δ^3 / 24 > max M 0 + 1
  obtain ⟨k0, hk0⟩ := exists_nat_gt (24 * (max M 0 + 1) / δ ^ 3 + 2)
  refine ⟨k0 + 3, ?_⟩
  have hcast : ((k0 + 3 : ℕ) : ℝ) + 1 = (k0 : ℝ) + 4 := by push_cast; ring
  rw [hcast]
  have hden_pos : 0 < ((k0 : ℝ) + 4) ^ 2 := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hk0_ge : (2 : ℝ) ≤ (k0 : ℝ) := by
    have : 0 ≤ 24 * (max M 0 + 1) / δ ^ 3 := by positivity
    linarith
  have h1 := hbinom k0
  have h3 : ((k0 : ℝ) + 4) ^ 2 ≤ 4 * (((k0 : ℝ) + 2) * ((k0 : ℝ) + 3)) := by
    nlinarith
  have h4 : M * ((k0 : ℝ) + 4) ^ 2 ≤ (max M 0 + 1) * (4 * (((k0 : ℝ) + 2) * ((k0 : ℝ) + 3))) := by
    have hM : M ≤ max M 0 + 1 := by linarith [le_max_left M 0]
    have hnn : 0 ≤ max M 0 + 1 := by linarith [le_max_right M 0]
    exact (mul_le_mul_of_nonneg_right hM hden_pos.le).trans (mul_le_mul_of_nonneg_left h3 hnn)
  have h5 : 24 * (max M 0 + 1) < ((k0 : ℝ) + 1) * δ ^ 3 := by
    have hlt : 24 * (max M 0 + 1) / δ ^ 3 < (k0 : ℝ) + 1 := by linarith
    exact (div_lt_iff₀ (pow_pos hδ 3)).mp hlt
  have h6 : (max M 0 + 1) * (4 * (((k0 : ℝ) + 2) * ((k0 : ℝ) + 3))) <
      (((k0 : ℝ) + 1) * ((k0 : ℝ) + 2) * ((k0 : ℝ) + 3)) / 6 * δ ^ 3 := by
    have hpos_prod : 0 < ((k0 : ℝ) + 2) * ((k0 : ℝ) + 3) := by positivity
    have := mul_lt_mul_of_pos_right h5 hpos_prod
    linarith
  linarith

/-- Helper computing `MemLp` and exact `L^4` norm of a rescaled modulated Schwartz function. -/
private lemma scaled_mod_L4_norm {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    {a_m c r : ℝ} (ha : 0 < a_m) (hc : 0 ≤ c) (hr : 0 < r)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    let G : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
      (a_m : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξ₀ x) * Complex.I) *
        ((c : ℂ) * F (r⁻¹ • x))
    MemLp G 4 volume ∧
    ENNReal.toReal (eLpNorm G 4 volume) = a_m * c * r ^ ((d : ℝ) / 4) * ‖F.toLp 4‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have h4_0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  intro G
  have hcont : Continuous G := by
    refine (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.inner continuous_id))).mul
        continuous_const))).mul
      (continuous_const.mul (F.continuous.comp (continuous_id.const_smul r⁻¹)))
  have hpt : ∀ x : E, ‖G x‖ = (a_m * c) * ‖F (r⁻¹ • x)‖ := fun x => by
    dsimp [G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg hc,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc]
  have hsc_int : Integrable (fun x : E => ‖F (r⁻¹ • x)‖ ^ (4 : ℝ)) volume := by
    have hF4 : Integrable (fun x : E => ‖F x‖ ^ (4 : ℝ)) volume := by
      have hm := (F.memLp 4 volume).integrable_norm_rpow h4_0 h4_top
      simpa [ENNReal.toReal_ofNat] using hm
    exact hF4.comp_smul (inv_ne_zero hr.ne')
  have hG_int : Integrable (fun x : E => ‖G x‖ ^ (4 : ℝ)) volume := by
    have : (fun x : E => ‖G x‖ ^ (4 : ℝ)) = fun x => (a_m * c) ^ (4 : ℝ) * ‖F (r⁻¹ • x)‖ ^ (4 : ℝ) := by
      funext x; rw [hpt x, Real.mul_rpow (mul_nonneg ha.le hc) (norm_nonneg _)]
    rw [this]
    exact hsc_int.const_mul _
  have hmem : MemLp G 4 volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h4_0 h4_top]
    simp only [ENNReal.toReal_ofNat]
    have hl := hG_int.lintegral_lt_top
    refine lt_of_eq_of_lt ?_ hl
    congr 1; funext x
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  refine ⟨hmem, ?_⟩
  rw [hmem.eLpNorm_eq_integral_rpow_norm h4_0 h4_top, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  simp_rw [hpt, Real.mul_rpow (mul_nonneg ha.le hc) (norm_nonneg _)]
  rw [integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (mul_nonneg ha.le hc) _)
      (integral_nonneg (fun _ => by positivity)),
    ← Real.rpow_mul (mul_nonneg ha.le hc)]
  have h4inv : (4 : ℝ) * (4 : ℝ)⁻¹ = 1 := by norm_num
  rw [h4inv, Real.rpow_one]
  have hsc := eLpNorm_comp_inv_smul_le (p := 4) h4_0 h4_top F hr
  simp only [ENNReal.toReal_ofNat] at hsc
  rw [hsc]; ring

/-- Helper for the lower bound of the k-th weighted bump integral on `closedBall (ξ k) (1 / (4 R k))`. -/
private lemma lower_bound_bump_integral {d : ℕ}
    (bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hrIn : bump.rIn = 1 / 4)
    {s rk ak : ℝ} {k : ℕ} {ξk : EuclideanSpace ℝ (Fin d)}
    (hs_pos : 0 < s) (hrk_pos : 0 < rk) (hrk_ge1 : 1 ≤ rk) (hak_pos : 0 < ak)
    (hξk_norm : ‖ξk‖ = (2 : ℝ) ^ (k + 1))
    (haR_half : ak * rk ^ ((d : ℝ) / 2) = 1 / ((k + 1 : ℝ) ^ 2)) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) *
        ((2 ^ s) ^ k / ((k + 1 : ℝ) ^ 2)) ≤
      ∫ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ 2) ^ (s / 2) *
        (rk ^ ((d : ℝ) / 2) * bump (rk • (u - ξk))) *
        (ak * rk ^ d * bump (rk • (u - ξk))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.closedBall ξk (1 / (4 * rk))
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hint_k : Integrable (fun u : E => (1 + ‖u‖ ^ 2) ^ (s / 2) *
        (rk ^ ((d : ℝ) / 2) * bump (rk • (u - ξk))) *
        (ak * rk ^ d * bump (rk • (u - ξk)))) volume := by
    have hb_cs : HasCompactSupport (fun u : E => bump (rk • (u - ξk))) := by
      let e : E ≃ₜ E := (Homeomorph.subRight ξk).trans (Homeomorph.smul (Units.mk0 rk hrk_pos.ne'))
      have heq : (⇑bump ∘ ⇑e) = fun u : E => bump (rk • (u - ξk)) := funext fun _ => rfl
      exact heq ▸ bump.hasCompactSupport.comp_homeomorph e
    have hcs_k : HasCompactSupport (fun u : E => (1 + ‖u‖ ^ 2) ^ (s / 2) *
          (rk ^ ((d : ℝ) / 2) * bump (rk • (u - ξk))) *
          (ak * rk ^ d * bump (rk • (u - ξk)))) :=
      ((hb_cs.mul_left).mul_left).mul_right
    have hcont_k : Continuous (fun u : E => (1 + ‖u‖ ^ 2) ^ (s / 2) *
          (rk ^ ((d : ℝ) / 2) * bump (rk • (u - ξk))) *
          (ak * rk ^ d * bump (rk • (u - ξk)))) := by
      have hb_c : Continuous (fun u : E => bump (rk • (u - ξk))) :=
        bump.continuous.comp ((continuous_id.sub continuous_const).const_smul rk)
      exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun x => Or.inl (by positivity : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0))).mul (continuous_const.mul hb_c)).mul
        (continuous_const.mul hb_c)
    exact hcont_k.integrable_of_hasCompactSupport hcs_k
  have hlower_set :
      ∫ u in B, ((2 ^ s) ^ k * (rk ^ ((d : ℝ) / 2) * (ak * rk ^ d))) ≤
      ∫ u : E, (1 + ‖u‖ ^ 2) ^ (s / 2) *
        (rk ^ ((d : ℝ) / 2) * bump (rk • (u - ξk))) *
        (ak * rk ^ d * bump (rk • (u - ξk))) := by
    refine (setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      hint_k.integrableOn hB_meas (fun u hu => ?_)).trans
      (setIntegral_le_integral hint_k (Eventually.of_forall fun u => by
        have hb : 0 ≤ bump (rk • (u - ξk)) := bump.nonneg
        positivity))
    have hdist : ‖u - ξk‖ ≤ 1 / (4 * rk) := by
      rw [show u ∈ B ↔ dist u ξk ≤ 1 / (4 * rk) from Metric.mem_closedBall, dist_eq_norm] at hu
      exact hu
    have hmem_in : rk • (u - ξk) ∈ Metric.closedBall (0 : E) bump.rIn := by
      rw [hrIn, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hrk_pos]
      have h1 := mul_le_mul_of_nonneg_left hdist hrk_pos.le
      have heq : rk * (1 / (4 * rk)) = 1 / 4 := by field_simp [hrk_pos.ne']
      linarith
    have hbone : bump (rk • (u - ξk)) = 1 := bump.one_of_mem_closedBall hmem_in
    rw [hbone, mul_one, mul_one]
    have hnorm_u : (2 : ℝ) ^ k ≤ ‖u‖ := by
      have htri := norm_sub_norm_le ξk (ξk - u)
      have hsub : ξk - (ξk - u) = u := by abel
      rw [hsub, hξk_norm, norm_sub_rev] at htri
      have hsmall : 1 / (4 * rk) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hpow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hw_ge : (2 ^ s) ^ k ≤ (1 + ‖u‖ ^ 2) ^ (s / 2) := by
      have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ 1 + ‖u‖ ^ 2 := by
        have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ‖u‖ ^ 2 := by
          simpa [sq] using mul_self_le_mul_self (by positivity) hnorm_u
        linarith
      have h2 : (((2 : ℝ) ^ k) ^ 2) ^ (s / 2) ≤ (1 + ‖u‖ ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      have h3 : (((2 : ℝ) ^ k) ^ 2) ^ (s / 2) = (2 ^ s) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ s) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      linarith
    have hfac_nn : 0 ≤ rk ^ ((d : ℝ) / 2) * (ak * rk ^ d) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hw_ge hfac_nn
    linarith [show (1 + ‖u‖ ^ 2) ^ (s / 2) * rk ^ ((d : ℝ) / 2) * (ak * rk ^ d) =
      (1 + ‖u‖ ^ 2) ^ (s / 2) * (rk ^ ((d : ℝ) / 2) * (ak * rk ^ d)) by ring]
  have hvol_B : volume.real B = (rk ^ d)⁻¹ * volume.real (Metric.closedBall (0 : E) (1 / 4)) := by
    have hrad : (1 / (4 * rk) : ℝ) = rk⁻¹ * (1 / 4) := by field_simp [hrk_pos.ne']
    rw [measureReal_def, show B = Metric.closedBall ξk (rk⁻¹ * (1 / 4)) by simp [B, hrad],
      Measure.addHaar_closedBall_mul volume ξk (inv_nonneg.mpr hrk_pos.le) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      finrank_euclideanSpace_fin, inv_pow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hrk_pos.le d))]
    rfl
  rw [setIntegral_const, smul_eq_mul, hvol_B] at hlower_set
  have hsimp_lhs : (rk ^ d)⁻¹ * volume.real (Metric.closedBall (0 : E) (1 / 4)) *
      ((2 ^ s) ^ k * (rk ^ ((d : ℝ) / 2) * (ak * rk ^ d))) =
      volume.real (Metric.closedBall (0 : E) (1 / 4)) * ((2 ^ s) ^ k / ((k + 1 : ℝ) ^ 2)) := by
    have hRk_ne : rk ^ d ≠ 0 := pow_ne_zero d hrk_pos.ne'
    calc (rk ^ d)⁻¹ * volume.real (Metric.closedBall (0 : E) (1 / 4)) *
          ((2 ^ s) ^ k * (rk ^ ((d : ℝ) / 2) * (ak * rk ^ d)))
        = volume.real (Metric.closedBall (0 : E) (1 / 4)) *
            ((2 ^ s) ^ k * (ak * rk ^ ((d : ℝ) / 2))) * ((rk ^ d)⁻¹ * rk ^ d) := by ring
      _ = volume.real (Metric.closedBall (0 : E) (1 / 4)) *
            ((2 ^ s) ^ k * (1 / ((k + 1 : ℝ) ^ 2))) * 1 := by
          rw [haR_half, inv_mul_cancel₀ hRk_ne]
      _ = volume.real (Metric.closedBall (0 : E) (1 / 4)) *
            ((2 ^ s) ^ k / ((k + 1 : ℝ) ^ 2)) := by ring
  rwa [hsimp_lhs] at hlower_set

/-- Pointwise decomposition of `gTerm = 𝓕⁻ [(1 + ‖·‖^2) * fHat]` in terms of three fixed
rescaled Schwartz functions `𝓕⁻ η₀`, `𝓕⁻ η₁`, `𝓕⁻ η₂`. -/
private lemma gTerm_pointwise_aux {d : ℕ}
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀_norm : ‖e₀‖ = 1)
    {η₀ η₁ η₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hη₀_cs : HasCompactSupport (η₀ : EuclideanSpace ℝ (Fin d) → ℂ))
    (hη₁_cs : HasCompactSupport (η₁ : EuclideanSpace ℝ (Fin d) → ℂ))
    (hη₂_cs : HasCompactSupport (η₂ : EuclideanSpace ℝ (Fin d) → ℂ))
    (hη₁_apply : ∀ u, η₁ u = (inner ℝ u e₀ : ℂ) * η₀ u)
    (hη₂_apply : ∀ u, η₂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) * η₀ u)
    {am rm lamm : ℝ} (hrm_pos : 0 < rm) (hlamm_pos : 0 < lamm)
    (x : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let ξm : E := lamm • e₀
    let fHatm : 𝓢(E, ℂ) := ((am * rm ^ d : ℝ) : ℂ) • shiftScaleSchwartz η₀ hη₀_cs hrm_pos ξm
    let wB2 : E → ℂ := fun u => (((1 + ‖u‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)
    SchwartzMap.fourierMultiplierCLM ℂ wB2 (𝓕⁻ fHatm) x =
      (am : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) *
        (((1 + lamm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₀) (rm⁻¹ • x) +
         ((2 * lamm / rm : ℝ) : ℂ) * (𝓕⁻ η₁) (rm⁻¹ • x) +
         ((1 / rm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₂) (rm⁻¹ • x)) := by
  intro E ξm fHatm wB2
  have hwB2_eq : ∀ u : E, wB2 u = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    dsimp [wB2]; norm_num
  have hwB2_tg : wB2.HasTemperateGrowth := by
    have hfun : wB2 = fun u : E => ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) := funext hwB2_eq
    rw [hfun]
    have : (fun u : E => (1 : ℝ) + ‖u‖ ^ 2).HasTemperateGrowth := by fun_prop
    exact Complex.ofRealCLM.hasTemperateGrowth.comp this
  have hg_def : SchwartzMap.fourierMultiplierCLM ℂ wB2 (𝓕⁻ fHatm) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ wB2 fHatm) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [hg_def]
  have hcoe : (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ wB2 fHatm)) x =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ wB2 fHatm : E → ℂ) x :=
    congr_fun (SchwartzMap.fourierInv_coe (SchwartzMap.smulLeftCLM ℂ wB2 fHatm)) x
  rw [hcoe]
  have hsplit : (SchwartzMap.smulLeftCLM ℂ wB2 fHatm : E → ℂ) =
      fun u =>
        ((am * (1 + lamm ^ 2) : ℝ) : ℂ) • ((((rm ^ d : ℝ) : ℂ)) * η₀ (rm • (u - ξm))) +
        ((am * (2 * lamm / rm) : ℝ) : ℂ) • ((((rm ^ d : ℝ) : ℂ)) * η₁ (rm • (u - ξm))) +
        ((am * (1 / rm ^ 2) : ℝ) : ℂ) • ((((rm ^ d : ℝ) : ℂ)) * η₂ (rm • (u - ξm))) := by
    funext u
    rw [SchwartzMap.smulLeftCLM_apply_apply hwB2_tg, hwB2_eq]
    have hfH : fHatm u = ((am * rm ^ d : ℝ) : ℂ) * η₀ (rm • (u - ξm)) := by
      change (((am * rm ^ d : ℝ) : ℂ)) * (shiftScaleSchwartz η₀ hη₀_cs hrm_pos ξm u) = _
      rw [shiftScaleSchwartz_apply]
    rw [hfH, hη₁_apply, hη₂_apply]
    have hnorm_id : (1 : ℝ) + ‖u‖ ^ 2 =
        (1 + lamm ^ 2) + (2 * lamm / rm) * inner ℝ (rm • (u - ξm)) e₀ +
          (1 / rm ^ 2) * ‖rm • (u - ξm)‖ ^ 2 := by
      have hdecomp : u = ξm + (u - ξm) := by abel
      have hnsq : ‖u‖ ^ 2 = ‖ξm‖ ^ 2 + 2 * inner ℝ ξm (u - ξm) + ‖u - ξm‖ ^ 2 := by
        conv_lhs => rw [hdecomp]; rw [norm_add_sq_real]
      have hξn : ‖ξm‖ = lamm := by
        dsimp [ξm]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hlamm_pos]
      have hξin : inner ℝ ξm (u - ξm) = lamm * inner ℝ (u - ξm) e₀ := by
        dsimp [ξm]; rw [real_inner_smul_left, real_inner_comm]
      have hsm1 : inner ℝ (rm • (u - ξm)) e₀ = rm * inner ℝ (u - ξm) e₀ :=
        real_inner_smul_left _ _ _
      have hsm2 : ‖rm • (u - ξm)‖ ^ 2 = rm ^ 2 * ‖u - ξm‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrm_pos, mul_pow]
      rw [hnsq, hξn, hξin, hsm1, hsm2]
      field_simp [hrm_pos.ne']
      ring
    rw [hnorm_id]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hsplit]
  let g0 : E → ℂ := fun u => ((rm ^ d : ℝ) : ℂ) * η₀ (rm • (u - ξm))
  let g1 : E → ℂ := fun u => ((rm ^ d : ℝ) : ℂ) * η₁ (rm • (u - ξm))
  let g2 : E → ℂ := fun u => ((rm ^ d : ℝ) : ℂ) * η₂ (rm • (u - ξm))
  have hg0_int : Integrable g0 volume :=
    ((shiftScaleSchwartz η₀ hη₀_cs hrm_pos ξm).integrable (μ := volume)).const_mul _
  have hg1_int : Integrable g1 volume :=
    ((shiftScaleSchwartz η₁ hη₁_cs hrm_pos ξm).integrable (μ := volume)).const_mul _
  have hg2_int : Integrable g2 volume :=
    ((shiftScaleSchwartz η₂ hη₂_cs hrm_pos ξm).integrable (μ := volume)).const_mul _
  have hint_mod : ∀ (G : E → ℂ), Integrable G volume →
      Integrable (fun v : E => Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • G v) volume := by
    intro G hG
    have hcont : Continuous (fun v : E => Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)
    refine hG.norm.mono' (hcont.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourierInv_eq']
  have hpt_add :
      (fun v : E => Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) •
        (((am * (1 + lamm ^ 2) : ℝ) : ℂ) • g0 v +
         ((am * (2 * lamm / rm) : ℝ) : ℂ) • g1 v +
         ((am * (1 / rm ^ 2) : ℝ) : ℂ) • g2 v)) =
      fun v : E =>
        ((am * (1 + lamm ^ 2) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g0 v) +
        ((am * (2 * lamm / rm) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g1 v) +
        ((am * (1 / rm ^ 2) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g2 v) := by
    funext v; simp [smul_eq_mul]; ring
  change (∫ v : E, Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) •
      (((am * (1 + lamm ^ 2) : ℝ) : ℂ) • g0 v +
       ((am * (2 * lamm / rm) : ℝ) : ℂ) • g1 v +
       ((am * (1 / rm ^ 2) : ℝ) : ℂ) • g2 v)) = _
  rw [hpt_add]
  have hint0 : Integrable (fun v : E =>
      ((am * (1 + lamm ^ 2) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g0 v))
      volume := by
    simpa only [Pi.smul_def] using (hint_mod g0 hg0_int).smul ((am * (1 + lamm ^ 2) : ℝ) : ℂ)
  have hint1 : Integrable (fun v : E =>
      ((am * (2 * lamm / rm) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g1 v))
      volume := by
    simpa only [Pi.smul_def] using (hint_mod g1 hg1_int).smul ((am * (2 * lamm / rm) : ℝ) : ℂ)
  have hint2 : Integrable (fun v : E =>
      ((am * (1 / rm ^ 2) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g2 v))
      volume := by
    simpa only [Pi.smul_def] using (hint_mod g2 hg2_int).smul ((am * (1 / rm ^ 2) : ℝ) : ℂ)
  have hint01 : Integrable (fun v : E =>
      ((am * (1 + lamm ^ 2) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g0 v) +
      ((am * (2 * lamm / rm) : ℝ) : ℂ) • (Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • g1 v))
      volume := by
    simpa only [Pi.add_def] using hint0.add hint1
  rw [integral_add hint01 hint2, integral_add hint0 hint1,
    integral_smul, integral_smul, integral_smul]
  simp_rw [← Real.fourierInv_eq']
  rw [fourierInv_shiftScale η₀ hrm_pos ξm x,
    fourierInv_shiftScale η₁ hrm_pos ξm x,
    fourierInv_shiftScale η₂ hrm_pos ξm x]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- `L^4` norm bound on `gTerm m` via triangle inequality on the 3 rescaled Schwartz components. -/
private lemma gTerm_L4_bound_aux {d : ℕ} (hd : 1 ≤ d)
    {η₀ η₁ η₂ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {m : ℕ} {am rm lamm : ℝ} {ξm : EuclideanSpace ℝ (Fin d)}
    (hrm_def : rm = (2 : ℝ) ^ (12 * (m + 1)))
    (hlamm_def : lamm = (2 : ℝ) ^ (m + 1))
    (ham_def : am = 1 / (((m + 1 : ℝ) ^ 2) * rm ^ ((d : ℝ) / 2)))
    (hg_eq : ∀ x, g x =
      (am : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) *
        (((1 + lamm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₀) (rm⁻¹ • x) +
         ((2 * lamm / rm : ℝ) : ℂ) * (𝓕⁻ η₁) (rm⁻¹ • x) +
         ((1 / rm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₂) (rm⁻¹ • x))) :
    ‖g.toLp 4 volume‖ ≤
      (2 * ‖(𝓕⁻ η₀).toLp 4 volume‖ + 2 * ‖(𝓕⁻ η₁).toLp 4 volume‖ + ‖(𝓕⁻ η₂).toLp 4 volume‖) /
      ((m + 1 : ℝ) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨h14⟩
  have hrm_pos : 0 < rm := by rw [hrm_def]; positivity
  have hrm_ge1 : 1 ≤ rm := by rw [hrm_def]; exact one_le_pow₀ (by norm_num)
  have hlamm_pos : 0 < lamm := by rw [hlamm_def]; positivity
  have hlamm_ge2 : 2 ≤ lamm := by
    rw [hlamm_def]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m)
  have hlamm_le_rm : lamm ≤ rm := by
    rw [hlamm_def, hrm_def]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ham_pos : 0 < am := by rw [ham_def]; positivity
  let T0 : E → ℂ := fun x =>
    (am : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) *
      (((1 + lamm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₀) (rm⁻¹ • x))
  let T1 : E → ℂ := fun x =>
    (am : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) *
      (((2 * lamm / rm : ℝ) : ℂ) * (𝓕⁻ η₁) (rm⁻¹ • x))
  let T2 : E → ℂ := fun x =>
    (am : ℂ) * Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) *
      (((1 / rm ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₂) (rm⁻¹ • x))
  have hg_sum : (g : E → ℂ) = T0 + T1 + T2 := by
    funext x; simp only [Pi.add_apply, T0, T1, T2]; rw [hg_eq x]; ring
  rcases scaled_mod_L4_norm (𝓕⁻ η₀) ham_pos (by positivity : 0 ≤ 1 + lamm ^ 2) hrm_pos ξm
    with ⟨hT0_mem, hT0_n⟩
  rcases scaled_mod_L4_norm (𝓕⁻ η₁) ham_pos (by positivity : 0 ≤ 2 * lamm / rm) hrm_pos ξm
    with ⟨hT1_mem, hT1_n⟩
  rcases scaled_mod_L4_norm (𝓕⁻ η₂) ham_pos (by positivity : 0 ≤ 1 / rm ^ 2) hrm_pos ξm
    with ⟨hT2_mem, hT2_n⟩
  have htri1 := eLpNorm_add_le (hT0_mem.aestronglyMeasurable.add hT1_mem.aestronglyMeasurable)
    hT2_mem.aestronglyMeasurable h14
  have htri2 := eLpNorm_add_le hT0_mem.aestronglyMeasurable hT1_mem.aestronglyMeasurable h14
  have htri : eLpNorm (g : E → ℂ) 4 volume ≤
      eLpNorm T0 4 volume + eLpNorm T1 4 volume + eLpNorm T2 4 volume := by
    rw [hg_sum]; exact htri1.trans (add_le_add htri2 le_rfl)
  have hle_real : ‖g.toLp 4 volume‖ ≤
      ENNReal.toReal (eLpNorm T0 4 volume) + ENNReal.toReal (eLpNorm T1 4 volume) +
        ENNReal.toReal (eLpNorm T2 4 volume) := by
    rw [SchwartzMap.norm_toLp]
    have hfin : eLpNorm T0 4 volume + eLpNorm T1 4 volume + eLpNorm T2 4 volume ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hT0_mem.eLpNorm_ne_top, hT1_mem.eLpNorm_ne_top⟩,
        hT2_mem.eLpNorm_ne_top⟩
    have h1 := ENNReal.toReal_mono hfin htri
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hT0_mem.eLpNorm_ne_top, hT1_mem.eLpNorm_ne_top⟩)
      hT2_mem.eLpNorm_ne_top,
      ENNReal.toReal_add hT0_mem.eLpNorm_ne_top hT1_mem.eLpNorm_ne_top] at h1
    exact h1
  rw [hT0_n, hT1_n, hT2_n] at hle_real
  have hkey : am * lamm ^ 2 * rm ^ ((d : ℝ) / 4) ≤ 1 / ((m + 1 : ℝ) ^ 2) := by
    have hpow_split : rm ^ ((d : ℝ) / 2) = rm ^ ((d : ℝ) / 4) * rm ^ ((d : ℝ) / 4) := by
      rw [← Real.rpow_add hrm_pos]; congr 1; ring
    have hR4_pos : 0 < rm ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos hrm_pos _
    have hlam2_le_R4 : lamm ^ 2 ≤ rm ^ ((d : ℝ) / 4) := by
      have h1 : lamm ^ 2 = (2 : ℝ) ^ (2 * (m + 1)) := by
        rw [hlamm_def, ← pow_mul]; ring_nf
      have h2 : (2 : ℝ) ^ (2 * (m + 1)) ≤ (2 : ℝ) ^ (3 * (m + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℝ) ^ (3 * (m + 1)) = rm ^ ((1 : ℝ) / 4) := by
        rw [hrm_def, ← Real.rpow_natCast (2 : ℝ) (12 * (m + 1)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (3 * (m + 1))]
        congr 1; push_cast; ring
      have h4 : rm ^ ((1 : ℝ) / 4) ≤ rm ^ ((d : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hrm_ge1 (by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)
      linarith
    have heq : am * lamm ^ 2 * rm ^ ((d : ℝ) / 4) =
        (1 / ((m + 1 : ℝ) ^ 2)) * (lamm ^ 2 / rm ^ ((d : ℝ) / 4)) := by
      rw [ham_def, hpow_split]; field_simp [hR4_pos.ne']
    rw [heq]
    have hfrac : lamm ^ 2 / rm ^ ((d : ℝ) / 4) ≤ 1 := (div_le_one hR4_pos).mpr hlam2_le_R4
    exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (mul_one _)
  have hlam2_ge1 : 1 ≤ lamm ^ 2 := one_le_pow₀ (by linarith)
  have hc0 : 1 + lamm ^ 2 ≤ 2 * lamm ^ 2 := by linarith
  have hc1 : 2 * lamm / rm ≤ 2 * lamm ^ 2 := by
    have h1 : lamm / rm ≤ 1 := (div_le_one hrm_pos).mpr hlamm_le_rm
    linarith [show 2 * lamm / rm = 2 * (lamm / rm) by ring]
  have hc2 : 1 / rm ^ 2 ≤ lamm ^ 2 := by
    have h1 : 1 / rm ^ 2 ≤ 1 := (div_le_one (pow_pos hrm_pos 2)).mpr (one_le_pow₀ hrm_ge1)
    linarith
  have haR4nn : 0 ≤ am * rm ^ ((d : ℝ) / 4) := mul_nonneg ham_pos.le (Real.rpow_nonneg hrm_pos.le _)
  have hb0 : am * (1 + lamm ^ 2) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₀).toLp 4 volume‖ ≤
      2 * ‖(𝓕⁻ η₀).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by
    have h1 : am * (1 + lamm ^ 2) * rm ^ ((d : ℝ) / 4) ≤ 2 / ((m + 1 : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hc0 haR4nn
      linarith [show am * rm ^ ((d : ℝ) / 4) * (1 + lamm ^ 2) = am * (1 + lamm ^ 2) * rm ^ ((d : ℝ) / 4) by ring,
        show am * rm ^ ((d : ℝ) / 4) * (2 * lamm ^ 2) = 2 * (am * lamm ^ 2 * rm ^ ((d : ℝ) / 4)) by ring,
        show 2 * (1 / ((m + 1 : ℝ) ^ 2)) = 2 / ((m + 1 : ℝ) ^ 2) by ring]
    calc am * (1 + lamm ^ 2) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₀).toLp 4 volume‖
        ≤ (2 / ((m + 1 : ℝ) ^ 2)) * ‖(𝓕⁻ η₀).toLp 4 volume‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * ‖(𝓕⁻ η₀).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by ring
  have hb1 : am * (2 * lamm / rm) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₁).toLp 4 volume‖ ≤
      2 * ‖(𝓕⁻ η₁).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by
    have h1 : am * (2 * lamm / rm) * rm ^ ((d : ℝ) / 4) ≤ 2 / ((m + 1 : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hc1 haR4nn
      linarith [show am * rm ^ ((d : ℝ) / 4) * (2 * lamm / rm) = am * (2 * lamm / rm) * rm ^ ((d : ℝ) / 4) by ring,
        show am * rm ^ ((d : ℝ) / 4) * (2 * lamm ^ 2) = 2 * (am * lamm ^ 2 * rm ^ ((d : ℝ) / 4)) by ring,
        show 2 * (1 / ((m + 1 : ℝ) ^ 2)) = 2 / ((m + 1 : ℝ) ^ 2) by ring]
    calc am * (2 * lamm / rm) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₁).toLp 4 volume‖
        ≤ (2 / ((m + 1 : ℝ) ^ 2)) * ‖(𝓕⁻ η₁).toLp 4 volume‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * ‖(𝓕⁻ η₁).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by ring
  have hb2 : am * (1 / rm ^ 2) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₂).toLp 4 volume‖ ≤
      ‖(𝓕⁻ η₂).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by
    have h1 : am * (1 / rm ^ 2) * rm ^ ((d : ℝ) / 4) ≤ 1 / ((m + 1 : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hc2 haR4nn
      linarith [show am * rm ^ ((d : ℝ) / 4) * (1 / rm ^ 2) = am * (1 / rm ^ 2) * rm ^ ((d : ℝ) / 4) by ring,
        show am * rm ^ ((d : ℝ) / 4) * lamm ^ 2 = am * lamm ^ 2 * rm ^ ((d : ℝ) / 4) by ring]
    calc am * (1 / rm ^ 2) * rm ^ ((d : ℝ) / 4) * ‖(𝓕⁻ η₂).toLp 4 volume‖
        ≤ (1 / ((m + 1 : ℝ) ^ 2)) * ‖(𝓕⁻ η₂).toLp 4 volume‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖(𝓕⁻ η₂).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by ring
  have hsum_eq :
      (2 * ‖(𝓕⁻ η₀).toLp 4 volume‖ + 2 * ‖(𝓕⁻ η₁).toLp 4 volume‖ + ‖(𝓕⁻ η₂).toLp 4 volume‖) /
        ((m + 1 : ℝ) ^ 2) =
      2 * ‖(𝓕⁻ η₀).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) +
        2 * ‖(𝓕⁻ η₁).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) +
        ‖(𝓕⁻ η₂).toLp 4 volume‖ / ((m + 1 : ℝ) ^ 2) := by ring
  linarith [hle_real, hb0, hb1, hb2, hsum_eq]

/-- Pointwise formula and `L^2` norm of `𝓕⁻ (a_m R_m^d ϕ_m)`. -/
private lemma fTerm_L2_norm_aux {d : ℕ}
    {η : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} (hη_cs : HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℂ))
    {m : ℕ} {am rm : ℝ} {ξm : EuclideanSpace ℝ (Fin d)}
    (hrm_pos : 0 < rm) (ham_pos : 0 < am)
    (haR_half : am * rm ^ ((d : ℝ) / 2) = 1 / ((m + 1 : ℝ) ^ 2)) :
    ‖(𝓕⁻ ((((am * rm ^ d : ℝ) : ℂ)) • shiftScaleSchwartz η hη_cs hrm_pos ξm)).toLp 2 volume‖ =
      ‖(𝓕⁻ η).toLp 2 volume‖ / ((m + 1 : ℝ) ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ϕm : 𝓢(E, ℂ) := shiftScaleSchwartz η hη_cs hrm_pos ξm
  let fHatm : 𝓢(E, ℂ) := (((am * rm ^ d : ℝ) : ℂ)) • ϕm
  let fTermm : 𝓢(E, ℂ) := 𝓕⁻ fHatm
  have hfTerm_eq : ∀ x : E, fTermm x =
      (am : ℂ) * (Complex.exp (↑(2 * π * inner ℝ ξm x) * Complex.I) * (𝓕⁻ η) (rm⁻¹ • x)) := by
    intro x
    rw [show fTermm x = 𝓕⁻ (fHatm : E → ℂ) x from congr_fun (SchwartzMap.fourierInv_coe fHatm) x]
    have hfun : (fHatm : E → ℂ) = fun u => (am : ℂ) • ((rm ^ d : ℝ) : ℂ) * η (rm • (u - ξm)) := by
      funext u
      change (((am * rm ^ d : ℝ) : ℂ)) * (shiftScaleSchwartz η hη_cs hrm_pos ξm u) = _
      rw [shiftScaleSchwartz_apply]
      simp only [smul_eq_mul]
      push_cast; ring
    rw [hfun, Real.fourierInv_eq']
    have hpull : (∫ v : E, Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) •
          ((am : ℂ) • ((rm ^ d : ℝ) : ℂ) * η (rm • (v - ξm)))) =
        (am : ℂ) * ∫ v : E, Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) •
          (((rm ^ d : ℝ) : ℂ) * η (rm • (v - ξm))) := by
      rw [← integral_const_mul]
      congr 1; funext v; simp [smul_eq_mul]; ring
    rw [hpull, ← Real.fourierInv_eq', fourierInv_shiftScale η hrm_pos ξm x]
  change ‖fTermm.toLp 2 volume‖ = _
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  have hnorm_pt : ∀ x : E, ‖fTermm x‖ = am * ‖(𝓕⁻ η) (rm⁻¹ • x)‖ := fun x => by
    rw [hfTerm_eq x, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ham_pos, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hnorm_pt, ENNReal.toReal_ofNat]
  have hpow : ∀ x : E, (am * ‖(𝓕⁻ η) (rm⁻¹ • x)‖) ^ (2 : ℝ) =
      am ^ (2 : ℝ) * ‖(𝓕⁻ η) (rm⁻¹ • x)‖ ^ (2 : ℝ) := fun x =>
    Real.mul_rpow ham_pos.le (norm_nonneg _)
  simp_rw [hpow]
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg ham_pos.le _)
    (integral_nonneg (fun _ => by positivity)), ← Real.rpow_mul ham_pos.le,
    show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
  have hsc := eLpNorm_comp_inv_smul_le (p := 2) (by norm_num) (by norm_num) (𝓕⁻ η) hrm_pos
  simp only [ENNReal.toReal_ofNat] at hsc
  change am * (∫ x : EuclideanSpace ℝ (Fin d), ‖(𝓕⁻ η) (rm⁻¹ • x)‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = _
  rw [hsc, ← mul_assoc, haR_half, one_div, inv_mul_eq_div]

/-- For every `s > 0`, the series `fL2 = ∑ fTerm m` is not in `H^s(ℝ^d)`. -/
private lemma not_memSobolev_two_aux {d : ℕ}
    (bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hrIn : bump.rIn = 1 / 4)
    {η : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hη_cs : HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℂ))
    (hη_apply : ∀ u, η u = (bump u : ℂ))
    {R a : ℕ → ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hR_pos : ∀ m, 0 < R m) (hR_ge1 : ∀ m, 1 ≤ R m)
    (ha_pos : ∀ m, 0 < a m)
    (haR_half : ∀ m, a m * (R m) ^ ((d : ℝ) / 2) = 1 / ((m + 1 : ℝ) ^ 2))
    (hξ_norm : ∀ k, ‖ξ k‖ = (2 : ℝ) ^ (k + 1))
    {fL2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfL2_hasSum : HasSum (fun m =>
      (𝓕⁻ ((((a m * (R m) ^ d : ℝ) : ℂ)) • shiftScaleSchwartz η hη_cs (hR_pos m) (ξ m))).toLp 2 volume) fL2)
    {s : ℝ} (hs_pos : 0 < s) :
    ¬ TemperedDistribution.MemSobolev s 2 (fL2 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ϕ : ℕ → 𝓢(E, ℂ) := fun m => shiftScaleSchwartz η hη_cs (hR_pos m) (ξ m)
  let fHat : ℕ → 𝓢(E, ℂ) := fun m => (((a m * (R m) ^ d : ℝ) : ℂ)) • ϕ m
  let fTerm : ℕ → 𝓢(E, ℂ) := fun m => 𝓕⁻ (fHat m)
  intro hs_mem
  obtain ⟨h, hh⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hs_mem
  let ws : E → ℂ := fun u => (((1 + ‖u‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hws_tg : ws.HasTemperateGrowth := by
    have : (fun u : E => (1 + ‖u‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by fun_prop
    exact Complex.ofRealCLM.hasTemperateGrowth.comp this
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E) (1 / 4)) := by
    have hpos : 0 < volume (Metric.closedBall (0 : E) (1 / 4)) :=
      lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩)
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne
  have hbound_k : ∀ k : ℕ,
      volume.real (Metric.closedBall (0 : E) (1 / 4)) * ((2 ^ s) ^ k / ((k + 1 : ℝ) ^ 2)) ≤
        ‖η.toLp 2 volume‖ * ‖h‖ := by
    intro k
    let ψk : 𝓢(E, ℂ) := (((R k) ^ ((d : ℝ) / 2) : ℝ) : ℂ) • ϕ k
    have hupper : ‖(h : 𝓢'(E, ℂ)) ψk‖ ≤ ‖η.toLp 2 volume‖ * ‖h‖ := by
      rw [Lp.toTemperedDistribution_apply]
      have h1 : ‖∫ u : E, ψk u • h u‖ ≤ ∫ u : E, ‖ψk u‖ * ‖h u‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        congr 1; funext u; rw [norm_smul]
      have h2 : ∫ u : E, ‖ψk u‖ * ‖h u‖ ≤ ‖ψk.toLp 2 volume‖ * ‖h‖ := by
        have hhol := Real.HolderConjugate.two_two
        have hψ_mem : MemLp (fun u : E => ‖ψk u‖) (ENNReal.ofReal 2) volume := by
          simpa using (ψk.memLp 2 volume).norm
        have hh_mem : MemLp (fun u : E => ‖h u‖) (ENNReal.ofReal 2) volume := by
          simpa using (Lp.memLp h).norm
        have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hhol
          (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ => norm_nonneg _) hψ_mem hh_mem
        have hLψ : (∫ u : E, ‖ψk u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖ψk.toLp 2 volume‖ := by
          rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
          simp [ENNReal.toReal_ofNat, one_div]
        have hLh : (∫ u : E, ‖h u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖h‖ := by
          rw [Lp.norm_def, (Lp.memLp h).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
            ENNReal.toReal_ofReal (by positivity)]
          simp only [ENNReal.toReal_ofNat, one_div]
          rfl
        rw [hLψ, hLh] at hcs
        exact hcs
      have hψk_norm : ‖ψk.toLp 2 volume‖ = ‖η.toLp 2 volume‖ := by
        rw [show ψk.toLp 2 volume = (((R k) ^ ((d : ℝ) / 2) : ℝ) : ℂ) • (ϕ k).toLp 2 volume by
          ext1; filter_upwards [ψk.coeFn_toLp 2 volume, (ϕ k).coeFn_toLp 2 volume,
            Lp.coeFn_smul (((R k) ^ ((d : ℝ) / 2) : ℝ) : ℂ) ((ϕ k).toLp 2 volume)] with u hu1 hu2 hu3
          rw [hu1, hu3, Pi.smul_apply, hu2]; rfl]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (hR_pos k) _),
          norm_toLp_two_shiftScale η hη_cs (hR_pos k) (ξ k), ← mul_assoc,
          ← Real.rpow_add (hR_pos k)]
        have : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      rw [hψk_norm] at h2
      exact h1.trans h2
    let evalT : 𝓢'(E, ℂ) →L[ℂ] ℂ :=
      { toFun := fun T => T ψk
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const ψk }
    let eval_k : Lp ℂ 2 (volume : Measure E) →L[ℂ] ℂ :=
      evalT.comp
        ((smulLeftCLM ℂ ws).comp
          ((FourierTransform.fourierCLM ℂ 𝓢'(E, ℂ)).comp
            (Lp.toTemperedDistributionCLM ℂ volume 2)))
    have heval_sum : HasSum (fun m => eval_k ((fTerm m).toLp 2 volume)) (eval_k fL2) :=
      hfL2_hasSum.map eval_k eval_k.continuous
    have heval_re : HasSum (fun m => (eval_k ((fTerm m).toLp 2 volume)).re) (eval_k fL2).re :=
      heval_sum.map Complex.reCLM Complex.reCLM.continuous
    have heval_f : eval_k fL2 = (h : 𝓢'(E, ℂ)) ψk := by
      change smulLeftCLM ℂ ws (𝓕 (fL2 : 𝓢'(E, ℂ))) ψk = (h : 𝓢'(E, ℂ)) ψk
      rw [hh]
    have hterm_val : ∀ m, eval_k ((fTerm m).toLp 2 volume) =
        ∫ u : E, (((1 + ‖u‖ ^ 2) ^ (s / 2) *
          ((R k) ^ ((d : ℝ) / 2) * bump (R k • (u - ξ k))) *
          (a m * (R m) ^ d * bump (R m • (u - ξ m))) : ℝ) : ℂ) := by
      intro m
      change smulLeftCLM ℂ ws (𝓕 ((fTerm m).toLp 2 volume : 𝓢'(E, ℂ))) ψk = _
      rw [Lp.toTemperedDistribution_toLp_eq, fourier_toTemperedDistributionCLM_eq,
        show 𝓕 (fTerm m) = fHat m from fourier_fourierInv_eq (fHat m),
        smulLeftCLM_apply_apply]
      rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume)]
      congr 1; funext u
      rw [SchwartzMap.smulLeftCLM_apply_apply hws_tg]
      simp only [ws, ψk, fHat, ϕ, smul_apply, smul_eq_mul]
      rw [shiftScaleSchwartz_apply, shiftScaleSchwartz_apply, hη_apply, hη_apply]
      push_cast; ring
    have hterm_re : ∀ m, (eval_k ((fTerm m).toLp 2 volume)).re =
        ∫ u : E, (1 + ‖u‖ ^ 2) ^ (s / 2) *
          ((R k) ^ ((d : ℝ) / 2) * bump (R k • (u - ξ k))) *
          (a m * (R m) ^ d * bump (R m • (u - ξ m))) := fun m => by
      rw [hterm_val m, integral_complex_ofReal, Complex.ofReal_re]
    have hterm_nn : ∀ m, 0 ≤ (eval_k ((fTerm m).toLp 2 volume)).re := fun m => by
      rw [hterm_re m]
      refine integral_nonneg (fun u => ?_)
      have hb1 : 0 ≤ bump (R k • (u - ξ k)) := bump.nonneg
      have hb2 : 0 ≤ bump (R m • (u - ξ m)) := bump.nonneg
      have hRk : 0 < R k := hR_pos k
      have hRm : 0 < R m := hR_pos m
      have ham : 0 < a m := ha_pos m
      positivity
    have hk_le_re : (eval_k ((fTerm k).toLp 2 volume)).re ≤ (eval_k fL2).re :=
      le_hasSum heval_re k (fun m _ => hterm_nn m)
    have hre_le_norm : (eval_k fL2).re ≤ ‖(h : 𝓢'(E, ℂ)) ψk‖ := by
      rw [heval_f]
      exact Complex.re_le_norm _
    have hlower_set := lower_bound_bump_integral bump hrIn hs_pos (hR_pos k) (hR_ge1 k)
      (ha_pos k) (hξ_norm k) (haR_half k)
    rw [← hterm_re k] at hlower_set
    exact hlower_set.trans (hk_le_re.trans (hre_le_norm.trans hupper))
  have h2s_gt1 : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs_pos
  obtain ⟨k, hk⟩ := exists_pow_div_sq_gt h2s_gt1
    ((‖η.toLp 2 volume‖ * ‖h‖) / volume.real (Metric.closedBall (0 : E) (1 / 4)))
  have h1 := hbound_k k
  have h2 := (div_lt_iff₀ hvol_pos).mp hk
  linarith

private lemma besselWeight_hasTemperateGrowth {d : ℕ} (s : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have : (fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖ ^ 2) ^ (s / 2)).HasTemperateGrowth := by
    fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp this

private lemma norm_sq_hasTemperateGrowth {d : ℕ} :
    (fun x : EuclideanSpace ℝ (Fin d) => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
  have : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  exact Complex.ofRealCLM.hasTemperateGrowth.comp this

private lemma summable_inv_add_one_sq :
    Summable (fun m : ℕ => (((m + 1 : ℝ) ^ 2)⁻¹)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

theorem main_proof :
    ∀ (d : ℕ), 1 ≤ d →
      ∃ (s₁ : ℝ) (p : ℝ≥0∞) (_ : Fact (1 ≤ p))
        (f : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
        0 < s₁ ∧ 2 < p ∧ p < ⊤ ∧
        TemperedDistribution.MemSobolev s₁ p f ∧
        TemperedDistribution.MemSobolev 0 2 f ∧
        ∀ s : ℝ, 0 < s → s < 1 / 2 → ¬ TemperedDistribution.MemSobolev s 2 f := by
  intro d hd
  let E := EuclideanSpace ℝ (Fin d)
  let i0 : Fin d := ⟨0, hd⟩
  let e₀ : E := PiLp.single 2 i0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 i0 (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  -- Fixed smooth compactly supported nonnegative bump η on E
  let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hη_cs : HasCompactSupport (fun u : E => (bump u : ℂ)) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : E => (bump u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  let η : 𝓢(E, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_apply : ∀ u : E, η u = (bump u : ℂ) := fun _ => rfl
  have hη_cs' : HasCompactSupport (η : E → ℂ) := hη_cs
  -- Three fixed Schwartz functions η₀, η₁, η₂
  let w₁ : E → ℂ := fun u => (inner ℝ u e₀ : ℂ)
  let w₂ : E → ℂ := fun u => ((‖u‖ ^ 2 : ℝ) : ℂ)
  have hw₁_tg : w₁.HasTemperateGrowth := by
    have hlin_eq : (fun u : E => inner ℝ u e₀) = ⇑(InnerProductSpace.toDual ℝ E e₀) := by
      funext u; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hlin : (fun u : E => inner ℝ u e₀).HasTemperateGrowth :=
      hlin_eq ▸ (InnerProductSpace.toDual ℝ E e₀).hasTemperateGrowth
    exact Complex.ofRealCLM.hasTemperateGrowth.comp hlin
  have hw₂_tg : w₂.HasTemperateGrowth := norm_sq_hasTemperateGrowth
  let η₀ : 𝓢(E, ℂ) := η
  let η₁ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w₁ η
  let η₂ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ w₂ η
  have hη₁_apply : ∀ u : E, η₁ u = (inner ℝ u e₀ : ℂ) * η u := fun u => by
    change SchwartzMap.smulLeftCLM ℂ w₁ η u = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hw₁_tg]; rfl
  have hη₂_apply : ∀ u : E, η₂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) * η u := fun u => by
    change SchwartzMap.smulLeftCLM ℂ w₂ η u = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hw₂_tg]; rfl
  have hη₁_cs : HasCompactSupport (η₁ : E → ℂ) :=
    (funext hη₁_apply : (η₁ : E → ℂ) = w₁ * (η : E → ℂ)) ▸ hη_cs'.mul_left
  have hη₂_cs : HasCompactSupport (η₂ : E → ℂ) :=
    (funext hη₂_apply : (η₂ : E → ℂ) = w₂ * (η : E → ℂ)) ▸ hη_cs'.mul_left
  -- Parameters for the series: R m = 2^(12(m+1)), λ m = 2^(m+1), ξ m = λ m • e₀
  let R : ℕ → ℝ := fun m => (2 : ℝ) ^ (12 * (m + 1))
  let lam : ℕ → ℝ := fun m => (2 : ℝ) ^ (m + 1)
  let ξ : ℕ → E := fun m => lam m • e₀
  let a : ℕ → ℝ := fun m => 1 / (((m + 1 : ℝ) ^ 2) * (R m) ^ ((d : ℝ) / 2))
  have hR_pos : ∀ m, 0 < R m := fun m => by dsimp [R]; positivity
  have hR_ge1 : ∀ m, 1 ≤ R m := fun m => one_le_pow₀ (by norm_num)
  have hlam_pos : ∀ m, 0 < lam m := fun m => by dsimp [lam]; positivity
  have hlam_ge2 : ∀ m, 2 ≤ lam m := fun m => by
    dsimp [lam]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m)
  have hlam_le_R : ∀ m, lam m ≤ R m := fun m =>
    pow_le_pow_right₀ (by norm_num) (by omega)
  have ha_pos : ∀ m, 0 < a m := fun m => by
    dsimp [a]; have := hR_pos m; positivity
  have haR_half : ∀ m, a m * (R m) ^ ((d : ℝ) / 2) = 1 / ((m + 1 : ℝ) ^ 2) := fun m => by
    dsimp [a]
    have h1 : (R m) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (hR_pos m) _).ne'
    field_simp [h1]
  -- Define shifted & scaled bump ϕ m, fHat m, fTerm m = 𝓕⁻ fHat m, gTerm m = besselPotential 2 fTerm m
  let ϕ : ℕ → 𝓢(E, ℂ) := fun m => shiftScaleSchwartz η hη_cs' (hR_pos m) (ξ m)
  let fHat : ℕ → 𝓢(E, ℂ) := fun m => (((a m * (R m) ^ d : ℝ) : ℂ)) • ϕ m
  let fTerm : ℕ → 𝓢(E, ℂ) := fun m => 𝓕⁻ (fHat m)
  let wB2 : E → ℂ := fun u => (((1 + ‖u‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)
  let gTerm : ℕ → 𝓢(E, ℂ) := fun m => SchwartzMap.fourierMultiplierCLM ℂ wB2 (fTerm m)
  -- L^2 norm of fTerm m and convergence of ∑ fTerm m in Lp ℂ 2 volume
  have hfTerm_L2_norm : ∀ m, ‖(fTerm m).toLp 2 volume‖ = ‖(𝓕⁻ η).toLp 2 volume‖ / ((m + 1 : ℝ) ^ 2) :=
    fun m => fTerm_L2_norm_aux hη_cs' (hR_pos m) (ha_pos m) (haR_half m)
  have hfTerm_summable : Summable (fun m => (fTerm m).toLp 2 volume) := by
    refine Summable.of_norm ?_
    simp_rw [hfTerm_L2_norm, div_eq_mul_inv]
    exact summable_inv_add_one_sq.mul_left _
  let fL2 : Lp ℂ 2 (volume : Measure E) := ∑' m, (fTerm m).toLp 2 volume
  have hfL2_hasSum : HasSum (fun m => (fTerm m).toLp 2 volume) fL2 := hfTerm_summable.hasSum
  -- Pointwise formula for gTerm m = 𝓕⁻ (wB2 * fHat m)
  have hgTerm_eq : ∀ m x, gTerm m x =
      (a m : ℂ) * Complex.exp (↑(2 * π * inner ℝ (ξ m) x) * Complex.I) *
        (((1 + (lam m) ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₀) ((R m)⁻¹ • x) +
         ((2 * lam m / R m : ℝ) : ℂ) * (𝓕⁻ η₁) ((R m)⁻¹ • x) +
         ((1 / (R m) ^ 2 : ℝ) : ℂ) * (𝓕⁻ η₂) ((R m)⁻¹ • x)) := fun m x =>
    gTerm_pointwise_aux he₀_norm hη_cs' hη₁_cs hη₂_cs hη₁_apply hη₂_apply
      (hR_pos m) (hlam_pos m) x
  -- L^4 norm bound on gTerm m and convergence of ∑ gTerm m in Lp ℂ 4 volume
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨h14⟩
  let C₀ : ℝ := ‖(𝓕⁻ η₀).toLp 4 volume‖
  let C₁ : ℝ := ‖(𝓕⁻ η₁).toLp 4 volume‖
  let C₂ : ℝ := ‖(𝓕⁻ η₂).toLp 4 volume‖
  have hgTerm_L4_bound : ∀ m, ‖(gTerm m).toLp 4 volume‖ ≤
      (2 * C₀ + 2 * C₁ + C₂) / ((m + 1 : ℝ) ^ 2) :=
    fun m => gTerm_L4_bound_aux hd rfl rfl rfl (hgTerm_eq m)
  have hgTerm_summable : Summable (fun m => (gTerm m).toLp 4 volume) := by
    refine Summable.of_norm_bounded (g := fun m => (2 * C₀ + 2 * C₁ + C₂) / ((m + 1 : ℝ) ^ 2)) ?_
      hgTerm_L4_bound
    simp_rw [div_eq_mul_inv]
    exact summable_inv_add_one_sq.mul_left _
  let gL4 : Lp ℂ 4 (volume : Measure E) := ∑' m, (gTerm m).toLp 4 volume
  have hgL4_hasSum : HasSum (fun m => (gTerm m).toLp 4 volume) gL4 := hgTerm_summable.hasSum
  have hξ_norm : ∀ k, ‖ξ k‖ = (2 : ℝ) ^ (k + 1) := fun k => by
    dsimp [ξ, lam]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- Define the witness tempered distribution f := (fL2 : 𝓢'(E, ℂ))
  let f : 𝓢'(E, ℂ) := (fL2 : 𝓢'(E, ℂ))
  refine ⟨2, 4, ⟨h14⟩, f, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  -- 1. f ∈ L^4_2(ℝ^d): besselPotential 2 f = (gL4 : 𝓢'(E, ℂ))
  · refine ⟨gL4, ?_⟩
    have hL2_to_S : HasSum (fun m => besselPotential E ℂ 2 ((fTerm m).toLp 2 volume : 𝓢'(E, ℂ)))
        (besselPotential E ℂ 2 f) :=
      hfL2_hasSum.map ((besselPotential E ℂ 2).comp (Lp.toTemperedDistributionCLM ℂ volume 2))
        ((besselPotential E ℂ 2).comp (Lp.toTemperedDistributionCLM ℂ volume 2)).continuous
    have hL4_to_S : HasSum (fun m => ((gTerm m).toLp 4 volume : 𝓢'(E, ℂ))) (gL4 : 𝓢'(E, ℂ)) :=
      hgL4_hasSum.map (Lp.toTemperedDistributionCLM ℂ volume 4)
        (Lp.toTemperedDistributionCLM ℂ volume 4).continuous
    have hterm_eq : ∀ m, besselPotential E ℂ 2 ((fTerm m).toLp 2 volume : 𝓢'(E, ℂ)) =
        ((gTerm m).toLp 4 volume : 𝓢'(E, ℂ)) := fun m => by
      rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
        besselPotential, fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (besselWeight_hasTemperateGrowth 2)]
    simp_rw [hterm_eq] at hL2_to_S
    exact hL2_to_S.unique hL4_to_S
  -- 2. f ∈ L^2(ℝ^d)
  · exact memSobolev_zero_iff.mpr ⟨fL2, rfl⟩
  -- 3. For every 0 < s < 1/2, f ∉ H^s(ℝ^d)
  · intro s hs_pos _
    exact not_memSobolev_two_aux bump rfl hη_cs' hη_apply hR_pos hR_ge1 ha_pos haR_half
      hξ_norm hfL2_hasSum hs_pos

end OMA.P_mo_323337

theorem OMA.solution : type_of% @OMA.S_mo_323337.main :=
  OMA.P_mo_323337.main_proof
