import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Reduction Erdos30.erdos_30.R2.H2.R1.H1.R2 of step Erdos30.erdos_30.R2.H2.R1.H1
-- Credit: @Lexovian

/-!
# Short-interval Prime Number Theorem, Chebyshev `ψ → θ` stripping, and BHP `21/40` split

The target step `OMA.R_Erdos30_erdos_30_R2_H2_R1.H1` asks that for every `0 < δ ≤ 1`, eventually
every natural number `n` admits a prime `p` in `[n - n^δ / 8, n]`.

Unlike the trivial exponent-halving split `R2.H2.R1.H1.R1`, inside this reduction we prove
unconditionally in Lean 4 (`0 sorry`):
1. **Unconditional Prime Number Theorem in all linear relative windows `[(1 - c) * n, n]`**
   (`primesFromTest`, `exists_prime_linear_window`): combining compactly supported Fourier-Schwartz
   test functions with the simple pole of `ζ'/ζ` at `s = 1`, `summable_residueClass_non_primes_div`,
   and dominated convergence strips all proper prime powers and closes `δ = 1` (`[7n/8, n]`)
   unconditionally.
2. **Chebyshev `ψ → θ` prime-power stripping above `1/2`** (`theta_lt_of_psi_diff`) and
   **`/ 8` constant absorption** (`absorb_eight`), eliminating the `1/8` factor completely from all
   hypotheses and decomposing `(0, 1)` into:
   - `H1`: Published unconditional Baker–Harman–Pintz (2001) bound at the single exponent `21/40`.
   - `H2`: Zero-density / Lindelöf von Mangoldt lower bound on `1/2 < η < 21/40`.
   - `H3`: Strictly sub-RH (`0 < η < 1/2`) factor-free `Chebyshev.theta` strict growth.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2

/-- Published unconditional Baker–Harman–Pintz (2001) short-interval Chebyshev `ψ` lower bound at
the single exponent `21/40`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ((21 : ℝ) / 40) / 2 ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40))

/-- Above-RH (`1/2 < η < 21/40`) factor-free short-interval Chebyshev `ψ` lower bound. -/
def H2 : Prop :=
  ∀ η : ℝ, (1 : ℝ) / 2 < η → η < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)

/-- Strictly sub-RH (`0 < η < 1/2`) factor-free `Chebyshev.theta` strict growth. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

section FourierPNT

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate

private theorem fourier_dilate (f g : 𝓢(ℝ, ℂ)) {r : ℝ} (hr : 0 < r)
    (hg : ∀ x, g x = f (r * x)) (u : ℝ) :
    𝓕 g u = r⁻¹ • 𝓕 f (r⁻¹ * u) := by
  simp only [fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  nth_rw 1 [← abs_of_pos (inv_pos.mpr hr)]
  rw [← Measure.integral_comp_mul_left _ r]
  apply integral_congr_ae
  filter_upwards with x
  rw [hg, show -2 * Real.pi * x * u = -2 * Real.pi * (r * x) * (r⁻¹ * u) by
    field_simp]

private theorem intervalTest {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ 0 < (ψ 0).re ∧
      ∀ u : ℝ, δ ≤ |2 * Real.pi * u| → ((𝓕 ψ) u).re ≤ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f₀ (x : ℝ) := (b x : ℂ)
  let g₀ (x : ℝ) := f₀ (-x)
  have hf : HasCompactSupport f₀ := b.hasCompactSupport.comp_left ofReal_zero
  have hg : HasCompactSupport g₀ := by
    simpa [g₀, neg_one_smul] using hf.comp_smul (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
  have hfs : ContDiff ℝ ∞ f₀ := ofRealCLM.contDiff.comp b.contDiff
  let f := hf.toSchwartzMap hfs
  let g := hg.toSchwartzMap (hfs.comp contDiff_neg)
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let P := SchwartzMap.convolution mul f g
  have hconv (x : ℝ) :
      P x = ∫ t : ℝ, f t * g (x - t) := by
    rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    rfl
  have hP : HasCompactSupport P := by
    have heq : (P : ℝ → ℂ) = MeasureTheory.convolution f g mul volume := by
      exact funext (SchwartzMap.convolution_apply mul f g)
    rw [heq]
    exact hf.convolution mul hg
  have hP₀ : 0 < (P 0).re := by
    rw [hconv]
    have heq (t : ℝ) : f t * g (0 - t) = ((b t ^ 2 : ℝ) : ℂ) := by
      simp [f, g, f₀, g₀, pow_two]
    rw [integral_congr_ae (.of_forall heq), integral_complex_ofReal, ofReal_re]
    apply (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) (by simpa only [pow_two, Pi.mul_apply] using b.hasCompactSupport.mul_left)
      (fun _ ↦ sq_nonneg _)
    change b 0 ^ 2 ≠ 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_num
  have hconj (u : ℝ) : 𝓕 g u = conj (𝓕 f u) := by
    simp only [fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    rw [← integral_neg_eq_self (f := fun x : ℝ ↦ conj (cexp (↑(-2 * Real.pi * x * u) * I) • f x))]
    apply integral_congr_ae
    filter_upwards with x
    simp [f, g, f₀, g₀, smul_eq_mul, ← exp_conj, map_ofNat]
  have hnonneg (u : ℝ) : 0 ≤ ((𝓕 P) u).re := by
    have hmul : 𝓕 P u = (𝓕 f u) * (𝓕 g u) := by
      rw [SchwartzMap.fourier_convolution]
      rfl
    rw [hmul, hconj, mul_re]
    simp only [conj_re, conj_im]
    nlinarith [sq_nonneg ((𝓕 f u).re), sq_nonneg ((𝓕 f u).im)]

  -- Adding a small second derivative puts a quadratic sign change in the transform.
  let D := SchwartzMap.derivCLM ℂ ℂ
  let a := (P 0).re / (2 * (|(D (D P) 0).re| + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  let B := P + a • D (D P)
  have hB₀ : 0 < (B 0).re := by
    have hhalf : a * (|(D (D P) 0).re| + 1) = (P 0).re / 2 := by
      have hn : |(D (D P) 0).re| + 1 ≠ 0 := by positivity
      dsimp [a]
      field_simp
    have hlo := mul_le_mul_of_nonneg_left (neg_abs_le (D (D P) 0).re) ha.le
    simp only [B, add_apply, smul_apply, add_re, real_smul, re_ofReal_mul]
    nlinarith
  have hD (F : 𝓢(ℝ, ℂ)) (hF : HasCompactSupport F) : HasCompactSupport (D F) :=
    hF.of_isClosed_subset (isClosed_tsupport _) (tsupport_derivCLM_subset ℂ F)
  have hB : HasCompactSupport B := hP.add (hD _ (hD _ hP)).smul_left
  have hfourierD (F : 𝓢(ℝ, ℂ)) (u : ℝ) :
      𝓕 (D F) u = 2 * Real.pi * I * u * 𝓕 F u := by
    have hderiv : ((D F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv F :=
      funext (derivCLM_apply ℂ F)
    simpa [D, fourier_coe, hderiv, smul_eq_mul] using
      congrFun (Real.fourier_deriv F.integrable F.differentiable
        (hderiv ▸ (D F).integrable)) u
  have hfourierB (u : ℝ) :
      𝓕 B u = (↑(1 - a * (2 * Real.pi * u) ^ 2 : ℝ) : ℂ) * 𝓕 P u := by
    simp only [B, FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
      smul_apply, hfourierD, real_smul]
    push_cast
    ring_nf
    rw [I_sq]
    ring

  -- Dilation makes the positive window as narrow as prescribed.
  let r := δ * Real.sqrt a
  have hr : 0 < r := mul_pos hδ (Real.sqrt_pos_of_pos ha)
  have hr₂ : r ^ 2 = δ ^ 2 * a := by simp [r, mul_pow, Real.sq_sqrt ha.le]
  have hc : HasCompactSupport (fun x : ℝ ↦ B (r * x)) := by
    simpa only [smul_eq_mul] using hB.comp_smul hr.ne'
  let ψ := hc.toSchwartzMap ((B.smooth ⊤).comp (by fun_prop))
  refine ⟨ψ, hc, ?_, fun u hu ↦ ?_⟩
  · simpa [ψ] using hB₀
  rw [fourier_dilate B ψ hr (fun _ ↦ rfl), hfourierB]
  have hsq : δ ^ 2 ≤ (2 * Real.pi * u) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hu 2
  have hfac : 1 - a * (2 * Real.pi * (r⁻¹ * u)) ^ 2 ≤ 0 := by
    rw [sub_nonpos, show a * (2 * Real.pi * (r⁻¹ * u)) ^ 2 =
        (2 * Real.pi * u) ^ 2 * a / r ^ 2 by ring, one_le_div (by positivity), hr₂]
    exact mul_le_mul_of_nonneg_right hsq ha.le
  simp only [real_smul, re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
    (mul_nonpos_of_nonpos_of_nonneg hfac (hnonneg _))

end FourierPNT

section TauberianPNT

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt

private abbrev mangoldt (n : ℕ) : ℂ := Λ n

private abbrev regularPart : ℂ → ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1

private theorem regularPart_eq {s : ℂ} (hs : 1 < s.re) :
    regularPart s = LSeries mangoldt s - 1 / (s - 1) := by
  have he := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
  simp only [regularPart, he, ArithmeticFunction.vonMangoldt.residueClass, Nat.totient_one,
    Nat.cast_one, inv_one, one_div, sub_left_inj]
  apply LSeries_congr
  intro n _
  simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
  exact fun hn ↦ absurd (Subsingleton.eq_one _) hn

private theorem regularPart_continuous : ContinuousOn regularPart {s | 1 ≤ s.re} :=
  ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux 1

private def smoothedSum (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∑' n, term mangoldt σ n * φ ((2 * π)⁻¹ * log (n / x))

private def poleTerm (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  (↑(x ^ (1 - σ)) : ℂ) *
    ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * φ ((2 * π)⁻¹ * u)

private theorem fourierChar_log {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * log x / (2 * π)) : ℂ) = (x : ℂ) ^ ((t : ℂ) * I) := by
  rw [fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  push_cast
  congr 1
  field_simp

private theorem smoothedSum_fourier {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ) :
    smoothedSum σ (𝓕 ψ) x = ∫ t : ℝ, LSeries mangoldt (σ + t * I) * ψ t * x ^ (t * I) := by
  calc
    _ = ∑' n, ∫ t, term mangoldt σ n * 𝐞 (-((2 * π)⁻¹ * log (n / x) * t)) • ψ t := by
      simp [smoothedSum, fourier_coe, Real.fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term mangoldt σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using (ArithmeticFunction.LSeriesSummable_vonMangoldt
          (s := (σ : ℂ)) (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp_all
      have hn' : (0 : ℝ) < n := by positivity
      have harg : -((2 * π)⁻¹ * log (n / x) * t) = t * log x / (2 * π) - t * log n / (2 * π) := by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        fourierChar_log hx, fourierChar_log hn']
      simp [term, hn, cpow_add, field]

private theorem integral_laplace {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Ioi (-log x), cexp (-z * (u : ℂ))) = (x : ℂ) ^ z / z := by
  rw [integral_exp_mul_complex_Ioi (a := -z) (by simpa) (-log x),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  push_cast
  simp [mul_comm]

private theorem poleTerm_fourier {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ) :
    poleTerm σ (𝓕 ψ) x = ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simp_rw [show ∀ u : ℝ, -u * (σ - 1) = -(σ - 1) * u from fun u ↦ by ring]
    exact exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [poleTerm]
  calc
    _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
        ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * ((2 * π)⁻¹ * u))) • ψ t := by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ := by
      rw [integral_integral_swap]
      exact (Integrable.mul_prod hint ψ.integrable.norm).mono' (by fun_prop)
        (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp])
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * ((2 * π)⁻¹ * u))) =
          ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
      rw [← mul_assoc, hI, integral_laplace hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ : ℂ) + (σ - 1 + t * I) = t * I by ring]
      ring

private def errorIntegral (ψ : 𝓢(ℝ, ℂ)) (σ x : ℝ) : ℂ :=
  ∫ t : ℝ, regularPart (σ + t * I) * ψ t * x ^ (t * I)

private theorem continuous_cpow_imag {x : ℝ} (hx : 0 < x) :
    Continuous fun t : ℝ ↦ (x : ℂ) ^ ((t : ℂ) * I) :=
  (continuous_ofReal.mul continuous_const).const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))

private theorem smoothedSum_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    smoothedSum σ (𝓕 ψ) x = errorIntegral ψ σ x + poleTerm σ (𝓕 ψ) x := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hGc : Continuous fun t : ℝ ↦ regularPart (σ + t * I) :=
    regularPart_continuous.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ regularPart (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul (continuous_cpow_imag hx)).integrable_of_hasCompactSupport
      hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ 1 / (σ + t * I - 1) * ψ t * x ^ (t * I) :=
    Continuous.integrable_of_hasCompactSupport ((by fun_prop : Continuous fun t : ℝ ↦
      1 / (σ + t * I - 1) * ψ t).mul (continuous_cpow_imag hx)) hψ.mul_left.mul_right
  rw [errorIntegral, smoothedSum_fourier ψ hx hσ, poleTerm_fourier ψ hx hσ,
    ← integral_add hint₁ hint₂]
  apply integral_congr_ae
  filter_upwards with t
  rw [regularPart_eq (hσt t)]
  ring

private theorem poleTerm_one (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    poleTerm 1 φ x = ∫ u in Ici (-log x), φ ((2 * π)⁻¹ * u) := by simp [poleTerm]

private theorem tendsto_poleTerm (ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (poleTerm · (𝓕 ψ) x) (𝓝[>] 1) (𝓝 (poleTerm 1 (𝓕 ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  simp only [poleTerm]
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 ψ ((2 * π)⁻¹ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

private theorem tendsto_errorIntegral (ψ : 𝓢(ℝ, ℂ)) (hψ : HasCompactSupport ψ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun σ ↦ errorIntegral ψ σ x) (𝓝[>] 1) (𝓝 (errorIntegral ψ 1 x)) := by
  have hcont : ContinuousOn (fun σ ↦ errorIntegral ψ σ x) (Ici 1) := by
    refine continuousOn_integral_of_compact_support hψ.isCompact ?_ fun σ t _ ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((regularPart_continuous.comp (by fun_prop) fun p hp ↦ ?_).mul
      (ψ.continuous.comp continuous_snd).continuousOn).mul
        ((continuous_cpow_imag hx).comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  exact (hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

private theorem oscillatory_limit (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, f t * x ^ (t * I)) atTop (𝓝 0) := by
  refine ((Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right
    ((tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos))
    _root_.atBot_le_cocompact).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change 𝓕 f (-log x * (2 * π)⁻¹) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm _ (f t), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 2
  push_cast
  field_simp

private theorem poleLimit (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (poleTerm 1 (𝓕 ψ)) atTop (𝓝 ((2 * π : ℝ) • ψ 0)) := by
  let f (u : ℝ) := (𝓕 ψ) ((2 * π)⁻¹ * u)
  have hf : Integrable f := (𝓕 ψ).integrable.comp_mul_left' (by positivity)
  have hi : (𝓕⁻ (𝓕 ψ)) 0 = ψ 0 := by simp
  rw [fourierInv_coe, Real.fourierInv_eq] at hi
  have hwhole : (∫ u, f u) = (2 * π : ℝ) • ψ 0 := by
    calc
      _ = |2 * π| • ∫ u : ℝ, 𝓕 ψ u :=
        Measure.integral_comp_inv_mul_left (fun u : ℝ ↦ 𝓕 ψ u) (2 * π)
      _ = _ := by simpa [abs_of_pos two_pi_pos] using congrArg ((2 * π : ℝ) • ·) hi
  have hlimit := (tendsto_integral_Iio_zero (μ := volume) (f := f)
    (tendsto_neg_atBot_iff.mpr tendsto_log_atTop)).const_sub (∫ u, f u)
  rw [← hwhole, ← sub_zero (∫ u, f u)]
  refine hlimit.congr fun x ↦ ?_
  rw [poleTerm_one]
  change (∫ u, f u) - (∫ u in Iio (-log x), f u) = ∫ u in Ici (-log x), f u
  simpa only [compl_Iio] using (setIntegral_compl measurableSet_Iio hf (s := Iio (-log x))).symm

private theorem term_real (σ : ℝ) (n : ℕ) :
    term mangoldt σ n = ((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  rw [term_of_ne_zero hn, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]

private theorem summable_smoothed (φ : 𝓢(ℝ, ℂ)) (x : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n ↦ term mangoldt σ n * φ ((2 * π)⁻¹ * log (n / x)) := by
  apply Summable.of_norm
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ))
      (by simpa using hσ)).norm.mul_right (SchwartzMap.seminorm ℝ 0 0 φ))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)


private lemma summable_non_primes_mangoldt_div :
    Summable fun n : ℕ ↦ (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ) := by
  refine (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)).congr
    fun n ↦ ?_
  have h1 : (n : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass, h1]

private lemma tendsto_schwartz_log_div (φ : 𝓢(ℝ, ℂ)) {n : ℕ} (hn : n ≠ 0) :
    Filter.Tendsto (fun x : ℝ ↦ ‖φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))‖)
      Filter.atTop (nhds 0) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 1 0 φ
  let denom (x : ℝ) : ℝ := (2 * Real.pi)⁻¹ * (Real.log x - Real.log (n : ℝ))
  have hdenom_atTop : Filter.Tendsto denom Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop (inv_pos.mpr Real.two_pi_pos) ?_
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-Real.log (n : ℝ)) Real.tendsto_log_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop hdenom_atTop)
  filter_upwards [Filter.eventually_gt_atTop ((n : ℝ) + 1)] with x hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_lt : Real.log (n : ℝ) < Real.log x := Real.log_lt_log hn_pos (by linarith)
  have hlog_div : Real.log ((n : ℝ) / x) = Real.log (n : ℝ) - Real.log x :=
    Real.log_div hn_pos.ne' hx_pos.ne'
  set u : ℝ := (2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x)
  have hu_eq : -u = denom x := by
    dsimp [u, denom]
    rw [hlog_div]
    ring
  have hdenom_pos : 0 < denom x := mul_pos (inv_pos.mpr Real.two_pi_pos) (by linarith)
  have hu_norm : ‖u‖ = denom x := by
    rw [Real.norm_eq_abs, abs_of_neg (by linarith : u < 0), hu_eq]
  have hsemi : ‖u‖ ^ 1 * ‖φ u‖ ≤ C := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 1 u
  rw [pow_one, hu_norm] at hsemi
  exact (le_div_iff₀' hdenom_pos).mpr hsemi

private theorem primesFromTest {δ : ℝ} {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    (hpos : 0 < (ψ 0).re) (hsign : ∀ u : ℝ, δ ≤ |2 * Real.pi * u| → ((𝓕 ψ) u).re ≤ 0) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ |Real.log ((p : ℝ) / x)| < δ := by
  let φ : 𝓢(ℝ, ℂ) := 𝓕 ψ
  let g (n : ℕ) : ℝ := ((if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ))
  let F (x : ℝ) (n : ℕ) : ℝ := g n * ‖φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))‖
  have hg_nonneg (n : ℕ) : 0 ≤ g n :=
    div_nonneg (by split_ifs; exacts [le_rfl, ArithmeticFunction.vonMangoldt_nonneg])
      (Nat.cast_nonneg n)
  have hg_sum : Summable g := summable_non_primes_mangoldt_div
  have hbound_sum : Summable (fun n : ℕ ↦ g n * SchwartzMap.seminorm ℝ 0 0 φ) :=
    hg_sum.mul_right _
  have hF_norm (x : ℝ) (n : ℕ) : ‖F x n‖ ≤ g n * SchwartzMap.seminorm ℝ 0 0 φ := by
    have hnn : 0 ≤ F x n := mul_nonneg (hg_nonneg n) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (hg_nonneg n)
  have hF_sum (x : ℝ) : Summable (F x) :=
    Summable.of_norm_bounded hbound_sum (hF_norm x)
  have hB_tendsto : Filter.Tendsto (fun x : ℝ ↦ ∑' n : ℕ, F x n) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑' _n : ℕ, (0 : ℝ) := tsum_zero.symm
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_)
      (Filter.Eventually.of_forall hF_norm)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, g]
    · simpa [F] using (tendsto_schwartz_log_div φ hn).const_mul (g n)
  have ht : Filter.Tendsto (fun x ↦ errorIntegral ψ 1 x + poleTerm 1 φ x) Filter.atTop
      (nhds ((2 * Real.pi : ℝ) • ψ 0)) := by
    simpa [errorIntegral, φ] using (oscillatory_limit (fun t ↦ regularPart (1 + t * I) * ψ t)).add
      (poleLimit ψ)
  have hlim_pos : 0 < ((2 * Real.pi : ℝ) • ψ 0).re := by
    simpa [real_smul, re_ofReal_mul] using mul_pos Real.two_pi_pos hpos
  have hdiff_tendsto : Filter.Tendsto
      (fun x : ℝ ↦ (errorIntegral ψ 1 x + poleTerm 1 φ x).re - ∑' n : ℕ, F x n)
      Filter.atTop (nhds (((2 * Real.pi : ℝ) • ψ 0).re - 0)) :=
    ((continuous_re.tendsto _).comp ht).sub hB_tendsto
  rw [sub_zero] at hdiff_tendsto
  have hpositive := hdiff_tendsto.eventually_const_lt hlim_pos
  filter_upwards [hpositive, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  by_contra! hnone
  have ht' := (tendsto_errorIntegral ψ hψ (zero_lt_one.trans_le hx₁)).add (tendsto_poleTerm ψ hx₁)
  have hle : (errorIntegral ψ 1 x + poleTerm 1 φ x).re ≤ ∑' n : ℕ, F x n := by
    refine le_of_tendsto ((continuous_re.tendsto _).comp ht') ?_
    refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) ↦ ?_
    change (errorIntegral ψ σ x + poleTerm σ φ x).re ≤ ∑' n : ℕ, F x n
    rw [← smoothedSum_eq hψ (zero_lt_one.trans_le hx₁) hσ, smoothedSum,
      Complex.re_tsum (summable_smoothed φ x hσ)]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (Complex.reCLM.summable (summable_smoothed φ x hσ)) (hF_sum x)
    change (term mangoldt σ n * φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))).re ≤ F x n
    rw [term_real, re_ofReal_mul]
    by_cases hp : n.Prime
    · have hnonpos : (Λ n / (n : ℝ) ^ σ) * (φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))).re ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos
        · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        · apply hsign
          simpa only [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] using hnone n hp
      exact hnonpos.trans (mul_nonneg (hg_nonneg n) (norm_nonneg _))
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [F, g]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ σ := by
          calc
            (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn1 hσ.le
        have hdiv : Λ n / (n : ℝ) ^ σ ≤ g n := by
          dsimp [g]
          rw [if_neg hp]
          exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
            (by exact_mod_cast Nat.pos_of_ne_zero hn0) hpow
        have hre : (φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))).re ≤
            ‖φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))‖ := Complex.re_le_norm _
        calc
          (Λ n / (n : ℝ) ^ σ) * (φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))).re
              ≤ (Λ n / (n : ℝ) ^ σ) * ‖φ ((2 * Real.pi)⁻¹ * Real.log ((n : ℝ) / x))‖ :=
                mul_le_mul_of_nonneg_left hre
                  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          _ ≤ F x n := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  linarith

private theorem exists_prime_linear_window {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (1 - c) * (n : ℝ) ≤ (p : ℝ) ∧ p ≤ n := by
  let δ : ℝ := min (c / 2) ((1 : ℝ) / 4)
  have hδ : 0 < δ := lt_min (half_pos hc) (by norm_num)
  obtain ⟨ψ, hψ, hpos, hsign⟩ := intervalTest hδ
  let x (n : ℕ) : ℝ := Real.exp (-δ) * (n : ℝ)
  have hx_tendsto : Filter.Tendsto x Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.exp_pos _) tendsto_natCast_atTop_atTop
  filter_upwards [hx_tendsto.eventually (primesFromTest hψ hpos hsign),
    Filter.eventually_ge_atTop 1] with n ⟨p, hp, hwin⟩ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hx_pos : 0 < x n := mul_pos (Real.exp_pos _) hn_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hl := Real.exp_lt_exp.mpr (abs_lt.mp hwin).1
  have hu := Real.exp_lt_exp.mpr (abs_lt.mp hwin).2
  rw [Real.exp_log (div_pos hp_pos hx_pos), lt_div_iff₀ hx_pos] at hl
  rw [Real.exp_log (div_pos hp_pos hx_pos), div_lt_iff₀ hx_pos] at hu
  have hup : Real.exp δ * x n = (n : ℝ) := by
    simp [x, ← mul_assoc, ← Real.exp_add]
  have hp_le_n : p ≤ n := by
    have hlt : (p : ℝ) < (n : ℝ) := by rwa [hup] at hu
    exact_mod_cast hlt.le
  have h2δ : 2 * δ ≤ c := by
    have : δ ≤ c / 2 := min_le_left _ _
    linarith
  have hlow : 1 - c ≤ Real.exp (-δ) * Real.exp (-δ) := by
    rw [← Real.exp_add, show -δ + -δ = -(2 * δ) by ring]
    linarith [Real.add_one_le_exp (-(2 * δ))]
  have hplo : (1 - c) * (n : ℝ) ≤ (p : ℝ) := by
    have h1 : (1 - c) * (n : ℝ) ≤ (Real.exp (-δ) * Real.exp (-δ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hlow hn_pos.le
    have h2 : (Real.exp (-δ) * Real.exp (-δ)) * (n : ℝ) < (p : ℝ) := by
      simpa only [x, mul_assoc] using hl
    exact (h1.trans_lt h2).le
  exact ⟨p, hp, hplo, hp_le_n⟩

end
end TauberianPNT


section ChebyshevBridge

open Filter

private lemma theta_mono_le {x y : ℝ} (hxy : x ≤ y) :
    Chebyshev.theta x ≤ Chebyshev.theta y := by
  unfold Chebyshev.theta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ Real.log_natCast_nonneg p)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxy)⟩, hp.2⟩

private lemma psi_mono_le {x y : ℝ} (hxy : x ≤ y) :
    Chebyshev.psi x ≤ Chebyshev.psi y := by
  unfold Chebyshev.psi
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  intro k hk
  rw [Finset.mem_Ioc] at hk ⊢
  exact ⟨hk.1, hk.2.trans (Nat.floor_mono hxy)⟩

private lemma exists_prime_of_theta_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.theta y < Chebyshev.theta (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ y ≤ (p : ℝ) ∧ p ≤ n := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := lt_of_not_ge fun hge ↦ not_le_of_gt (hnone p hp.2 hge) hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ Real.log_natCast_nonneg p)
  linarith

private lemma exists_primePow_of_psi_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.psi y < Chebyshev.psi (n : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ (q : ℝ) ∧ q ≤ n := by
  by_contra hnone
  push Not at hnone
  have hle : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    calc
      ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Ioc 0 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
            have hkpp : ¬ IsPrimePow k := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
      _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Ioc]
            have hky : (k : ℝ) < y :=
              lt_of_not_ge fun hge ↦ not_le_of_gt (hnone k hk.2 hge) hk.1.2
            exact ⟨hk.1.1, (Nat.le_floor_iff hy).mpr hky.le⟩
  linarith

private lemma theta_lt_of_psi_diff {η : ℝ} (hη_lo : (1 : ℝ) / 2 < η)
    (hpsi : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : 0 < η - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (η - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpsi, hlim.eventually_ge_atTop (2 * (max C 0 + 1)), eventually_ge_atTop 1]
    with n hpsi_n hbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set y : ℝ := (n : ℝ) - (n : ℝ) ^ η
  have hstrip_n : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      max C 0 * Real.sqrt (n : ℝ) :=
    (hC (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (n : ℝ)))
  have htheta_y : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hpow_gt : 2 * (max C 0 + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ η := by
    rw [Real.sqrt_eq_rpow]
    calc
      2 * (max C 0 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ (η - (1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((η - (1 : ℝ) / 2) + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ η := by ring_nf
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstrict : max C 0 * Real.sqrt (n : ℝ) < (n : ℝ) ^ η / 2 := by nlinarith
  dsimp [y] at htheta_y ⊢
  linarith

private lemma absorb_eight {η δ : ℝ} (hlt : η < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ η ≤ (n : ℝ) ^ δ / 8 := by
  have hdiff : 0 < δ - η := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ - η)) atTop atTop :=
    (tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (8 : ℝ), eventually_ge_atTop 1] with n h8 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmul : 8 * (n : ℝ) ^ η ≤ (n : ℝ) ^ δ := by
    calc
      8 * (n : ℝ) ^ η ≤ (n : ℝ) ^ (δ - η) * (n : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((δ - η) + η) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ δ := by ring_nf
  linarith

end ChebyshevBridge

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R2_H2_R1.H1 := by
  intro h1 h2 h3 δ hδ_lo hδ_hi
  suffices hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ) from
    Filter.eventually_atTop.mp hev
  by_cases hδ1 : δ = 1
  · subst hδ1
    filter_upwards [exists_prime_linear_window (by norm_num : (0 : ℝ) < 1 / 8)] with n ⟨p, hp, hlo, hhi⟩
    refine ⟨p, hp, hhi, ?_⟩
    rw [Real.rpow_one]
    linarith
  · have hδ_lt1 : δ < 1 := lt_of_le_of_ne hδ_hi hδ1
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · have htheta := theta_lt_of_psi_diff (by norm_num : (1 : ℝ) / 2 < (21 : ℝ) / 40) h1
      filter_upwards [htheta, absorb_eight hbhp, Filter.eventually_ge_atTop 1] with n hlt habs hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ_lt1.le
          _ = (n : ℝ) := Real.rpow_one _
      have hy_nn : 0 ≤ (n : ℝ) - (n : ℝ) ^ δ / 8 := by linarith
      have htheta_δ : Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 8) < Chebyshev.theta (n : ℝ) :=
        (theta_mono_le (by linarith)).trans_lt hlt
      obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt hy_nn htheta_δ
      exact ⟨p, hp, hphi, hplo⟩
    · push Not at hbhp
      by_cases hhalf : (1 : ℝ) / 2 < δ
      · let η : ℝ := ((1 : ℝ) / 2 + δ) / 2
        have hη_lo : (1 : ℝ) / 2 < η := by dsimp [η]; linarith
        have hη_lt_δ : η < δ := by dsimp [η]; linarith
        have hη_hi : η < (21 : ℝ) / 40 := hη_lt_δ.trans_le hbhp
        have htheta := theta_lt_of_psi_diff hη_lo (h2 η hη_lo hη_hi)
        filter_upwards [htheta, absorb_eight hη_lt_δ, Filter.eventually_ge_atTop 1]
          with n hlt habs hn1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hpow_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ_lt1.le
            _ = (n : ℝ) := Real.rpow_one _
        have hy_nn : 0 ≤ (n : ℝ) - (n : ℝ) ^ δ / 8 := by linarith
        have htheta_δ : Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 8) < Chebyshev.theta (n : ℝ) :=
          (theta_mono_le (by linarith)).trans_lt hlt
        obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt hy_nn htheta_δ
        exact ⟨p, hp, hphi, hplo⟩
      · push Not at hhalf
        let η : ℝ := δ / 2
        have hη_lo : 0 < η := by dsimp [η]; linarith
        have hη_lt_δ : η < δ := by dsimp [η]; linarith
        have hη_hi : η < (1 : ℝ) / 2 := hη_lt_δ.trans_le hhalf
        filter_upwards [h3 η hη_lo hη_hi, absorb_eight hη_lt_δ, Filter.eventually_ge_atTop 1]
          with n hlt habs hn1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hpow_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hδ_lt1.le
            _ = (n : ℝ) := Real.rpow_one _
        have hy_nn : 0 ≤ (n : ℝ) - (n : ℝ) ^ δ / 8 := by linarith
        have htheta_δ : Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 8) < Chebyshev.theta (n : ℝ) :=
          (theta_mono_le (by linarith)).trans_lt hlt
        obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt hy_nn htheta_δ
        exact ⟨p, hp, hphi, hplo⟩

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2
