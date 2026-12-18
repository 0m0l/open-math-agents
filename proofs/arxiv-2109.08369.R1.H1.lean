import OMAReductions.R_arxiv_2109_08369_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of Step H1 for Sharp L^p Estimates of Powers of the Complex Riesz Transform (arxiv-2109.08369.R1.H1)

We prove `OMA.R_arxiv_2109_08369_R1.H1` (Theorem 1.2 of Carbonaro–Dragičević–Kovač):
for every `k ≥ 1` and every `p > 2`, with conjugate exponent `q = p / (p - 1)`,
```
  ENNReal.ofReal (gammaRatio k p q) ≤ rieszPowNorm k p.
```

The proof avoids Bessel/Hankel functions completely via a finite geometric superposition of
complex Hermite–Gaussian Schwartz test functions:
1. **Schwartz Gaussian building blocks**:
   - Construct `gaussSchwartz t ht : 𝓢(ℂ, ℂ)` (`z ↦ exp(-π t ‖z‖²)`) by strong induction on
     the derivative order via `norm_iteratedFDeriv_smul_le` and `HasTemperateGrowth`.
   - Define `hermiteGauss k t ht : 𝓢(ℂ, ℂ)` (`z ↦ (star z)^k * exp(-π t ‖z‖²)`) and prove
     `𝓕 (hermiteGauss k t ht) ζ = (-I)^k * t^(-(k+1)) * (star ζ)^k * exp(-π ‖ζ‖² / t)`
     by induction on `k` using `SchwartzMap.lineDerivOp_fourier_eq` and the Cauchy–Riemann
     identity `(∂₁ - i ∂_I)(star ζ) = 0`.
2. **Exact scaling & Mellin evaluation of the radial profile `Φ_k`**:
   - Define `phiComplex k w = 𝓕⁻ (ξ ↦ ‖ξ‖^k * exp(-π ‖ξ‖²)) w`, show it is radial
     (`phiComplex k w = phiRadial k ‖w‖`), and prove
     `rieszPow k (hermiteGauss k t ht) x = (-I)^k * t^(-k/2) * phiRadial k (√t ‖x‖)`.
   - Using Plancherel (`fourierInv_ae_eq_Lp` from `R1`) and Cauchy–Schwarz on `{‖x‖ > 1}`
     (valid precisely because `p > 2 ⇔ q < 2`), prove `‖x‖^(-2/q) * Φ_k(x)` is integrable on `ℂ`.
   - Evaluate `∫ x, ‖x‖^(-2/q) * Φ_k(x) = π^(1/q - k/2) * Γ(1/p) * Γ(1/q + k/2) / Γ(1/q)`
     via Gaussian Mellin Fubini and `integral_fourierInv_mul_eq_of_integrable` (from `R1`).
3. **Log-polar coordinates & finite geometric superposition**:
   - Form `F_{h, N} = ∑ j < N, h e^(α j h) • hermiteGauss k (e^(j h))` (`α = 1/p + k/2`).
   - In logarithmic polar coordinates `s = log(‖z‖²)`, bound the unimodal input sum uniformly
     by `I₀ + 2 h M₀`, giving `‖F_{h, N}‖_p^p ≤ π N h I₀ (I₀ + 2 h M₀)^(p - 1)`.
   - Bound `‖rieszPow k F_{h, N}‖_p` from below via Hölder's inequality on `[-N h, 0]`.
   - Letting `N → ∞`, then `M → ∞`, then `h → 0⁺` yields `gammaRatio k p q`.
-/

namespace OMA.P_arxiv_2109_08369_R1_H1

open MeasureTheory FourierTransform Real
open scoped ENNReal ComplexInnerProductSpace ContDiff LineDeriv

open OMA.S_arxiv_2109_08369
open OMA.R_arxiv_2109_08369_R1

/-! ### Part 1: Gaussian and Hermite–Gaussian Schwartz functions -/

lemma real_exp_neg_mul_norm_sq_smooth (c : ℝ) :
    ContDiff ℝ ∞ (fun w : ℂ => Real.exp (-c * ‖w‖ ^ 2)) := by
  have hrew : (fun w : ℂ => Real.exp (-c * ‖w‖ ^ 2)) =
      (fun w : ℂ => Real.exp (-c * inner ℝ w w)) := by
    ext w
    rw [real_inner_self_eq_norm_sq]
  rw [hrew]
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

lemma fderiv_real_exp_neg_mul_norm_sq (c : ℝ) :
    fderiv ℝ (fun w : ℂ => Real.exp (-c * ‖w‖ ^ 2)) =
      fun w : ℂ => Real.exp (-c * ‖w‖ ^ 2) • ((-2 * c) • (innerSL ℝ w)) := by
  ext w v
  have h1 : HasFDerivAt (fun z : ℂ => inner ℝ z z) (2 • innerSL ℝ w) w := by
    have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
    refine h.congr_fderiv ?_
    ext u
    simp [two_smul, real_inner_comm]
  have h2 : HasFDerivAt (fun z : ℂ => -c * ‖z‖ ^ 2) ((-2 * c) • innerSL ℝ w) w := by
    have hrew : (fun z : ℂ => -c * ‖z‖ ^ 2) = fun z : ℂ => (-c) * inner ℝ z z := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [hrew]
    refine (h1.const_mul (-c)).congr_fderiv ?_
    ext u
    simp [two_smul]
    ring
  have h3 : HasFDerivAt (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2))
      (Real.exp (-c * ‖w‖ ^ 2) • ((-2 * c) • innerSL ℝ w)) w := h2.exp
  rw [h3.fderiv]

lemma decay_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    ∀ (n m : ℕ), ∃ C : ℝ, ∀ z : ℂ,
      ‖z‖ ^ m * ‖iteratedFDeriv ℝ n (fun w : ℂ => Real.exp (-c * ‖w‖ ^ 2)) z‖ ≤ C := by
  let g : ℂ → ℝ := fun w => Real.exp (-c * ‖w‖ ^ 2)
  have hg_smooth : ContDiff ℝ ∞ g := real_exp_neg_mul_norm_sq_smooth c
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro m
      refine ⟨max 1 ((m.factorial : ℝ) / c ^ m), fun z => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
      set r : ℝ := ‖z‖
      have hr : 0 ≤ r := norm_nonneg z
      by_cases hr1 : r ≤ 1
      · calc r ^ m * Real.exp (-c * r ^ 2)
            ≤ 1 ^ m * 1 := by
              apply mul_le_mul (pow_le_pow_left₀ hr hr1 m)
              · exact Real.exp_le_one_iff.mpr (by nlinarith)
              · exact (Real.exp_pos _).le
              · norm_num
          _ = 1 := by simp
          _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) := le_max_left _ _
      · push Not at hr1
        have hrm : r ^ m ≤ (r ^ 2) ^ m := by
          apply pow_le_pow_left₀ hr
          nlinarith
        have hexp : (c * r ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * r ^ 2) :=
          Real.pow_div_factorial_le_exp (c * r ^ 2) (by positivity) m
        have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hcm_pos : (0 : ℝ) < c ^ m := pow_pos hc m
        have hbound : (r ^ 2) ^ m * Real.exp (-c * r ^ 2) ≤ (m.factorial : ℝ) / c ^ m := by
          rw [show -c * r ^ 2 = -(c * r ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_iff₀ (Real.exp_pos _)]
          have h1 : (c * r ^ 2) ^ m ≤ Real.exp (c * r ^ 2) * (m.factorial : ℝ) :=
            (div_le_iff₀ hfac_pos).mp hexp
          rw [mul_pow, mul_comm (Real.exp (c * r ^ 2))] at h1
          have h2 : (r ^ 2) ^ m ≤ (m.factorial : ℝ) / c ^ m * Real.exp (c * r ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hcm_pos]
            linarith
          exact h2
        calc r ^ m * Real.exp (-c * r ^ 2)
            ≤ (r ^ 2) ^ m * Real.exp (-c * r ^ 2) :=
              mul_le_mul_of_nonneg_right hrm (Real.exp_pos _).le
          _ ≤ (m.factorial : ℝ) / c ^ m := hbound
          _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) := le_max_right _ _
    | succ k =>
      intro m
      let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := (-2 * c) • innerSL ℝ
      have hL_temp : Function.HasTemperateGrowth L := L.hasTemperateGrowth
      obtain ⟨l, CL, hCL0, hL_bound⟩ := hL_temp.norm_iteratedFDeriv_le_uniform k
      have hih_bound : ∀ i ∈ Finset.range (k + 1), ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ z : ℂ,
          ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
            ‖iteratedFDeriv ℝ (k - i) L z‖) ≤ Ci := by
        intro i hi
        have hik : i < k + 1 := Finset.mem_range.mp hi
        obtain ⟨C1, hC1⟩ := ih i hik m
        obtain ⟨C2, hC2⟩ := ih i hik (m + l)
        let B : ℝ := max C1 0 + max C2 0
        have hB0 : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
        refine ⟨(k.choose i : ℝ) * CL * 2 ^ l * B, by positivity, fun z => ?_⟩
        have h1z : (1 + ‖z‖) ^ l ≤ 2 ^ l * (1 + ‖z‖ ^ l) := by
          have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
            rcases le_total 1 ‖z‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h]; linarith
          calc (1 + ‖z‖) ^ l
              ≤ (2 * max 1 ‖z‖) ^ l := pow_le_pow_left₀ (by positivity) hmax l
            _ = 2 ^ l * (max 1 ‖z‖) ^ l := mul_pow _ _ _
            _ ≤ 2 ^ l * (1 + ‖z‖ ^ l) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rcases le_total 1 ‖z‖ with h | h
                · rw [max_eq_right h]; linarith
                · rw [max_eq_left h]; simp [pow_nonneg (norm_nonneg z) l]
        have hLi : ‖iteratedFDeriv ℝ (k - i) L z‖ ≤ CL * (1 + ‖z‖) ^ l :=
          hL_bound (k - i) (Nat.sub_le k i) z
        have hzm1 : ‖z‖ ^ m * ‖iteratedFDeriv ℝ i g z‖ ≤ max C1 0 :=
          le_trans (hC1 z) (le_max_left _ _)
        have hzm2 : ‖z‖ ^ (m + l) * ‖iteratedFDeriv ℝ i g z‖ ≤ max C2 0 :=
          le_trans (hC2 z) (le_max_left _ _)
        have hprod : ‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖ ≤ 2 ^ l * B := by
          calc ‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖
              ≤ ‖z‖ ^ m * (2 ^ l * (1 + ‖z‖ ^ l)) * ‖iteratedFDeriv ℝ i g z‖ := by
                gcongr
            _ = 2 ^ l * (‖z‖ ^ m * ‖iteratedFDeriv ℝ i g z‖ +
                  ‖z‖ ^ (m + l) * ‖iteratedFDeriv ℝ i g z‖) := by
                rw [pow_add]; ring
            _ ≤ 2 ^ l * B := by
                apply mul_le_mul_of_nonneg_left (add_le_add hzm1 hzm2) (by positivity)
        calc ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
              ‖iteratedFDeriv ℝ (k - i) L z‖)
            ≤ ‖z‖ ^ m * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ *
              (CL * (1 + ‖z‖) ^ l)) := by gcongr
          _ = (k.choose i : ℝ) * CL * (‖z‖ ^ m * (1 + ‖z‖) ^ l * ‖iteratedFDeriv ℝ i g z‖) := by ring
          _ ≤ (k.choose i : ℝ) * CL * (2 ^ l * B) := by gcongr
          _ = (k.choose i : ℝ) * CL * 2 ^ l * B := by ring
      choose Cfun hCfun using hih_bound
      refine ⟨∑ i ∈ (Finset.range (k + 1)).attach, Cfun i.1 i.2, fun z => ?_⟩
      have hfd : ‖iteratedFDeriv ℝ (k + 1) g z‖ =
          ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖ := by
        rw [← norm_iteratedFDeriv_fderiv, fderiv_real_exp_neg_mul_norm_sq c]
        rfl
      rw [hfd]
      have hleib : ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ * ‖iteratedFDeriv ℝ (k - i) L z‖ :=
        norm_iteratedFDeriv_smul_le hg_smooth L.contDiff z (WithTop.coe_le_coe.mpr le_top)
      calc ‖z‖ ^ m * ‖iteratedFDeriv ℝ k (fun w => g w • L w) z‖
          ≤ ‖z‖ ^ m * ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g z‖ * ‖iteratedFDeriv ℝ (k - i) L z‖ :=
            mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg z) m)
        _ = ∑ i ∈ (Finset.range (k + 1)).attach,
              ‖z‖ ^ m * ((k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 g z‖ *
                ‖iteratedFDeriv ℝ (k - i.1) L z‖) := by
            rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (k + 1))]
        _ ≤ ∑ i ∈ (Finset.range (k + 1)).attach, Cfun i.1 i.2 :=
            Finset.sum_le_sum fun i _ => (hCfun i.1 i.2).2 z

noncomputable def realGaussSchwartz (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℝ where
  toFun := fun z => Real.exp (-(Real.pi * t) * ‖z‖ ^ 2)
  smooth' := real_exp_neg_mul_norm_sq_smooth (Real.pi * t)
  decay' := fun m n => decay_exp_neg_mul_norm_sq (mul_pos Real.pi_pos ht) n m

lemma realGaussSchwartz_apply (t : ℝ) (ht : 0 < t) (z : ℂ) :
    realGaussSchwartz t ht z = Real.exp (-(Real.pi * t) * ‖z‖ ^ 2) := rfl

noncomputable def gaussSchwartz (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℂ :=
  (realGaussSchwartz t ht).postcompCLM Complex.ofRealCLM

lemma gaussSchwartz_apply (t : ℝ) (ht : 0 < t) (z : ℂ) :
    gaussSchwartz t ht z = ((Real.exp (-(Real.pi * t) * ‖z‖ ^ 2) : ℝ) : ℂ) := rfl

lemma gaussSchwartz_apply_cexp (t : ℝ) (ht : 0 < t) (z : ℂ) :
    gaussSchwartz t ht z = Complex.exp (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2) := by
  rw [gaussSchwartz_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma hasTemperateGrowth_star_pow (k : ℕ) :
    Function.HasTemperateGrowth (fun z : ℂ => (star z) ^ k) := by
  have h1 : Function.HasTemperateGrowth (fun z : ℂ => star z) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasTemperateGrowth
  exact h1.pow k

noncomputable def hermiteGauss (k : ℕ) (t : ℝ) (ht : 0 < t) : SchwartzMap ℂ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => (star z) ^ k) (gaussSchwartz t ht)

lemma hermiteGauss_apply (k : ℕ) (t : ℝ) (ht : 0 < t) (z : ℂ) :
    hermiteGauss k t ht z = (star z) ^ k * ((Real.exp (-(Real.pi * t) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [hermiteGauss, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_star_pow k),
    gaussSchwartz_apply, smul_eq_mul]

/-! ### Part 2: Exact Fourier transform of `hermiteGauss k t ht` -/

lemma fourier_gaussSchwartz {t : ℝ} (ht : 0 < t) (ζ : ℂ) :
    𝓕 (⇑(gaussSchwartz t ht)) ζ =
      ((t⁻¹ : ℝ) : ℂ) * ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
  have hrew : (⇑(gaussSchwartz t ht) : ℂ → ℂ) =
      fun z => Complex.exp (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2) := by
    ext z; exact gaussSchwartz_apply_cexp t ht z
  rw [hrew]
  have hb : 0 < ((Real.pi * t : ℝ) : ℂ).re := by
    simpa using mul_pos Real.pi_pos ht
  have hF := fourier_gaussian_innerProductSpace (V := ℂ) (b := ((Real.pi * t : ℝ) : ℂ)) hb ζ
  simp only [Complex.finrank_real_complex] at hF
  norm_num at hF
  have hrew2 : (fun z : ℂ => Complex.exp (-(Real.pi * t : ℂ) * (‖z‖ : ℂ) ^ 2)) =
      fun v : ℂ => Complex.exp (-((Real.pi : ℂ) * (t : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    ext z; congr 1; ring
  rw [hrew2, hF]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.ofReal_exp]
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

lemma fourier_hermiteGauss (k : ℕ) {t : ℝ} (ht : 0 < t) (ζ : ℂ) :
    𝓕 (⇑(hermiteGauss k t ht)) ζ =
      (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) * (star ζ) ^ k *
        ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
  induction k generalizing ζ with
  | zero =>
    have h0 : (⇑(hermiteGauss 0 t ht) : ℂ → ℂ) = ⇑(gaussSchwartz t ht) := by
      ext z; simp [hermiteGauss_apply, gaussSchwartz_apply]
    rw [h0, fourier_gaussSchwartz ht ζ]
    simp
  | succ k ih =>
    let f : SchwartzMap ℂ ℂ := hermiteGauss k t ht
    let Ff : SchwartzMap ℂ ℂ := 𝓕 f
    -- Express `hermiteGauss (k + 1) t ht` as `-(2 π I)⁻¹ • (inner · 1 - I • inner · I) • f`.
    have hline1 := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℂ)
    have hlineI := SchwartzMap.lineDerivOp_fourier_eq f Complex.I
    have htemp1 : Function.HasTemperateGrowth (fun z : ℂ => inner ℝ z (1 : ℂ)) :=
      ((innerSL ℝ).flip (1 : ℂ)).hasTemperateGrowth
    have htempI : Function.HasTemperateGrowth (fun z : ℂ => inner ℝ z Complex.I) :=
      ((innerSL ℝ).flip Complex.I).hasTemperateGrowth
    have hcomb_schwartz :
        (-(2 * Real.pi * Complex.I) : ℂ) • hermiteGauss (k + 1) t ht =
          (-(2 * Real.pi * Complex.I) : ℂ) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℂ)) f -
          Complex.I • ((-(2 * Real.pi * Complex.I) : ℂ) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · Complex.I) f) := by
      ext z
      simp only [smul_apply, sub_apply,
        SchwartzMap.smulLeftCLM_apply_apply htemp1, SchwartzMap.smulLeftCLM_apply_apply htempI,
        hermiteGauss_apply, smul_eq_mul, f, Complex.real_smul]
      have hre : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
      have him : inner ℝ z Complex.I = z.im := by simp [Complex.inner]
      have hstar : (z.re : ℂ) - Complex.I * (z.im : ℂ) = star z := by
        apply Complex.ext <;> simp
      rw [hre, him, pow_succ]
      calc -(2 * (Real.pi : ℂ) * Complex.I) * (star z ^ k * star z * ↑(Real.exp (-(Real.pi * t) * ‖z‖ ^ 2)))
          = -(2 * (Real.pi : ℂ) * Complex.I) * ((z.re : ℂ) - Complex.I * (z.im : ℂ)) *
              (star z ^ k * ↑(Real.exp (-(Real.pi * t) * ‖z‖ ^ 2))) := by
            rw [hstar]; ring
        _ = _ := by ring
    have hFcomb_clean :
        (-(2 * Real.pi * Complex.I) : ℂ) * 𝓕 (⇑(hermiteGauss (k + 1) t ht)) ζ =
          fderiv ℝ (⇑Ff) ζ (1 : ℂ) - Complex.I * fderiv ℝ (⇑Ff) ζ Complex.I := by
      have hLHS : ((-(2 * Real.pi * Complex.I) : ℂ) • 𝓕 (hermiteGauss (k + 1) t ht)) ζ =
          (∂_{(1 : ℂ)} Ff - Complex.I • ∂_{Complex.I} Ff) ζ := by
        have heq : (-(2 * Real.pi * Complex.I) : ℂ) • 𝓕 (hermiteGauss (k + 1) t ht) =
            ∂_{(1 : ℂ)} Ff - Complex.I • ∂_{Complex.I} Ff := by
          rw [hline1, hlineI]
          simp only [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), ← map_smul, ← map_sub]
          congr 1
        rw [heq]
      simpa [SchwartzMap.fourier_coe, SchwartzMap.lineDerivOp_apply_eq_fderiv, Ff] using hLHS
    -- Compute the derivative of `⇑Ff` using the induction hypothesis.
    set ck : ℂ := (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1))
    have hFf_eq : (⇑Ff : ℂ → ℂ) = fun w =>
        ck * (star w) ^ k * ((Real.exp (-(Real.pi / t) * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      ext w
      change 𝓕 (⇑(hermiteGauss k t ht)) w = _
      exact ih w
    have hd_star : HasFDerivAt (fun w : ℂ => star w) Complex.conjCLE.toContinuousLinearMap ζ :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    have hd_pow : HasFDerivAt (fun w : ℂ => (star w) ^ k)
        (((k : ℂ) * (star ζ) ^ (k - 1)) • Complex.conjCLE.toContinuousLinearMap) ζ := by
      refine (hd_star.pow k).congr_fderiv ?_
      ext v
      simp [nsmul_eq_mul]
    have hd_exp : HasFDerivAt (fun w : ℂ => ((Real.exp (-(Real.pi / t) * ‖w‖ ^ 2) : ℝ) : ℂ))
        ((Complex.ofRealCLM.comp (Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) •
          ((-2 * (Real.pi / t)) • innerSL ℝ ζ)))) ζ := by
      have hre : HasFDerivAt (fun w : ℂ => Real.exp (-(Real.pi / t) * ‖w‖ ^ 2))
          (Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) • ((-2 * (Real.pi / t)) • innerSL ℝ ζ)) ζ := by
        have h := ((real_exp_neg_mul_norm_sq_smooth (Real.pi / t)).differentiable (by simp) ζ).hasFDerivAt
        rwa [congrFun (fderiv_real_exp_neg_mul_norm_sq (Real.pi / t)) ζ] at h
      exact Complex.ofRealCLM.hasFDerivAt.comp ζ hre
    have hd_prod : HasFDerivAt (⇑Ff)
        ((ck * (star ζ) ^ k) • (Complex.ofRealCLM.comp (Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) •
          ((-2 * (Real.pi / t)) • innerSL ℝ ζ))) +
        (((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)) •
          (ck • (((k : ℂ) * (star ζ) ^ (k - 1)) • Complex.conjCLE.toContinuousLinearMap))) ζ := by
      rw [hFf_eq]
      exact (hd_pow.const_mul ck).mul hd_exp
    have hfd_val : ∀ v : ℂ, fderiv ℝ (⇑Ff) ζ v =
        ck * (star ζ) ^ k * ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * inner ℝ ζ v) : ℝ) : ℂ) +
        ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) * ck * (k : ℂ) * (star ζ) ^ (k - 1) * star v := by
      intro v
      rw [hd_prod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.star_def,
        smul_eq_mul]
      ring
    have hre : inner ℝ ζ (1 : ℂ) = ζ.re := by simp [Complex.inner]
    have him : inner ℝ ζ Complex.I = ζ.im := by simp [Complex.inner]
    have hstar : (ζ.re : ℂ) - Complex.I * (ζ.im : ℂ) = star ζ := by
      apply Complex.ext <;> simp
    have hcr : star (1 : ℂ) - Complex.I * star Complex.I = 0 := by simp
    have h2piI : (-(2 * (Real.pi : ℂ) * Complex.I)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsimp : fderiv ℝ (⇑Ff) ζ (1 : ℂ) - Complex.I * fderiv ℝ (⇑Ff) ζ Complex.I =
        (-(2 * (Real.pi : ℂ) * Complex.I)) *
          ((-Complex.I) ^ (k + 1) * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1 + 1)) * (star ζ) ^ (k + 1) *
            ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)) := by
      rw [hfd_val 1, hfd_val Complex.I, hre, him]
      set E : ℂ := ((Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ)
      have hfactor :
          (ck * (star ζ) ^ k * ↑(Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * ζ.re)) +
            E * ck * ↑k * (star ζ) ^ (k - 1) * star 1) -
          Complex.I * (ck * (star ζ) ^ k * ↑(Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) * (-2 * (Real.pi / t) * ζ.im)) +
            E * ck * ↑k * (star ζ) ^ (k - 1) * star Complex.I) =
          ck * (star ζ) ^ k * E * (-(2 * (Real.pi : ℂ) / (t : ℂ))) * ((ζ.re : ℂ) - Complex.I * (ζ.im : ℂ)) +
          E * ck * ↑k * (star ζ) ^ (k - 1) * (star (1 : ℂ) - Complex.I * star Complex.I) := by
        dsimp only [E]; push_cast; ring
      rw [hfactor, hcr, mul_zero, add_zero, hstar]
      have hp1 : (-Complex.I) ^ (k + 1) = (-Complex.I) ^ k * (-Complex.I) := pow_succ _ k
      have hp2 : (((t⁻¹ : ℝ) : ℂ) ^ (k + 1 + 1)) = (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) * ((t : ℂ)⁻¹) := by
        rw [pow_succ, Complex.ofReal_inv]
      have hp3 : (star ζ) ^ (k + 1) = (star ζ) ^ k * star ζ := pow_succ _ k
      rw [hp1, hp2, hp3, div_eq_mul_inv]
      dsimp only [ck]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-(2 * (Real.pi : ℂ) * (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) *
        (t : ℂ)⁻¹ * (star ζ) ^ k * star ζ * E)) * hI2
    exact mul_left_cancel₀ h2piI (hFcomb_clean.trans hsimp)

/-! ### Part 3: Radial profile `Φ_k`, scaling of `rieszPow`, and Gaussian–Mellin evaluation -/

noncomputable def rieszKernelFourier (k : ℕ) (ξ : ℂ) : ℂ :=
  ((‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ)

noncomputable def phiComplex (k : ℕ) (w : ℂ) : ℂ :=
  𝓕⁻ (rieszKernelFourier k) w

noncomputable def phiRadial (k : ℕ) (r : ℝ) : ℂ :=
  phiComplex k (r : ℂ)

lemma rieszKernelFourier_integrable (k : ℕ) :
    Integrable (rieszKernelFourier k) volume := by
  have h1 : Integrable (fun ξ : ℂ => ‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ (2 : ℝ))) volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℂ => ‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ (2 : ℝ))) volume :=
      ((continuous_norm.rpow_const (fun _ => Or.inr (Nat.cast_nonneg k))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num)))))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hlt : (∫⁻ ξ : ℂ, ‖‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ (2 : ℝ))‖ₑ) < ⊤ := by
      have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ,
          ‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ C * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
        obtain ⟨C, hC⟩ := decay_exp_neg_mul_norm_sq (c := Real.pi / 2) (by positivity) 0 k
        refine ⟨max C 0, le_max_right _ _, fun ξ => ?_⟩
        have hξ := hC ξ
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at hξ
        calc ‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)
            = (‖ξ‖ ^ k * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) *
                Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ max C 0 * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (le_trans hξ (le_max_left _ _)) (Real.exp_pos _).le
      obtain ⟨C, hC0, hC⟩ := hC
      have hg_int : Integrable (fun ξ : ℂ => C * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) volume := by
        have hg := ((realGaussSchwartz (1 / 2) (by norm_num)).integrable (μ := volume)).const_mul C
        convert hg using 1
        ext ξ
        rw [realGaussSchwartz_apply]
        congr 2; ring
      have hdom : ∀ ξ : ℂ,
          ‖‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ (2 : ℝ))‖ ≤
            C * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
        intro ξ
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast, Real.rpow_two]
        exact hC ξ
      exact (hg_int.mono' hmeas (ae_of_all _ hdom)).2
    exact hlt
  have hrew : rieszKernelFourier k =
      fun ξ : ℂ => ((‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ (2 : ℝ)) : ℝ) : ℂ) := by
    ext ξ; simp [rieszKernelFourier, Real.rpow_natCast]
  rw [hrew]
  exact Complex.ofRealCLM.integrable_comp h1

lemma rieszKernelFourier_memLp_two (k : ℕ) :
    MemLp (rieszKernelFourier k) 2 volume := by
  have hcont : Continuous (rieszKernelFourier k) := by
    unfold rieszKernelFourier
    fun_prop
  have hsq : Integrable (fun ξ : ℂ => ‖rieszKernelFourier k ξ‖ ^ 2) volume := by
    have hrew : (fun ξ : ℂ => ‖rieszKernelFourier k ξ‖ ^ 2) =
        fun ξ : ℂ => ‖ξ‖ ^ (2 * k) * Real.exp (-(2 * Real.pi) * ‖ξ‖ ^ 2) := by
      ext ξ
      simp only [rieszKernelFourier, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le),
        mul_pow, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hrew]
    obtain ⟨C, hC⟩ := decay_exp_neg_mul_norm_sq (c := Real.pi) Real.pi_pos 0 (2 * k)
    have hg_int : Integrable (fun ξ : ℂ => max C 0 * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) volume := by
      have hg := ((realGaussSchwartz 1 zero_lt_one).integrable (μ := volume)).const_mul (max C 0)
      convert hg using 1
      ext ξ
      rw [realGaussSchwartz_apply]
      congr 2; ring
    refine hg_int.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    have hξ := hC ξ
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at hξ
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖ξ‖ ^ (2 * k) * Real.exp (-(2 * Real.pi) * ‖ξ‖ ^ 2)
        = (‖ξ‖ ^ (2 * k) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ max C 0 * Real.exp (-Real.pi * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_trans hξ (le_max_left _ _)) (Real.exp_pos _).le
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  exact hsq

lemma phiComplex_continuous (k : ℕ) : Continuous (phiComplex k) := by
  unfold phiComplex
  have hcont : Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) :=
    (continuous_inner (𝕜 := ℝ)).neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont
    (rieszKernelFourier_integrable k)

lemma phiComplex_norm_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖phiComplex k w‖ ≤ M := by
  refine ⟨∫ ξ : ℂ, ‖rieszKernelFourier k ξ‖, integral_nonneg (fun _ => norm_nonneg _), fun w => ?_⟩
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma phiComplex_memLp_two (k : ℕ) : MemLp (phiComplex k) 2 volume := by
  have hae := fourierInv_ae_eq_Lp (rieszKernelFourier_integrable k) (rieszKernelFourier_memLp_two k)
  exact (Lp.memLp _).ae_eq hae.symm

lemma phiComplex_radial (k : ℕ) (w : ℂ) : phiComplex k w = phiRadial k ‖w‖ := by
  unfold phiRadial phiComplex
  by_cases hw : w = 0
  · subst hw; simp
  · set u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_ne_zero_iff.mpr hw]
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    let A : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun z => u * z
        invFun := fun z => u⁻¹ * z
        left_inv := fun z => by simp [← mul_assoc, inv_mul_cancel₀ hu_ne]
        right_inv := fun z => by simp [← mul_assoc, mul_inv_cancel₀ hu_ne]
        map_add' := fun x y => mul_add u x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        norm_map' := fun z => by simp [hu_norm] }
    have hAw : A (‖w‖ : ℂ) = w := by
      change u * (‖w‖ : ℂ) = w
      simp [u, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
    have hcomp : rieszKernelFourier k ∘ A = rieszKernelFourier k := by
      ext ξ
      simp [rieszKernelFourier, A, hu_norm]
    conv_lhs => rw [← hAw]
    rw [← Real.fourierInv_comp_linearIsometry A, hcomp]

lemma rieszPow_hermiteGauss (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    rieszPow k (⇑(hermiteGauss k t ht)) x =
      (-Complex.I) ^ k * ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
        phiRadial k (Real.sqrt t * ‖x‖) := by
  unfold rieszPow
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hae_eq : (fun ζ : ℂ => (ζ / (‖ζ‖ : ℂ)) ^ k * 𝓕 (⇑(hermiteGauss k t ht)) ζ) =ᵐ[volume]
      fun ζ : ℂ => (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1)) *
        ((‖ζ‖ ^ k * Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hae_ne] with ζ hζ
    rw [fourier_hermiteGauss k ht ζ]
    have hprod : (ζ / (‖ζ‖ : ℂ)) * star ζ = (‖ζ‖ : ℂ) := by
      have hconj : ζ * star ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj']
        norm_cast
      have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)
      rw [div_mul_eq_mul_div, hconj, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]
    calc (ζ / (‖ζ‖ : ℂ)) ^ k *
            ((-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * (star ζ) ^ k *
              ↑(Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2)))
        = (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
            ((ζ / (‖ζ‖ : ℂ)) * star ζ) ^ k * ↑(Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2)) := by
          rw [mul_pow]; ring
      _ = (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
            ↑(‖ζ‖ ^ k * Real.exp (-(Real.pi / t) * ‖ζ‖ ^ 2)) := by
          rw [hprod]; push_cast; ring
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_congr_ae hae_eq, ← Real.fourierInv_eq_fourier_neg]
  rw [Real.fourierInv_eq]
  have hpull : (∫ v : ℂ, Real.fourierChar (inner ℝ v x) •
      ((-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
        ↑(‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2)))) =
      (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
        ∫ v : ℂ, Real.fourierChar (inner ℝ v x) •
          ((‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; ext v
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull]
  -- Change of variables `v = Real.sqrt t • ξ` in the integral over `ℂ`.
  set s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hchg : (∫ v : ℂ, Real.fourierChar (inner ℝ v x) •
      ((‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      ((s ^ 2 : ℝ) : ℂ) * ∫ ξ : ℂ, Real.fourierChar (inner ℝ (s • ξ) x) •
        ((‖s • ξ‖ ^ k * Real.exp (-(Real.pi / t) * ‖s • ξ‖ ^ 2) : ℝ) : ℂ) := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
      (fun v : ℂ => Real.fourierChar (inner ℝ v x) •
        ((‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) s
    rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos))] at h
    have h2 : ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2)⁻¹ : ℝ) •
        ∫ v : ℂ, Real.fourierChar (inner ℝ v x) •
          ((‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ)) =
        ∫ v : ℂ, Real.fourierChar (inner ℝ v x) •
          ((‖v‖ ^ k * Real.exp (-(Real.pi / t) * ‖v‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.real_smul, ← mul_assoc]
      have : ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 hs_pos.ne'), Complex.ofReal_one]
      rw [this, one_mul]
    rw [← h2, ← h]
  rw [hchg]
  have hinner : ∀ ξ : ℂ, inner ℝ (s • ξ) x = inner ℝ ξ (s • x) := fun ξ => by
    rw [real_inner_smul_left, real_inner_smul_right]
  have hnorm_s : ∀ ξ : ℂ, ‖s • ξ‖ = s * ‖ξ‖ := fun ξ => by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hexp_s : ∀ ξ : ℂ, -(Real.pi / t) * ‖s • ξ‖ ^ 2 = -Real.pi * ‖ξ‖ ^ 2 := fun ξ => by
    rw [hnorm_s, mul_pow, hs_sq]
    field_simp [ht.ne']
  have hint_eq : (∫ ξ : ℂ, Real.fourierChar (inner ℝ (s • ξ) x) •
      ((‖s • ξ‖ ^ k * Real.exp (-(Real.pi / t) * ‖s • ξ‖ ^ 2) : ℝ) : ℂ)) =
      ((s ^ k : ℝ) : ℂ) * phiComplex k (s • x) := by
    unfold phiComplex rieszKernelFourier
    rw [Real.fourierInv_eq, ← integral_const_mul]
    congr 1; ext ξ
    rw [hinner, hexp_s, hnorm_s, mul_pow]
    simp only [Circle.smul_def, smul_eq_mul]
    push_cast; ring
  rw [hint_eq, phiComplex_radial, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hscalar : ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * ((s ^ 2 : ℝ) : ℂ) * ((s ^ k : ℝ) : ℂ) =
      ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hs_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hs_rpow : s ^ k = t ^ ((k : ℝ) / 2) := by
      rw [show s = t ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow t,
        ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) k, ← Real.rpow_mul ht.le]
      congr 1; ring
    rw [hs_rpow, pow_succ, mul_assoc (t⁻¹ ^ k), inv_mul_cancel₀ ht.ne', mul_one, inv_pow,
      ← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1; ring
  calc (-Complex.I) ^ k * ((t⁻¹ : ℝ) : ℂ) ^ (k + 1) *
          (((s ^ 2 : ℝ) : ℂ) * (((s ^ k : ℝ) : ℂ) * phiRadial k (s * ‖x‖)))
      = (-Complex.I) ^ k * (((t⁻¹ : ℝ) : ℂ) ^ (k + 1) * ((s ^ 2 : ℝ) : ℂ) * ((s ^ k : ℝ) : ℂ)) *
          phiRadial k (s * ‖x‖) := by ring
    _ = (-Complex.I) ^ k * ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * phiRadial k (s * ‖x‖) := by
        rw [hscalar]

/-! ### Part 4: Polar and logarithmic-polar integration on `ℂ` -/

lemma lintegral_radial_complex (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x : ℂ, f ‖x‖ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmul1 : (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f |p.1|) =
      fun p : ℝ × ℝ => (ENNReal.ofReal p.1 * f |p.1|) * (1 : ENNReal) := by
    ext p; simp
  have hprod := lintegral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
    (f := fun r : ℝ => ENNReal.ofReal r * f |r|) (g := fun _ : ℝ => (1 : ENNReal))
    (ENNReal.continuous_ofReal.measurable.mul (hf.comp continuous_abs.measurable)).aemeasurable
    aemeasurable_const
  rw [hmul1, hprod]
  have h1 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f |r| =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [abs_of_pos hr]
  have h2 : ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) = ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_one, Real.volume_Ioo]
    congr 1; ring
  rw [h1, h2, mul_comm]

lemma lintegral_log_polar_complex (H : ℝ → ENNReal) (hH : Measurable H) :
    ∫⁻ x : ℂ, ‖x‖ₑ ^ (-2 : ℝ) * H (Real.log (‖x‖ ^ 2)) =
      ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, H s := by
  have hmeas_f : Measurable (fun r : ℝ => ENNReal.ofReal r ^ (-2 : ℝ) * H (Real.log (r ^ 2))) :=
    (ENNReal.continuous_ofReal.measurable.pow_const (-2 : ℝ)).mul
      (hH.comp (Real.measurable_log.comp (measurable_id.pow_const 2)))
  have hrad := lintegral_radial_complex (fun r => ENNReal.ofReal r ^ (-2 : ℝ) * H (Real.log (r ^ 2))) hmeas_f
  have hrew : (fun x : ℂ => ‖x‖ₑ ^ (-2 : ℝ) * H (Real.log (‖x‖ ^ 2))) =
      fun x : ℂ => ENNReal.ofReal ‖x‖ ^ (-2 : ℝ) * H (Real.log (‖x‖ ^ 2)) := by
    ext x; rw [ofReal_norm]
  rw [hrew, hrad]
  have hsub : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * (ENNReal.ofReal r ^ (-2 : ℝ) * H (Real.log (r ^ 2))) =
      ENNReal.ofReal (1 / 2) * ∫⁻ s : ℝ, H s := by
    have himg : (fun s : ℝ => Real.exp (s / 2)) '' Set.univ = Set.Ioi (0 : ℝ) := by
      ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
      constructor
      · rintro ⟨s, rfl⟩; exact Real.exp_pos _
      · intro hr; exact ⟨2 * Real.log r, by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hr]⟩
    have hderiv : ∀ s ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (fun u : ℝ => Real.exp (u / 2)) ((1 / 2) * Real.exp (s / 2)) Set.univ s := by
      intro s _
      have h : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) ((1 / 2) * Real.exp (s / 2)) s := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
      exact h.hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ => Real.exp (s / 2)) Set.univ := fun a _ b _ h => by
      have h1 := Real.exp_injective h
      linarith
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj]
    rw [Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext s
    have hexp_pos : 0 < Real.exp (s / 2) := Real.exp_pos _
    rw [abs_of_pos (mul_pos (by norm_num) hexp_pos)]
    have hlog : Real.log (Real.exp (s / 2) ^ 2) = s := by
      rw [← Real.exp_nat_mul, Real.log_exp]; ring
    rw [hlog]
    have hcancel : ENNReal.ofReal (1 / 2 * Real.exp (s / 2)) *
        (ENNReal.ofReal (Real.exp (s / 2)) * ENNReal.ofReal (Real.exp (s / 2)) ^ (-2 : ℝ)) =
        ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      have h1 : ENNReal.ofReal (Real.exp (s / 2)) *
          (ENNReal.ofReal (Real.exp (s / 2)) * ENNReal.ofReal (Real.exp (s / 2)) ^ (-2 : ℝ)) = 1 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hexp_pos.le, ← sq,
          ENNReal.ofReal_rpow_of_pos hexp_pos, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← Real.rpow_two, ← Real.rpow_add hexp_pos]
        norm_num
      rw [h1, mul_one]
    calc ENNReal.ofReal (1 / 2 * Real.exp (s / 2)) *
            (ENNReal.ofReal (Real.exp (s / 2)) * (ENNReal.ofReal (Real.exp (s / 2)) ^ (-2 : ℝ) * H s))
        = (ENNReal.ofReal (1 / 2 * Real.exp (s / 2)) *
            (ENNReal.ofReal (Real.exp (s / 2)) * ENNReal.ofReal (Real.exp (s / 2)) ^ (-2 : ℝ))) * H s := by
          ring
      _ = ENNReal.ofReal (1 / 2) * H s := by rw [hcancel]
  rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

lemma integral_log_polar_complex (H : ℝ → ℂ) :
    ∫ x : ℂ, ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (‖x‖ ^ 2)) =
      (Real.pi : ℂ) * ∫ s : ℝ, H s := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [Complex.norm_polarCoord_symm, Complex.real_smul]
  have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (p.1 : ℂ) * (((|p.1| ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (|p.1| ^ 2))) =
      (∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (|r| ^ 2)))) *
        ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (f := fun r : ℝ => (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (|r| ^ 2))))
      (g := fun _ : ℝ => (1 : ℂ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
    simpa [Measure.volume_eq_prod] using h
  rw [hprod]
  have hang : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    push_cast; ring
  rw [hang]
  have hrad : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (|r| ^ 2))) =
      ((1 / 2 : ℝ) : ℂ) * ∫ s : ℝ, H s := by
    have hcongr : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) * (((|r| ^ (-2 : ℝ) : ℝ) : ℂ) * H (Real.log (|r| ^ 2))) =
        ∫ r in Set.Ioi (0 : ℝ), ((r⁻¹ : ℝ) : ℂ) * H (Real.log (r ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [abs_of_pos hr, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      norm_num [Real.rpow_neg_one]
    rw [hcongr]
    have himg : (fun s : ℝ => Real.exp (s / 2)) '' Set.univ = Set.Ioi (0 : ℝ) := by
      ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
      constructor
      · rintro ⟨s, rfl⟩; exact Real.exp_pos _
      · intro hr; exact ⟨2 * Real.log r, by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hr]⟩
    have hderiv : ∀ s ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (fun u : ℝ => Real.exp (u / 2)) ((1 / 2) * Real.exp (s / 2)) Set.univ s := by
      intro s _
      have h : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) ((1 / 2) * Real.exp (s / 2)) s := by
        simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_id' s).div_const 2).exp
      exact h.hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ => Real.exp (s / 2)) Set.univ := fun a _ b _ h => by
      have h1 := Real.exp_injective h
      linarith
    rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
      Measure.restrict_univ, ← integral_const_mul]
    congr 1; ext s
    have hexp_pos : 0 < Real.exp (s / 2) := Real.exp_pos _
    rw [abs_of_pos (mul_pos (by norm_num) hexp_pos), Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    have hlog : Real.log (Real.exp (s / 2) ^ 2) = s := by
      rw [← Real.exp_nat_mul, Real.log_exp]; ring
    rw [hlog, mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]
  rw [hrad]
  push_cast; ring

/-! ### Part 5: Integrability and exact Gaussian–Mellin evaluation of `‖x‖^(-2/q) * Φ_k(x)` -/

lemma integrableOn_rpow_mul_exp_neg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ (a - 1) * Real.exp (-b * s)) (Set.Ioi 0) volume := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent ha
  have himg : (fun s : ℝ => b * s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨s, hs, hsu⟩ => hsu ▸ mul_pos hb hs,
      fun hu => ⟨u / b, div_pos hu hb, mul_div_cancel₀ u hb.ne'⟩⟩
  have hd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => b * x) b (Set.Ioi 0) s := fun s _ => by
    simpa [mul_one] using ((hasDerivAt_id' s).const_mul b).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => b * x) (Set.Ioi 0) := fun _ _ _ _ h => mul_left_cancel₀ hb.ne' h
  rw [← himg] at h1
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj _).mp h1
  refine IntegrableOn.congr_fun (h2.const_mul (b⁻¹ * b ^ (-(a - 1)))) (fun s hs => ?_) measurableSet_Ioi
  have hs0 : 0 < s := hs
  rw [abs_of_pos hb, smul_eq_mul, Real.mul_rpow hb.le hs0.le]
  have hbc : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hneg : -(b * s) = -b * s := by ring
  rw [hneg]
  calc b⁻¹ * b ^ (-(a - 1)) * (b * (Real.exp (-b * s) * (b ^ (a - 1) * s ^ (a - 1))))
      = (b⁻¹ * b) * (b ^ (-(a - 1)) * b ^ (a - 1)) * (s ^ (a - 1) * Real.exp (-b * s)) := by ring
    _ = s ^ (a - 1) * Real.exp (-b * s) := by rw [inv_mul_cancel₀ hb.ne', hbc, one_mul, one_mul]

lemma integrable_rpow_mul_phiComplex (k : ℕ) {p : ℝ} (hp : 2 < p) :
    Integrable (fun x : ℂ => ((‖x‖ ^ (-2 / (p / (p - 1))) : ℝ) : ℂ) * phiComplex k x) volume := by
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by
    dsimp only [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq2 : q < 2 := by
    dsimp only [q]; rw [div_lt_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hq_pos : 0 < q := by linarith
  have hmeas : AEStronglyMeasurable
      (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) volume := by
    have hm1 : Measurable (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const (-2 / q))
    exact hm1.aestronglyMeasurable.mul (phiComplex_continuous k).aestronglyMeasurable
  let B : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  -- Part A: Integrable on the unit ball `B` using boundedness of `phiComplex k`.
  have hOnB : IntegrableOn (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) B volume := by
    obtain ⟨M, hM0, hM⟩ := phiComplex_norm_le k
    have hrad_B : ∫⁻ x : ℂ, B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x < ⊤ := by
      have hrew : (fun x : ℂ => B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x) =
          fun x : ℂ => (if ‖x‖ ≤ 1 then ENNReal.ofReal ‖x‖ ^ (-2 / q) else 0) := by
        ext x; by_cases hx : ‖x‖ ≤ 1
        · have hxB : x ∈ B := by simpa [B] using hx
          simp [hx, hxB, ofReal_norm]
        · have hxB : x ∉ B := by simpa [B] using hx
          simp [hx, hxB]
      rw [hrew, lintegral_radial_complex (fun r => if r ≤ 1 then ENNReal.ofReal r ^ (-2 / q) else 0)
        (Measurable.ite measurableSet_Iic (ENNReal.continuous_ofReal.measurable.pow_const _) measurable_const)]
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      have hIoc : ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal r * (if r ≤ 1 then ENNReal.ofReal r ^ (-2 / q) else 0) =
          ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ (1 - 2 / q)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext r
        by_cases h1 : 0 < r
        · by_cases h2 : r ≤ 1
          · simp only [Set.mem_Ioi, Set.mem_Ioc, h1, h2, and_self, Set.indicator_of_mem, ↓reduceIte]
            rw [ENNReal.ofReal_rpow_of_pos h1, ← ENNReal.ofReal_mul h1.le,
              show r * r ^ (-2 / q) = r ^ (1 - 2 / q) from by
                nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add h1]; ring_nf]
          · simp [Set.mem_Ioi, Set.mem_Ioc, h1, h2]
        · simp [Set.mem_Ioi, Set.mem_Ioc, h1]
      rw [hIoc]
      have hexp : (-1 : ℝ) < 1 - 2 / q := by
        have h : 2 / q < 2 := by rw [div_lt_iff₀ hq_pos]; linarith
        linarith
      have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ (1 - 2 / q)) (Set.Ioc 0 1) volume :=
        intervalIntegral.intervalIntegrable_rpow' hexp |>.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => Real.rpow_nonneg hr.1.le _))]
      exact ENNReal.ofReal_lt_top
    refine ⟨hmeas.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ x in B, ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ ≤
        ENNReal.ofReal M * ∫⁻ x : ℂ, B.indicator (fun y => ‖y‖ₑ ^ (-2 / q)) x := by
      rw [← lintegral_indicator hB_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · simp only [hx, Set.indicator_of_mem, enorm_mul]
        rw [mul_comm (ENNReal.ofReal M)]
        apply mul_le_mul'
        · rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← ofReal_norm]
          by_cases hx0 : x = 0
          · subst hx0
            have hneg : -2 / q < 0 := by rw [div_lt_iff₀ hq_pos]; norm_num
            simp [Real.zero_rpow hneg.ne]
          · rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx0)]
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
      · simp [hx]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrad_B)
  -- Part B: Integrable on `Bᶜ` via Cauchy–Schwarz (`phiComplex k ∈ L^2` and `‖x‖^(-2/q) ∈ L^2(Bᶜ)`).
  have hOnBc : IntegrableOn (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) Bᶜ volume := by
    let g : ℂ → ℂ := Bᶜ.indicator (fun x => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ))
    have hg_meas : AEStronglyMeasurable g volume :=
      (Complex.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.pow_const (-2 / q))).aestronglyMeasurable.indicator hB_meas.compl
    have hg_L2 : MemLp g 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hg_meas]
      refine ⟨hg_meas.norm.pow 2, ?_⟩
      rw [HasFiniteIntegral]
      have hrad_Bc : ∫⁻ x : ℂ, ‖‖g x‖ ^ 2‖ₑ < ⊤ := by
        have hrew : (fun x : ℂ => ‖‖g x‖ ^ 2‖ₑ) =
            fun x : ℂ => if 1 < ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-4 / q)) else 0 := by
          ext x
          by_cases hx : 1 < ‖x‖
          · have hxBc : x ∈ Bᶜ := by simpa [B] using hx
            have hpos : 0 < ‖x‖ := by linarith
            simp only [g, hxBc, Set.indicator_of_mem, hx, ↓reduceIte,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
              ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
            congr 1
            rw [← Real.rpow_two, ← Real.rpow_mul hpos.le]
            congr 1; ring
          · have hxBc : x ∉ Bᶜ := by simpa [B] using hx
            simp [g, hxBc, hx]
        rw [hrew, lintegral_radial_complex (fun r => if 1 < r then ENNReal.ofReal (r ^ (-4 / q)) else 0)
          (Measurable.ite measurableSet_Ioi
            (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const _)) measurable_const)]
        apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        have hIoi : ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal r * (if 1 < r then ENNReal.ofReal (r ^ (-4 / q)) else 0) =
            ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r ^ (1 - 4 / q)) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          congr 1; ext r
          by_cases h1 : 1 < r
          · have h0 : 0 < r := by linarith
            simp only [Set.mem_Ioi, h0, h1, Set.indicator_of_mem, ↓reduceIte]
            rw [← ENNReal.ofReal_mul h0.le]
            congr 1
            nth_rw 1 [← Real.rpow_one r]
            rw [← Real.rpow_add h0]
            ring_nf
          · simp [Set.mem_Ioi, h1]
        rw [hIoi]
        have hexp : 1 - 4 / q < -1 := by
          have h : 2 < 4 / q := by rw [lt_div_iff₀ hq_pos]; linarith
          linarith
        have hint_Ioi : IntegrableOn (fun r : ℝ => r ^ (1 - 4 / q)) (Set.Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => Real.rpow_nonneg (by have : 1 < r := hr; linarith) _))]
        exact ENNReal.ofReal_lt_top
      exact hrad_Bc
    have hmul : Integrable (fun x : ℂ => g x * phiComplex k x) volume :=
      hg_L2.integrable_mul (phiComplex_memLp_two k)
    have heq : (fun x : ℂ => g x * phiComplex k x) =
        Bᶜ.indicator (fun x : ℂ => ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x) := by
      ext x; by_cases hx : x ∈ Bᶜ <;> simp [g, hx]
    rwa [heq, integrable_indicator_iff hB_meas.compl] at hmul
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hOnB.union hOnBc

lemma integral_rpow_mul_phiComplex (k : ℕ) {p : ℝ} (hp : 2 < p) :
    ∫ x : ℂ, ((‖x‖ ^ (-2 / (p / (p - 1))) : ℝ) : ℂ) * phiComplex k x =
      ((Real.pi ^ (1 / (p / (p - 1)) - (k : ℝ) / 2) *
        (Real.Gamma (1 / p) * Real.Gamma (1 / (p / (p - 1)) + (k : ℝ) / 2) /
          Real.Gamma (1 / (p / (p - 1)))) : ℝ) : ℂ) := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hGamma_q_pos : 0 < Real.Gamma (1 / q) := Real.Gamma_pos_of_pos (by positivity)
  have hGamma_p_pos : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (by positivity)
  -- Express `‖x‖^(-2/q)` as a Gaussian Mellin integral for `x ≠ 0`.
  have hmellin : ∀ x : ℂ, x ≠ 0 →
      ‖x‖ ^ (-2 / q) = (Real.pi ^ (1 / q) / Real.Gamma (1 / q)) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) := by
    intro x hx
    have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / q - 1) (b := Real.pi * ‖x‖ ^ 2)
      zero_lt_one (by linarith [div_pos zero_lt_one hq_pos]) hpos
    simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hG
    rw [hG, Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖),
      ← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
    have hpi_cancel : Real.pi ^ (1 / q) * Real.pi ^ (-(1 / q)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
    have hexp_eq : 2 * -(1 / q) = -2 / q := by ring
    rw [hexp_eq]
    calc ‖x‖ ^ (-2 / q)
        = (Real.pi ^ (1 / q) * Real.pi ^ (-(1 / q))) * (Real.Gamma (1 / q) / Real.Gamma (1 / q)) *
            ‖x‖ ^ (-2 / q) := by rw [hpi_cancel, div_self hGamma_q_pos.ne', one_mul, one_mul]
      _ = Real.pi ^ (1 / q) / Real.Gamma (1 / q) *
            (Real.pi ^ (-(1 / q)) * ‖x‖ ^ (-2 / q) * Real.Gamma (1 / q)) := by ring
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
  -- Step 1: Replace `‖x‖^(-2/q)` by the Mellin integral and swap `∫ x` and `∫ s`.
  have hstep1 : ∫ x : ℂ, ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x =
      ((Real.pi ^ (1 / q) / Real.Gamma (1 / q) : ℝ) : ℂ) *
        ∫ x : ℂ, ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [hmellin x hx, Complex.ofReal_mul, mul_assoc]
    congr 1
    have hof : ((∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) =
        ∫ s in Set.Ioi (0 : ℝ), ((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.integral_comp_comm (integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos)).symm
    rw [hof, ← integral_mul_const]
  -- Joint integrability of `(x, s) ↦ s^(1/q-1) * exp(-(π ‖x‖^2) * s) * phiComplex k x` on `ℂ × Ioi 0`.
  have hjoint1 : Integrable
      (fun p : ℂ × ℝ => ((p.2 ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
        phiComplex k p.1)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hmeas1 : AEStronglyMeasurable
        (fun p : ℂ × ℝ => ((p.2 ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
          phiComplex k p.1)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hm_norm2 : Measurable (fun p : ℂ × ℝ => ‖p.1‖ ^ 2) :=
        (continuous_norm.measurable.comp measurable_fst).pow_const 2
      have hm : Measurable (fun p : ℂ × ℝ =>
          ((p.2 ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖p.1‖ ^ 2) * p.2) : ℝ) : ℂ) *
            phiComplex k p.1) :=
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_snd.pow_const (1 / q - 1)).mul
            (Real.continuous_exp.measurable.comp
              (((measurable_const.mul hm_norm2).neg).mul measurable_snd)))).mul
          ((phiComplex_continuous k).measurable.comp measurable_fst)
      exact hm.aestronglyMeasurable
    refine ⟨hmeas1, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas1.enorm]
    have hinner : ∀ᵐ x : ℂ ∂volume,
        ∫⁻ s in Set.Ioi (0 : ℝ),
            ‖((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x‖ₑ =
          ENNReal.ofReal (Real.Gamma (1 / q) / Real.pi ^ (1 / q)) *
            ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ := by
      filter_upwards [hae_ne] with x hx
      have hpos : 0 < Real.pi * ‖x‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
      have hfactor : ∀ s ∈ Set.Ioi (0 : ℝ),
          ‖((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x‖ₑ =
            ENNReal.ofReal (s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s)) * ‖phiComplex k x‖ₑ := by
        intro s hs
        rw [enorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hfactor, lintegral_mul_const _ (by measurability)]
      have hint_s : IntegrableOn (fun s : ℝ => s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))]
      have hval : ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) =
          (Real.Gamma (1 / q) / Real.pi ^ (1 / q)) * ‖x‖ ^ (-2 / q) := by
        have hpiq_ne : Real.pi ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        rw [hmellin x hx, ← mul_assoc]
        have hcancel : Real.Gamma (1 / q) / Real.pi ^ (1 / q) * (Real.pi ^ (1 / q) / Real.Gamma (1 / q)) = 1 := by
          field_simp [hGamma_q_pos.ne', hpiq_ne]
        rw [hcancel, one_mul]
      rw [hval, ENNReal.ofReal_mul (by positivity), mul_assoc, enorm_mul]
      congr 2
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [lintegral_congr_ae hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrable_rpow_mul_phiComplex k hp).2
  -- Swap `∫ x` and `∫ s`!
  rw [hstep1, MeasureTheory.integral_integral_swap hjoint1]
  -- Step 2: For each `s > 0`, apply Fourier Fubini to `∫ x, exp(-π s ‖x‖^2) * phiComplex k x`.
  have hparseval : ∀ s ∈ Set.Ioi (0 : ℝ),
      ∫ x : ℂ, ((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x =
        ∫ ξ : ℂ, ((s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hpull : ∫ x : ℂ, ((s ^ (1 / q - 1) * Real.exp (-(Real.pi * ‖x‖ ^ 2) * s) : ℝ) : ℂ) * phiComplex k x =
        ((s ^ (1 / q - 1) : ℝ) : ℂ) * ∫ x : ℂ, 𝓕⁻ (rieszKernelFourier k) x * gaussSchwartz s hs_pos x := by
      rw [← integral_const_mul]
      congr 1; ext x
      rw [gaussSchwartz_apply, phiComplex]
      have hexp : -(Real.pi * ‖x‖ ^ 2) * s = -(Real.pi * s) * ‖x‖ ^ 2 := by ring
      rw [hexp]; push_cast; ring
    rw [hpull]
    have hFub := integral_fourierInv_mul_eq_of_integrable (rieszKernelFourier_integrable k)
      ((gaussSchwartz s hs_pos).integrable (μ := volume))
    rw [hFub, ← integral_const_mul]
    congr 1; ext ξ
    have hFinv_gauss : 𝓕⁻ (⇑(gaussSchwartz s hs_pos)) ξ =
        ((s⁻¹ : ℝ) : ℂ) * ((Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Real.fourierInv_eq_fourier_neg, fourier_gaussSchwartz hs_pos (-ξ), norm_neg]
    rw [hFinv_gauss, rieszKernelFourier]
    have hspow : s ^ (1 / q - 1) * s⁻¹ = s ^ (1 / q - 2) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; congr 1; ring
    calc ((s ^ (1 / q - 1) : ℝ) : ℂ) *
            (((‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
              (((s⁻¹ : ℝ) : ℂ) * ((Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) : ℝ) : ℂ)))
        = (((s ^ (1 / q - 1) * s⁻¹) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hspow]
  rw [setIntegral_congr_fun measurableSet_Ioi hparseval]
  -- Integrability of the outer `ξ`-integrand `‖ξ‖^(k - 2/p) * exp(-π ‖ξ‖^2)`.
  have houter_int : Integrable (fun ξ : ℂ => ‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) volume := by
    have hmeas_ξ : AEStronglyMeasurable
        (fun ξ : ℂ => ‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) volume :=
      ((continuous_norm.measurable.pow_const ((k : ℝ) - 2 / p)).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_norm.measurable.pow_const 2)))).aestronglyMeasurable
    refine ⟨hmeas_ξ, ?_⟩
    rw [HasFiniteIntegral]
    have hrew_l : (fun ξ : ℂ => ‖‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)‖ₑ) =
        fun ξ : ℂ => ENNReal.ofReal (‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by
      ext ξ; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hrew_l, lintegral_radial_complex (fun r => ENNReal.ofReal (r ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * r ^ 2)))
      (ENNReal.continuous_ofReal.measurable.comp ((measurable_id.pow_const _).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))))]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    have h1 : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * ENNReal.ofReal (r ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * r ^ 2)) =
          ENNReal.ofReal (r ^ ((k : ℝ) - 2 / p + 1) * Real.exp (-Real.pi * r ^ 2)) := by
      intro r hr
      rw [← ENNReal.ofReal_mul hr.le]
      congr 1
      rw [← mul_assoc, show r * r ^ ((k : ℝ) - 2 / p) = r ^ ((k : ℝ) - 2 / p + 1) from by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr]; ring_nf]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hG_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((1 / q + (k : ℝ) / 2) - 1))
        (Set.Ioi 0) volume := Real.GammaIntegral_convergent (by positivity)
    have hsub_u : IntegrableOn (fun r : ℝ => r ^ ((k : ℝ) - 2 / p + 1) * Real.exp (-Real.pi * r ^ 2))
        (Set.Ioi 0) volume := by
      have himg : (fun r : ℝ => Real.pi * r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨r, hr, rfl⟩; positivity
        · intro hu; exact ⟨Real.sqrt (u / Real.pi), Real.sqrt_pos.mpr (div_pos hu Real.pi_pos), by
            rw [Real.sq_sqrt (div_nonneg hu.le Real.pi_pos.le), mul_div_cancel₀ _ Real.pi_ne_zero]⟩
      have hd : ∀ r ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) (Set.Ioi 0) r := by
        intro r _
        have h : HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r := by
          refine ((hasDerivAt_pow 2 r).const_mul Real.pi).congr_deriv ?_
          ring
        exact h.hasDerivWithinAt
      have hinj : Set.InjOn (fun x : ℝ => Real.pi * x ^ 2) (Set.Ioi 0) := fun a ha b hb h => by
        have hsq : a ^ 2 = b ^ 2 := mul_left_cancel₀ Real.pi_ne_zero h
        nlinarith [Set.mem_Ioi.mp ha, Set.mem_Ioi.mp hb]
      rw [← himg] at hG_int
      have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj _).mp hG_int
      have hconst := hpull.const_mul ((2 * Real.pi)⁻¹ * Real.pi ^ (1 / p - (k : ℝ) / 2))
      refine IntegrableOn.congr_fun hconst (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := hr
      rw [abs_of_pos (by positivity), smul_eq_mul, Real.mul_rpow Real.pi_pos.le (sq_nonneg r)]
      nth_rw 2 [← Real.rpow_two r]
      rw [← Real.rpow_mul hr0.le]
      have hexp_pi : 1 / p - (k : ℝ) / 2 + (1 / q + (k : ℝ) / 2 - 1) = 0 := by linarith [hpq]
      have hpi_c : Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.pi ^ (1 / q + (k : ℝ) / 2 - 1) = 1 := by
        rw [← Real.rpow_add Real.pi_pos, hexp_pi, Real.rpow_zero]
      have hr_c : r * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1)) = r ^ ((k : ℝ) - 2 / p + 1) := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]
        have h2p : 2 / p = 2 * (1 / p) := by ring
        congr 1; linarith [hpq, h2p]
      have hneg_r : -(Real.pi * r ^ 2) = -Real.pi * r ^ 2 := by ring
      rw [hneg_r]
      calc (2 * Real.pi)⁻¹ * Real.pi ^ (1 / p - (k : ℝ) / 2) *
              (2 * Real.pi * r * (Real.exp (-Real.pi * r ^ 2) *
                (Real.pi ^ (1 / q + (k : ℝ) / 2 - 1) * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1)))))
          = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) *
              (Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.pi ^ (1 / q + (k : ℝ) / 2 - 1)) *
              ((r * r ^ (2 * (1 / q + (k : ℝ) / 2 - 1))) * Real.exp (-Real.pi * r ^ 2)) := by ring
        _ = r ^ ((k : ℝ) - 2 / p + 1) * Real.exp (-Real.pi * r ^ 2) := by
            rw [inv_mul_cancel₀ (by positivity), hpi_c, hr_c, one_mul, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_u
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le))]
    exact ENNReal.ofReal_lt_top
  -- Step 3: Swap `∫ s` and `∫ ξ` on the nonnegative real integrand!
  have hjoint2 : Integrable
      (fun p : ℝ × ℂ => ((p.1 ^ (1 / q - 2) * Real.exp (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
        (‖p.2‖ ^ k * Real.exp (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hmeas2 : AEStronglyMeasurable
        (fun p : ℝ × ℂ => ((p.1 ^ (1 / q - 2) * Real.exp (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
          (‖p.2‖ ^ k * Real.exp (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hm : Measurable (fun p : ℝ × ℂ =>
          ((p.1 ^ (1 / q - 2) * Real.exp (-(Real.pi / p.1) * ‖p.2‖ ^ 2) *
            (‖p.2‖ ^ k * Real.exp (-Real.pi * ‖p.2‖ ^ 2)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_fst.pow_const (1 / q - 2)).mul
            (Real.continuous_exp.measurable.comp
              ((measurable_const.div measurable_fst).neg.mul
                ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))).mul
            (((continuous_norm.measurable.comp measurable_snd).pow_const k).mul
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))))
      exact hm.aestronglyMeasurable
    refine ⟨hmeas2, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas2.enorm]
    have hinner2 : ∀ᵐ ξ : ℂ ∂volume,
        ∫⁻ s in Set.Ioi (0 : ℝ),
            ‖((s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
              (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
            (‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2))) := by
      filter_upwards [hae_ne] with ξ hξ
      have hpos : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
      have hrew_s : ∀ s ∈ Set.Ioi (0 : ℝ),
          ‖((s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (s ^ (1 / q - 2) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * s⁻¹)) *
            ENNReal.ofReal (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by
        intro s hs
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)),
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
        congr 4; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew_s, lintegral_mul_const _ (by measurability)]
      have himg : (fun t : ℝ => t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext s; simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
        · intro hs; exact ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 0) t := fun t ht =>
        (hasDerivAt_inv ht.ne').hasDerivWithinAt
      have hinj : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioi 0) := fun a _ b _ h => inv_injective h
      have hchg_t : ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (s ^ (1 / q - 2) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * s⁻¹)) =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)) := by
        conv_lhs => rw [← himg]
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht)),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg t)), inv_inv]
        congr 1
        have hpow : (t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_two, ← Real.rpow_neg ht.le,
            ← Real.rpow_add ht]
          congr 1; linarith [hpq]
        calc (t ^ 2)⁻¹ * ((t⁻¹) ^ (1 / q - 2) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t))
            = ((t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2)) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t) := by ring
          _ = t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t) := by rw [hpow]
      rw [hchg_t]
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))]
      have hGt := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / p - 1) (b := Real.pi * ‖ξ‖ ^ 2)
        zero_lt_one (by linarith [div_pos zero_lt_one hp_pos]) hpos
      simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hGt
      rw [hGt, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖)]
      nth_rw 1 [← Real.rpow_two ‖ξ‖]
      rw [← Real.rpow_mul (norm_nonneg ξ), ← Real.rpow_natCast ‖ξ‖ k]
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hpow_ξ : ‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ) = ‖ξ‖ ^ ((k : ℝ) - 2 / p) := by
        rw [← Real.rpow_add hξpos]; congr 1; ring
      calc (Real.pi ^ (-(1 / p)) * ‖ξ‖ ^ (2 * -(1 / p))) * Real.Gamma (1 / p) *
              (‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ 2))
          = Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
              ((‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by ring
        _ = Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
              (‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by rw [hpow_ξ]
    rw [lintegral_congr_ae hinner2]
    have hconst_int := houter_int.const_mul (Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)))
    rw [← ofReal_integral_eq_lintegral_ofReal hconst_int (ae_of_all _ (fun _ => by positivity))]
    exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_integral_swap hjoint2]
  -- Evaluate the inner `s`-integral for each `ξ ≠ 0` and then the outer `ξ`-integral!
  have hinner_val : ∀ᵐ ξ : ℂ ∂volume,
      ∫ s in Set.Ioi (0 : ℝ),
          ((s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) =
        ((Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) : ℝ) : ℂ) *
          ((‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hae_ne] with ξ hξ
    have hpos : 0 < Real.pi * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hreal_int : ∫ s in Set.Ioi (0 : ℝ),
        s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) =
        Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
          (‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by
      rw [integral_mul_const]
      have hchg : ∫ s in Set.Ioi (0 : ℝ), s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t) := by
        have h := integral_comp_rpow_Ioi
          (fun y : ℝ => y ^ (1 / q - 2) * Real.exp (-(Real.pi / y) * ‖ξ‖ ^ 2)) (p := -1) (by norm_num)
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht0 : 0 < t := ht
        rw [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one, div_inv_eq_mul]
        have hpow : t ^ (-1 - 1 : ℝ) * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
          congr 1; linarith [hpq]
        have hexp_t : -(Real.pi * t) * ‖ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * t := by ring
        rw [hexp_t, ← mul_assoc, hpow]
      rw [hchg]
      have hGt := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1 / p - 1) (b := Real.pi * ‖ξ‖ ^ 2)
        zero_lt_one (by linarith [div_pos zero_lt_one hp_pos]) hpos
      simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hGt
      rw [hGt, Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖)]
      nth_rw 1 [← Real.rpow_two ‖ξ‖]
      rw [← Real.rpow_mul (norm_nonneg ξ), ← Real.rpow_natCast ‖ξ‖ k]
      have hpow_ξ : ‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ) = ‖ξ‖ ^ ((k : ℝ) - 2 / p) := by
        rw [← Real.rpow_add hξpos]; congr 1; ring
      calc Real.pi ^ (-(1 / p)) * ‖ξ‖ ^ (2 * -(1 / p)) * Real.Gamma (1 / p) *
              (‖ξ‖ ^ (k : ℝ) * Real.exp (-Real.pi * ‖ξ‖ ^ 2))
          = Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
              ((‖ξ‖ ^ (2 * -(1 / p)) * ‖ξ‖ ^ (k : ℝ)) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by ring
        _ = Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
              (‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) := by rw [hpow_ξ]
    have hcomp : ∫ s in Set.Ioi (0 : ℝ),
        ((s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
          (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) =
        ((∫ s in Set.Ioi (0 : ℝ),
          s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2) *
            (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
      have hint_t : IntegrableOn (fun t : ℝ => t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t))
          (Set.Ioi 0) volume := integrableOn_rpow_mul_exp_neg_mul (by positivity) hpos
      have himg : (fun t : ℝ => t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext s; simp only [Set.mem_image, Set.mem_Ioi]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact inv_pos.mpr ht
        · intro hs; exact ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩
      have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 0) t := fun t ht =>
        (hasDerivAt_inv ht.ne').hasDerivWithinAt
      have hinj : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioi 0) := fun a _ b _ h => inv_injective h
      have hs_int : IntegrableOn (fun s : ℝ => s ^ (1 / q - 2) * Real.exp (-(Real.pi / s) * ‖ξ‖ ^ 2))
          (Set.Ioi 0) volume := by
        rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
        refine hint_t.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := ht
        rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), smul_eq_mul, div_inv_eq_mul]
        have hpow : (t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2) = t ^ (1 / p - 1) := by
          rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_two, ← Real.rpow_neg ht0.le,
            ← Real.rpow_add ht0]
          congr 1; linarith [hpq]
        calc t ^ (1 / p - 1) * Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * t)
            = ((t ^ 2)⁻¹ * (t⁻¹) ^ (1 / q - 2)) * Real.exp (-(Real.pi * t) * ‖ξ‖ ^ 2) := by
              rw [hpow]; congr 2; ring
          _ = _ := by ring
      exact Complex.ofRealCLM.integral_comp_comm (hs_int.mul_const (‖ξ‖ ^ k * Real.exp (-Real.pi * ‖ξ‖ ^ 2)))
    rw [hcomp, hreal_int, Complex.ofReal_mul]
  rw [integral_congr_ae hinner_val, integral_const_mul]
  have houter_real : ∫ ξ : ℂ, ‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2) =
      Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.Gamma (1 / q + (k : ℝ) / 2) := by
    have hlt_exp : (-2 : ℝ) < (k : ℝ) - 2 / p := by
      have : 2 / p < 1 := by rw [div_lt_one hp_pos]; linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hC := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k : ℝ) - 2 / p)
      (b := Real.pi) (by norm_num) hlt_exp Real.pi_pos
    simp only [Real.rpow_two] at hC
    rw [hC]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have harg : ((k : ℝ) - 2 / p + 2) / 2 = 1 / q + (k : ℝ) / 2 := by linarith [hpq, h2p]
    have hpi_pow : (2 * Real.pi / 2) * Real.pi ^ (-((k : ℝ) - 2 / p + 2) / 2) =
        Real.pi ^ (1 / p - (k : ℝ) / 2) := by
      have h1 : 2 * Real.pi / 2 = Real.pi ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      rw [h1, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    rw [harg, hpi_pow]
  have houter_C : ∫ ξ : ℂ, ((‖ξ‖ ^ ((k : ℝ) - 2 / p) * Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ((Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.Gamma (1 / q + (k : ℝ) / 2) : ℝ) : ℂ) := by
    exact (Complex.ofRealCLM.integral_comp_comm houter_int).trans (by rw [Complex.ofRealCLM_apply, houter_real])
  rw [houter_C, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpi_comb : Real.pi ^ (1 / q) * Real.pi ^ (-(1 / p)) * Real.pi ^ (1 / p - (k : ℝ) / 2) =
      Real.pi ^ (1 / q - (k : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  calc Real.pi ^ (1 / q) / Real.Gamma (1 / q) *
          (Real.Gamma (1 / p) * Real.pi ^ (-(1 / p)) *
            (Real.pi ^ (1 / p - (k : ℝ) / 2) * Real.Gamma (1 / q + (k : ℝ) / 2)))
      = (Real.pi ^ (1 / q) * Real.pi ^ (-(1 / p)) * Real.pi ^ (1 / p - (k : ℝ) / 2)) *
          (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q)) := by ring
    _ = _ := by rw [hpi_comb]

/-! ### Part 6: Unimodal Riemann-sum bound and log-polar profiles -/

lemma psi0_integrable {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : ℝ => Real.exp (α * y) * Real.exp (-Real.pi * Real.exp y)) volume := by
  have h3 : IntegrableOn (fun u : ℝ => u ^ (α - 1) * Real.exp (-Real.pi * u)) (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul hα Real.pi_pos
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ Real.exp_pos y, fun hu => ⟨Real.log u, Real.exp_log hu⟩⟩
  have hd : ∀ y ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp y) Set.univ y :=
    fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp Set.univ := fun _ _ _ _ h => Real.exp_injective h
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj,
    integrableOn_univ] at h3
  refine h3.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma psi0_integral {α : ℝ} (hα : 0 < α) :
    ∫ y : ℝ, Real.exp (α * y) * Real.exp (-Real.pi * Real.exp y) = Real.pi ^ (-α) * Real.Gamma α := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ Real.exp_pos y, fun hu => ⟨Real.log u, Real.exp_log hu⟩⟩
  have hd : ∀ y ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp y) Set.univ y :=
    fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp Set.univ := fun _ _ _ _ h => Real.exp_injective h
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := Real.pi)
    zero_lt_one (by linarith) Real.pi_pos
  simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hG
  rw [← hG, ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj,
    Measure.restrict_univ]
  congr 1; ext y
  rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma finset_sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (A B : Finset ι) {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma unimodal_riemann_sum_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (N : ℕ) (s : ℝ) :
    h * ∑ j ∈ Finset.range N, (Real.exp (α * (s + (j : ℝ) * h)) *
        Real.exp (-Real.pi * Real.exp (s + (j : ℝ) * h))) ≤
      Real.pi ^ (-α) * Real.Gamma α +
        2 * h * (Real.exp (α * Real.log (α / Real.pi)) *
          Real.exp (-Real.pi * Real.exp (Real.log (α / Real.pi)))) := by
  classical
  let ψ : ℝ → ℝ := fun y => Real.exp (α * y) * Real.exp (-Real.pi * Real.exp y)
  have hψ_nonneg : ∀ y : ℝ, 0 ≤ ψ y := fun y => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  set y₀ : ℝ := Real.log (α / Real.pi)
  set M₀ : ℝ := ψ y₀
  have hderiv : ∀ y : ℝ, HasDerivAt ψ ((α - Real.pi * Real.exp y) * ψ y) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (α * u)) (α * Real.exp (α * y)) y := by
      refine (((hasDerivAt_id' y).const_mul α).exp).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-Real.pi * Real.exp u))
        (-Real.pi * Real.exp y * Real.exp (-Real.pi * Real.exp y)) y := by
      refine (((Real.hasDerivAt_exp y).const_mul (-Real.pi)).exp).congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [ψ]; ring
  have hmono : MonotoneOn ψ (Set.Iic y₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic y₀)
    · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [(hderiv y).deriv]
      apply mul_nonneg _ (hψ_nonneg y)
      have hle : y ≤ y₀ := le_of_lt (by simpa [interior_Iic] using hy)
      have hexp : Real.exp y ≤ α / Real.pi := by
        calc Real.exp y ≤ Real.exp y₀ := Real.exp_le_exp.mpr hle
          _ = α / Real.pi := Real.exp_log (div_pos hα Real.pi_pos)
      have := (le_div_iff₀ Real.pi_pos).mp hexp
      linarith
  have hanti : AntitoneOn ψ (Set.Ici y₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici y₀)
    · exact (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    · exact (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [(hderiv y).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (hψ_nonneg y)
      have hge : y₀ ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      have hexp : α / Real.pi ≤ Real.exp y := by
        calc α / Real.pi = Real.exp y₀ := (Real.exp_log (div_pos hα Real.pi_pos)).symm
          _ ≤ Real.exp y := Real.exp_le_exp.mpr hge
      have := (div_le_iff₀ Real.pi_pos).mp hexp
      linarith
  have hmax : ∀ y : ℝ, ψ y ≤ M₀ := by
    intro y
    rcases le_total y y₀ with h | h
    · exact hmono h (le_refl y₀) h
    · exact hanti (le_refl y₀) h h
  have hψ_int_val : ∫ y : ℝ, ψ y = Real.pi ^ (-α) * Real.Gamma α := psi0_integral hα
  have hψ_int : Integrable ψ volume := psi0_integrable hα
  -- Split `Finset.range N` into left (monotone), right (antitone), and peak (`≤ 2` terms).
  let S₁ : Finset ℕ := (Finset.range N).filter (fun j => s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀)
  let S₂ : Finset ℕ := (Finset.range N).filter (fun j => y₀ + h ≤ s + (j : ℝ) * h)
  let S₃ : Finset ℕ := (Finset.range N).filter (fun j =>
    y₀ < s + ((j + 1 : ℕ) : ℝ) * h ∧ s + (j : ℝ) * h < y₀ + h)
  have hcov : Finset.range N ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro j hj
    by_cases h1 : s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · by_cases h2 : y₀ + h ≤ s + (j : ℝ) * h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h2⟩))
      · push Not at h1 h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h1, h2⟩))
  have hsum_split : h * ∑ j ∈ Finset.range N, ψ (s + (j : ℝ) * h) ≤
      (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
      (∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
      (∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₁ ∪ (S₂ ∪ S₃), h * ψ (s + (j : ℝ) * h) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => mul_nonneg hh.le (hψ_nonneg _))
      _ ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
            ∑ j ∈ S₂ ∪ S₃, h * ψ (s + (j : ℝ) * h) :=
          finset_sum_union_le_of_nonneg S₁ (S₂ ∪ S₃) (fun _ => mul_nonneg hh.le (hψ_nonneg _))
      _ ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
            ((∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
              ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) :=
          add_le_add le_rfl (finset_sum_union_le_of_nonneg S₂ S₃ (fun _ => mul_nonneg hh.le (hψ_nonneg _)))
      _ = _ := by ring
  -- Bound `S₁` by `∫_{Iic y₀} ψ`.
  have hS₁_le : ∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in Set.Iic y₀, ψ y := by
    let I : ℕ → Set ℝ := fun j => Set.Ioc (s + (j : ℝ) * h) (s + ((j + 1 : ℕ) : ℝ) * h)
    have hterm : ∀ j ∈ S₁, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in I j, ψ y := by
      intro j hj
      have hj_le : s + ((j + 1 : ℕ) : ℝ) * h ≤ y₀ := (Finset.mem_filter.mp hj).2
      have hlen : s + (j : ℝ) * h ≤ s + ((j + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      have hconst : h * ψ (s + (j : ℝ) * h) = ∫ _ in I j, ψ (s + (j : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by push_cast; linarith)]
        push_cast; ring
      rw [hconst]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hψ_int.integrableOn measurableSet_Ioc
      intro y hy
      exact hmono (show s + (j : ℝ) * h ≤ y₀ by linarith [hlen, hj_le])
        (show y ≤ y₀ from le_trans hy.2 hj_le) hy.1.le
    have hdisj : (S₁ : Set ℕ).PairwiseDisjoint I := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_iff]
      intro y ⟨hya, hyb⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : (a + 1 : ℕ) ≤ b := hlt
        have hle : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr this
        have : s + ((a + 1 : ℕ) : ℝ) * h ≤ s + (b : ℝ) * h := by nlinarith
        linarith [hya.2, hyb.1]
      · have : (b + 1 : ℕ) ≤ a := hgt
        have hle : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr this
        have : s + ((b + 1 : ℕ) : ℝ) * h ≤ s + (a : ℝ) * h := by nlinarith
        linarith [hyb.2, hya.1]
    have hsub : (⋃ j ∈ S₁, I j) ⊆ Set.Iic y₀ := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨j, hj, hyj⟩ := hy
      exact le_trans hyj.2 (Finset.mem_filter.mp hj).2
    calc ∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₁, ∫ y in I j, ψ y := Finset.sum_le_sum hterm
      _ = ∫ y in ⋃ j ∈ S₁, I j, ψ y :=
          (integral_biUnion_finset S₁ (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hψ_int.integrableOn)).symm
      _ ≤ ∫ y in Set.Iic y₀, ψ y :=
          setIntegral_mono_set hψ_int.integrableOn (ae_of_all _ hψ_nonneg)
            (LE.le.eventuallyLE hsub)
  -- Bound `S₂` by `∫_{Ici y₀} ψ`.
  have hS₂_le : ∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in Set.Ici y₀, ψ y := by
    let J : ℕ → Set ℝ := fun j => Set.Ioc (s + (j : ℝ) * h - h) (s + (j : ℝ) * h)
    have hterm : ∀ j ∈ S₂, h * ψ (s + (j : ℝ) * h) ≤ ∫ y in J j, ψ y := by
      intro j hj
      have hj_ge : y₀ + h ≤ s + (j : ℝ) * h := (Finset.mem_filter.mp hj).2
      have hconst : h * ψ (s + (j : ℝ) * h) = ∫ _ in J j, ψ (s + (j : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [hconst]
      apply setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hψ_int.integrableOn measurableSet_Ioc
      intro y hy
      exact hanti (show y₀ ≤ y by linarith [hy.1, hj_ge])
        (show y₀ ≤ s + (j : ℝ) * h by linarith [hj_ge, hh]) hy.2
    have hdisj : (S₂ : Set ℕ).PairwiseDisjoint J := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_iff]
      intro y ⟨hya, hyb⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        have : s + (a : ℝ) * h ≤ s + (b : ℝ) * h - h := by nlinarith
        linarith [hya.2, hyb.1]
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
        have : s + (b : ℝ) * h ≤ s + (a : ℝ) * h - h := by nlinarith
        linarith [hyb.2, hya.1]
    have hsub : (⋃ j ∈ S₂, J j) ⊆ Set.Ici y₀ := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨j, hj, hyj⟩ := hy
      have hj_ge : y₀ + h ≤ s + (j : ℝ) * h := (Finset.mem_filter.mp hj).2
      have hy1 : s + (j : ℝ) * h - h < y := hyj.1
      exact Set.mem_Ici.mpr (le_of_lt (show y₀ < y by linarith))
    calc ∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ j ∈ S₂, ∫ y in J j, ψ y := Finset.sum_le_sum hterm
      _ = ∫ y in ⋃ j ∈ S₂, J j, ψ y :=
          (integral_biUnion_finset S₂ (fun _ _ => measurableSet_Ioc) hdisj
            (fun _ _ => hψ_int.integrableOn)).symm
      _ ≤ ∫ y in Set.Ici y₀, ψ y :=
          setIntegral_mono_set hψ_int.integrableOn (ae_of_all _ hψ_nonneg)
            (LE.le.eventuallyLE hsub)
  -- Bound `S₃.card ≤ 2`.
  have hS₃_card : S₃.card ≤ 2 := by
    by_cases hne : S₃.Nonempty
    · let j₀ : ℕ := S₃.min' hne
      have hj₀ : j₀ ∈ S₃ := Finset.min'_mem S₃ hne
      have hsub : S₃ ⊆ {j₀, j₀ + 1} := by
        intro j hj
        have hge : j₀ ≤ j := Finset.min'_le S₃ j hj
        have h1 := (Finset.mem_filter.mp hj₀).2.1
        have h2 := (Finset.mem_filter.mp hj).2.2
        have hlt2 : (j : ℝ) * h < ((j₀ + 1 : ℕ) : ℝ) * h + h := by linarith
        have hlt2' : (j : ℝ) < (j₀ : ℝ) + 2 := by
          push_cast at hlt2
          nlinarith
        have hj_le : j ≤ j₀ + 1 := by
          have : (j : ℝ) < ((j₀ + 2 : ℕ) : ℝ) := by push_cast; linarith
          have hnat : j < j₀ + 2 := Nat.cast_lt.mp this
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc S₃.card ≤ ({j₀, j₀ + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hS₃_le : ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h) ≤ 2 * h * M₀ := by
    calc ∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)
        ≤ ∑ _ ∈ S₃, h * M₀ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax _) hh.le
      _ = (S₃.card : ℝ) * (h * M₀) := by simp
      _ ≤ 2 * (h * M₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS₃_card) (mul_nonneg hh.le (hψ_nonneg _))
      _ = 2 * h * M₀ := by ring
  -- Combine `∫_{Iic y₀} ψ + ∫_{Ici y₀} ψ = ∫_ℝ ψ = π^(-α) * Γ(α)`.
  have hIic_Ici : (∫ y in Set.Iic y₀, ψ y) + (∫ y in Set.Ici y₀, ψ y) = ∫ y : ℝ, ψ y := by
    have hIci_eq : ∫ y in Set.Ici y₀, ψ y = ∫ y in Set.Ioi y₀, ψ y :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci_eq, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hψ_int.integrableOn hψ_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  calc h * ∑ j ∈ Finset.range N, ψ (s + (j : ℝ) * h)
      ≤ (∑ j ∈ S₁, h * ψ (s + (j : ℝ) * h)) +
          (∑ j ∈ S₂, h * ψ (s + (j : ℝ) * h)) +
          (∑ j ∈ S₃, h * ψ (s + (j : ℝ) * h)) := hsum_split
    _ ≤ ((∫ y in Set.Iic y₀, ψ y) + (∫ y in Set.Ici y₀, ψ y)) + 2 * h * M₀ := by linarith
    _ = Real.pi ^ (-α) * Real.Gamma α + 2 * h * M₀ := by rw [hIic_Ici, hψ_int_val]

/-! ### Part 7: Log-polar profiles and finite geometric superposition -/

noncomputable def psi0 (α : ℝ) (y : ℝ) : ℝ :=
  Real.exp (α * y) * Real.exp (-Real.pi * Real.exp y)

noncomputable def psi1 (k : ℕ) (p : ℝ) (y : ℝ) : ℂ :=
  ((Real.exp ((1 / p) * y) : ℝ) : ℂ) * phiRadial k (Real.exp (y / 2))

lemma psi1_integrable (k : ℕ) {p : ℝ} (hp : 2 < p) :
    Integrable (psi1 k p) volume := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hC_int := integrable_rpow_mul_phiComplex k hp
  have hcont_psi1 : Continuous (psi1 k p) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      ((phiComplex_continuous k).comp (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.div_const 2))))
  have hmeas : AEStronglyMeasurable (psi1 k p) volume := hcont_psi1.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hlog := lintegral_log_polar_complex (fun y => ‖psi1 k p y‖ₑ)
    (continuous_enorm.comp hcont_psi1).measurable
  have hEq_C : ∫⁻ x : ℂ, ‖x‖ₑ ^ (-2 : ℝ) * ‖psi1 k p (Real.log (‖x‖ ^ 2))‖ₑ =
      ∫⁻ x : ℂ, ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x‖ₑ := by
    have hzero : volume ({0} : Set ℂ) = 0 := by simp
    have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp_half : Real.exp (Real.log (‖x‖ ^ 2) / 2) = ‖x‖ := by
      rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hxpos]
    have hexp_p : Real.exp ((1 / p) * Real.log (‖x‖ ^ 2)) = ‖x‖ ^ (2 / p) := by
      rw [Real.log_pow, Nat.cast_ofNat, show (1 / p) * (2 * Real.log ‖x‖) = Real.log ‖x‖ * (2 / p) by ring,
        ← Real.rpow_def_of_pos hxpos]
    simp only [psi1, hexp_half, hexp_p, ← phiComplex_radial k x, enorm_mul, ← mul_assoc]
    congr 1
    have hnorm1 : ‖((‖x‖ ^ (2 / p) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖x‖ ^ (2 / p)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    have hnorm2 : ‖((‖x‖ ^ (-2 / q) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖x‖ ^ (-2 / q)) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    rw [hnorm1, hnorm2, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxpos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le _), ← Real.rpow_add hxpos]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have h2q : -2 / q = -2 * (1 / q) := by ring
    congr 2; linarith [hpq, h2p, h2q]
  have hfin : ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, ‖psi1 k p s‖ₑ < ⊤ := by
    rw [← hlog, hEq_C]; exact hC_int.2
  by_contra htop
  have htop' : ∫⁻ s : ℝ, ‖psi1 k p s‖ₑ = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
  rw [htop', ENNReal.mul_top (by simp [Real.pi_pos])] at hfin
  exact lt_irrefl ⊤ hfin

lemma psi1_integral (k : ℕ) {p : ℝ} (hp : 2 < p) :
    ∫ s : ℝ, psi1 k p s =
      ((Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
        (Real.Gamma (1 / p) * Real.Gamma (1 / (p / (p - 1)) + (k : ℝ) / 2) /
          Real.Gamma (1 / (p / (p - 1)))) : ℝ) : ℂ) := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hpq : 1 / p + 1 / q = 1 := by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hlog := integral_log_polar_complex (psi1 k p)
  have hEq_C : ∫ x : ℂ, ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) * psi1 k p (Real.log (‖x‖ ^ 2)) =
      ∫ x : ℂ, ((‖x‖ ^ (-2 / q) : ℝ) : ℂ) * phiComplex k x := by
    have hzero : volume ({0} : Set ℂ) = 0 := by simp
    have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
    apply integral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp_half : Real.exp (Real.log (‖x‖ ^ 2) / 2) = ‖x‖ := by
      rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hxpos]
    have hexp_p : Real.exp ((1 / p) * Real.log (‖x‖ ^ 2)) = ‖x‖ ^ (2 / p) := by
      rw [Real.log_pow, Nat.cast_ofNat, show (1 / p) * (2 * Real.log ‖x‖) = Real.log ‖x‖ * (2 / p) by ring,
        ← Real.rpow_def_of_pos hxpos]
    simp only [psi1, hexp_half, hexp_p, ← phiComplex_radial k x, ← mul_assoc, ← Complex.ofReal_mul]
    rw [← Real.rpow_add hxpos]
    have h2p : 2 / p = 2 * (1 / p) := by ring
    have h2q : -2 / q = -2 * (1 / q) := by ring
    congr 3; linarith [hpq, h2p, h2q]
  have hval := integral_rpow_mul_phiComplex k hp
  rw [hEq_C, hval] at hlog
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpi_ne
  rw [← hlog, ← Complex.ofReal_mul]
  congr 1
  have hpi_exp : Real.pi * Real.pi ^ (-(1 / p + (k : ℝ) / 2)) = Real.pi ^ (1 / q - (k : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add Real.pi_pos]
    congr 1; linarith [hpq]
  calc Real.pi ^ (1 / q - (k : ℝ) / 2) *
          (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q))
      = (Real.pi * Real.pi ^ (-(1 / p + (k : ℝ) / 2))) *
          (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q)) := by
        rw [hpi_exp]
    _ = Real.pi * (Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
          (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q))) := by ring

noncomputable def superpositionSchwartz (k : ℕ) (p h : ℝ) (N : ℕ) : SchwartzMap ℂ ℂ :=
  ∑ j ∈ Finset.range N,
    ((h * Real.exp ((1 / p + (k : ℝ) / 2) * (j : ℝ) * h) : ℝ) : ℂ) •
      hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _)

lemma superpositionSchwartz_apply (k : ℕ) (p h : ℝ) (N : ℕ) (z : ℂ) :
    superpositionSchwartz k p h N z =
      ∑ j ∈ Finset.range N,
        ((h * Real.exp ((1 / p + (k : ℝ) / 2) * (j : ℝ) * h) : ℝ) : ℂ) *
          hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _) z := by
  simp [superpositionSchwartz, smul_eq_mul]

lemma superposition_norm_eq (k : ℕ) {p h : ℝ} (hh : 0 < h) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖superpositionSchwartz k p h N z‖ =
      ‖z‖ ^ (-2 / p) *
        (h * ∑ j ∈ Finset.range N, psi0 (1 / p + (k : ℝ) / 2) (Real.log (‖z‖ ^ 2) + (j : ℝ) * h)) := by
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfac : superpositionSchwartz k p h N z = (star z) ^ k *
      ((h * ∑ j ∈ Finset.range N,
          Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [superpositionSchwartz_apply]
    simp_rw [hermiteGauss_apply]
    dsimp only [α]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; ext j; ring
  rw [hfac, norm_mul, norm_pow, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
  have hterm : ∀ j : ℕ,
      ‖z‖ ^ k * (Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2)) =
        ‖z‖ ^ (-2 / p) * psi0 α (Real.log (‖z‖ ^ 2) + (j : ℝ) * h) := by
    intro j
    have h1 : Real.exp (Real.log (‖z‖ ^ 2) + (j : ℝ) * h) = Real.exp ((j : ℝ) * h) * ‖z‖ ^ 2 := by
      rw [Real.exp_add, Real.exp_log (sq_pos_of_pos hz_pos), mul_comm]
    have h2 : Real.exp (α * (Real.log (‖z‖ ^ 2) + (j : ℝ) * h)) =
        ‖z‖ ^ (2 * α) * Real.exp (α * (j : ℝ) * h) := by
      rw [mul_add, Real.exp_add, show α * Real.log (‖z‖ ^ 2) = Real.log ‖z‖ * (2 * α) by
        rw [Real.log_pow, Nat.cast_ofNat]; ring, ← Real.rpow_def_of_pos hz_pos]
      congr 2; ring
    have h3 : ‖z‖ ^ (-2 / p) * ‖z‖ ^ (2 * α) = ‖z‖ ^ k := by
      rw [← Real.rpow_add hz_pos, ← Real.rpow_natCast ‖z‖ k]
      congr 1; dsimp only [α]; ring
    dsimp only [psi0]
    rw [h1, h2]
    calc ‖z‖ ^ k * (Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2))
        = (‖z‖ ^ (-2 / p) * ‖z‖ ^ (2 * α)) * (Real.exp (α * (j : ℝ) * h) *
            Real.exp (-Real.pi * (Real.exp ((j : ℝ) * h) * ‖z‖ ^ 2))) := by
          rw [h3]; congr 2; congr 1; ring
      _ = _ := by ring
  calc ‖z‖ ^ k * (h * ∑ j ∈ Finset.range N,
          Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2))
      = h * (‖z‖ ^ k * ∑ j ∈ Finset.range N,
          Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2)) := by ring
    _ = h * ∑ j ∈ Finset.range N,
          ‖z‖ ^ k * (Real.exp (α * (j : ℝ) * h) * Real.exp (-(Real.pi * Real.exp ((j : ℝ) * h)) * ‖z‖ ^ 2)) := by
        rw [Finset.mul_sum]
    _ = h * ∑ j ∈ Finset.range N, ‖z‖ ^ (-2 / p) * psi0 α (Real.log (‖z‖ ^ 2) + (j : ℝ) * h) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => hterm j
    _ = ‖z‖ ^ (-2 / p) * (h * ∑ j ∈ Finset.range N, psi0 α (Real.log (‖z‖ ^ 2) + (j : ℝ) * h)) := by
        rw [← Finset.mul_sum]; ring

lemma superposition_eLpNorm_ne_zero (k : ℕ) {p h : ℝ} (hp : 0 < p) (hh : 0 < h) {N : ℕ} (hN : 0 < N) :
    eLpNorm (⇑(superpositionSchwartz k p h N)) (ENNReal.ofReal p) volume ≠ 0 := by
  set F := superpositionSchwartz k p h N
  intro h0
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hae : (⇑F : ℂ → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff F.continuous.aestronglyMeasurable hp0).mp h0
  have hzero_all : ∀ z : ℂ, F z = 0 :=
    fun z => congrFun (Measure.eq_of_ae_eq hae F.continuous continuous_const) z
  have hnorm1 := superposition_norm_eq k hh N (p := p) one_ne_zero
  rw [show superpositionSchwartz k p h N 1 = F 1 from rfl, hzero_all 1, norm_zero, norm_one,
    Real.one_rpow, one_mul] at hnorm1
  have hpos1 : 0 < h * ∑ j ∈ Finset.range N, psi0 (1 / p + (k : ℝ) / 2) (Real.log (1 ^ 2) + (j : ℝ) * h) := by
    apply mul_pos hh
    refine Finset.sum_pos (fun j _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_
    exact Finset.nonempty_range_iff.mpr hN.ne'
  linarith

lemma superposition_eLpNorm_le (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) (N : ℕ) :
    let α : ℝ := 1 / p + (k : ℝ) / 2
    let I₀ : ℝ := Real.pi ^ (-α) * Real.Gamma α
    let M₀ : ℝ := psi0 α (Real.log (α / Real.pi))
    eLpNorm (⇑(superpositionSchwartz k p h N)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p)) := by
  intro α I₀ M₀
  have hp_pos : 0 < p := by linarith
  have hα : 0 < α := by positivity
  have hI₀_pos : 0 < I₀ := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hα)
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', ENNReal.toReal_ofReal hp_pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  let G₀ : ℝ → ℝ := fun s => h * ∑ j ∈ Finset.range N, psi0 α (s + (j : ℝ) * h)
  have hG₀_nonneg : ∀ s : ℝ, 0 ≤ G₀ s := fun s =>
    mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hG₀_le : ∀ s : ℝ, G₀ s ≤ I₀ + 2 * h * M₀ := fun s =>
    unimodal_riemann_sum_le hα hh N s
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hrew_F : ∫⁻ z : ℂ, ‖superpositionSchwartz k p h N z‖ₑ ^ p =
      ∫⁻ z : ℂ, ‖z‖ₑ ^ (-2 : ℝ) * ENNReal.ofReal ((G₀ (Real.log (‖z‖ ^ 2))) ^ p) := by
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← ofReal_norm, superposition_norm_eq k hh N hz,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (hG₀_nonneg _)) hp_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hz_pos.le _) (hG₀_nonneg _),
      ← Real.rpow_mul hz_pos.le, div_mul_cancel₀ (-2 : ℝ) hp_pos.ne',
      ENNReal.ofReal_mul (Real.rpow_nonneg hz_pos.le _),
      ← ENNReal.ofReal_rpow_of_pos hz_pos, ofReal_norm]
  have hG₀_cont : Continuous G₀ := by
    have hψ₀_cont : Continuous (psi0 α) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_exp))
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      hψ₀_cont.comp (continuous_id.add continuous_const))
  rw [hrew_F, lintegral_log_polar_complex (fun s => ENNReal.ofReal ((G₀ s) ^ p))
    (ENNReal.continuous_ofReal.measurable.comp (hG₀_cont.measurable.pow_const p))]
  have hG₀_pow : ∀ s : ℝ, (G₀ s) ^ p ≤ (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s := by
    intro s
    have hs0 : 0 ≤ G₀ s := hG₀_nonneg s
    have h1 : (G₀ s) ^ (p - 1) ≤ (I₀ + 2 * h * M₀) ^ (p - 1) :=
      Real.rpow_le_rpow hs0 (hG₀_le s) (by linarith)
    by_cases h0 : G₀ s = 0
    · rw [h0, Real.zero_rpow hp_pos.ne', mul_zero]
    · have hpos : 0 < G₀ s := lt_of_le_of_ne hs0 (Ne.symm h0)
      calc (G₀ s) ^ p = (G₀ s) ^ (p - 1) * G₀ s := by
            nth_rw 3 [← Real.rpow_one (G₀ s)]
            rw [← Real.rpow_add hpos]; ring_nf
        _ ≤ (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s := mul_le_mul_of_nonneg_right h1 hs0
  have hψ₀_int : Integrable (psi0 α) volume := psi0_integrable hα
  have hψ₀_val : ∫ y : ℝ, psi0 α y = I₀ := psi0_integral hα
  have hG₀_int : Integrable G₀ volume :=
    (integrable_finsetSum (Finset.range N) fun j _ => hψ₀_int.comp_add_right ((j : ℝ) * h)).const_mul h
  have hG₀_integral : ∫ s : ℝ, G₀ s = (N : ℝ) * h * I₀ := by
    dsimp only [G₀]
    rw [integral_const_mul, integral_finsetSum (Finset.range N) (fun j _ => hψ₀_int.comp_add_right _)]
    simp_rw [integral_add_right_eq_self (psi0 α), hψ₀_val]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hlint_le : ∫⁻ s : ℝ, ENNReal.ofReal ((G₀ s) ^ p) ≤
      ENNReal.ofReal ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
    calc ∫⁻ s : ℝ, ENNReal.ofReal ((G₀ s) ^ p)
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s) :=
          lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hG₀_pow s)
      _ = ENNReal.ofReal (∫ s : ℝ, (I₀ + 2 * h * M₀) ^ (p - 1) * G₀ s) :=
          (ofReal_integral_eq_lintegral_ofReal (hG₀_int.const_mul _)
            (ae_of_all _ fun s => mul_nonneg (Real.rpow_nonneg (by positivity) _) (hG₀_nonneg s))).symm
      _ = ENNReal.ofReal ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
          rw [integral_const_mul, hG₀_integral]; congr 1; ring
  calc ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, ENNReal.ofReal ((G₀ s) ^ p)
      ≤ ENNReal.ofReal Real.pi * ENNReal.ofReal ((N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
        gcongr
    _ = ENNReal.ofReal (Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) := by
        rw [← ENNReal.ofReal_mul Real.pi_pos.le]; congr 1; ring

lemma rieszPow_superposition_eq (k : ℕ) (p h : ℝ) (N : ℕ) {x : ℂ} (hx : x ≠ 0) :
    rieszPow k (⇑(superpositionSchwartz k p h N)) x =
      (-Complex.I) ^ k * ((‖x‖ ^ (-2 / p) : ℝ) : ℂ) *
        ((h : ℂ) * ∑ j ∈ Finset.range N, psi1 k p (Real.log (‖x‖ ^ 2) + (j : ℝ) * h)) := by
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlin : rieszPow k (⇑(superpositionSchwartz k p h N)) x =
      ∑ j ∈ Finset.range N, ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
        rieszPow k (⇑(hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))) x := by
    unfold rieszPow
    have hFF : 𝓕 (⇑(superpositionSchwartz k p h N)) = fun ζ =>
        ∑ j ∈ Finset.range N, ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
          𝓕 (⇑(hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))) ζ := by
      ext ζ
      have h1 : 𝓕 (superpositionSchwartz k p h N) = ∑ j ∈ Finset.range N,
          ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) •
            𝓕 (hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _)) := by
        simp only [superpositionSchwartz, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
          map_sum, map_smul, α]
      have h2 := congrArg (fun g : SchwartzMap ℂ ℂ => g ζ) h1
      simpa [smul_eq_mul, SchwartzMap.fourier_coe] using h2
    rw [Real.fourierInv_eq, hFF]
    have hterm_int : ∀ j ∈ Finset.range N,
        Integrable (fun ζ : ℂ =>
          Real.fourierChar (inner ℝ ζ x) •
            (((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
              ((ζ / (‖ζ‖ : ℂ)) ^ k *
                𝓕 (⇑(hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))) ζ))) volume := by
      intro j _
      have hint := (rieszSymbol_mul_fourier_integrable k
        (hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))).const_mul
          ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ)
      have hchar : Continuous (fun ζ : ℂ => Real.fourierChar (inner ℝ ζ x)) :=
        Real.continuous_fourierChar.comp ((continuous_inner (𝕜 := ℝ)).comp (continuous_id.prodMk continuous_const))
      refine hint.mono (hchar.aestronglyMeasurable.smul hint.aestronglyMeasurable) (ae_of_all _ fun ζ => ?_)
      rw [Circle.norm_smul]
    have hrew_sum : (fun ζ : ℂ => Real.fourierChar (inner ℝ ζ x) •
          ((ζ / (‖ζ‖ : ℂ)) ^ k * ∑ j ∈ Finset.range N,
            ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
              𝓕 (⇑(hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))) ζ)) =
        fun ζ : ℂ => ∑ j ∈ Finset.range N,
          Real.fourierChar (inner ℝ ζ x) •
            (((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
              ((ζ / (‖ζ‖ : ℂ)) ^ k *
                𝓕 (⇑(hermiteGauss k (Real.exp ((j : ℝ) * h)) (Real.exp_pos _))) ζ)) := by
      ext ζ; simp_rw [Circle.smul_def, smul_eq_mul, Finset.mul_sum]; congr 1; ext j; ring
    rw [hrew_sum, integral_finsetSum (Finset.range N) hterm_int]
    congr 1; ext j
    rw [Real.fourierInv_eq, ← integral_const_mul]
    congr 1; ext ζ
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hlin]
  simp_rw [rieszPow_hermiteGauss k (Real.exp_pos _) x]
  have hterm : ∀ j : ℕ,
      ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
        ((-Complex.I) ^ k * ((Real.exp ((j : ℝ) * h) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          phiRadial k (Real.sqrt (Real.exp ((j : ℝ) * h)) * ‖x‖)) =
      (-Complex.I) ^ k * ((‖x‖ ^ (-2 / p) : ℝ) : ℂ) *
        ((h : ℂ) * psi1 k p (Real.log (‖x‖ ^ 2) + (j : ℝ) * h)) := by
    intro j
    have hsqrt : Real.sqrt (Real.exp ((j : ℝ) * h)) * ‖x‖ =
        Real.exp ((Real.log (‖x‖ ^ 2) + (j : ℝ) * h) / 2) := by
      rw [add_div, Real.exp_add, Real.log_pow, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hx_pos, Real.sqrt_eq_rpow,
        ← Real.exp_mul, mul_comm]
      congr 2; ring
    have hexp_p : Real.exp ((1 / p) * (Real.log (‖x‖ ^ 2) + (j : ℝ) * h)) =
        ‖x‖ ^ (2 / p) * Real.exp ((1 / p) * ((j : ℝ) * h)) := by
      rw [mul_add, Real.exp_add, Real.log_pow, Nat.cast_ofNat,
        show (1 / p) * (2 * Real.log ‖x‖) = Real.log ‖x‖ * (2 / p) by ring,
        ← Real.rpow_def_of_pos hx_pos]
    have hcancel_x : ‖x‖ ^ (-2 / p) * ‖x‖ ^ (2 / p) = 1 := by
      rw [← Real.rpow_add hx_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    have hcancel_t : Real.exp (α * (j : ℝ) * h) * (Real.exp ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) =
        Real.exp ((1 / p) * ((j : ℝ) * h)) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1; dsimp only [α]; ring
    dsimp only [psi1]
    rw [hsqrt, hexp_p]
    have hR : (h * Real.exp (α * (j : ℝ) * h)) * (Real.exp ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) =
        ‖x‖ ^ (-2 / p) * (h * (‖x‖ ^ (2 / p) * Real.exp ((1 / p) * ((j : ℝ) * h)))) := by
      calc (h * Real.exp (α * (j : ℝ) * h)) * (Real.exp ((j : ℝ) * h)) ^ (-(k : ℝ) / 2)
          = h * (Real.exp (α * (j : ℝ) * h) * (Real.exp ((j : ℝ) * h)) ^ (-(k : ℝ) / 2)) := by ring
        _ = h * Real.exp ((1 / p) * ((j : ℝ) * h)) := by rw [hcancel_t]
        _ = (‖x‖ ^ (-2 / p) * ‖x‖ ^ (2 / p)) * (h * Real.exp ((1 / p) * ((j : ℝ) * h))) := by
            rw [hcancel_x, one_mul]
        _ = _ := by ring
    calc ((h * Real.exp (α * (j : ℝ) * h) : ℝ) : ℂ) *
            ((-Complex.I) ^ k * ((Real.exp ((j : ℝ) * h) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
              phiRadial k (Real.exp ((Real.log (‖x‖ ^ 2) + (j : ℝ) * h) / 2)))
        = (-Complex.I) ^ k *
            ((((h * Real.exp (α * (j : ℝ) * h)) * (Real.exp ((j : ℝ) * h)) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
            phiRadial k (Real.exp ((Real.log (‖x‖ ^ 2) + (j : ℝ) * h) / 2)) := by
          conv_rhs => rw [Complex.ofReal_mul]
          ring
      _ = (-Complex.I) ^ k *
            (((‖x‖ ^ (-2 / p) * (h * (‖x‖ ^ (2 / p) * Real.exp ((1 / p) * ((j : ℝ) * h)))) : ℝ) : ℂ)) *
            phiRadial k (Real.exp ((Real.log (‖x‖ ^ 2) + (j : ℝ) * h) / 2)) := by
          rw [hR]
      _ = _ := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← Finset.mul_sum]

lemma superposition_avg_ge (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) {M N : ℕ}
    (hN : 2 * M + 1 ≤ N) :
    let q : ℝ := p / (p - 1)
    let Ckp : ℝ := Real.pi ^ (-(1 / p + (k : ℝ) / 2)) *
      (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q))
    let G₁ : ℝ → ℂ := fun s => (h : ℂ) * ∑ j ∈ Finset.range N, psi1 k p (s + (j : ℝ) * h)
    Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) -
        ((2 * M : ℝ) / (N : ℝ)) * (∫ y : ℝ, ‖psi1 k p y‖) ≤
      ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0, G₁ s‖ := by
  intro q Ckp G₁
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCkp_pos : 0 < Ckp := by
    apply mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) (Real.Gamma_pos_of_pos (by positivity))
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  have hψ₁_integral : ∫ s : ℝ, psi1 k p s = (Ckp : ℂ) := psi1_integral k hp
  let J : Set ℝ := Set.Icc (-(N : ℝ) * h) 0
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  have hsum_int : ∫ s in J, G₁ s =
      (h : ℂ) * ∑ j ∈ Finset.range N, ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y := by
    dsimp only [G₁]
    rw [integral_const_mul, integral_finsetSum (Finset.range N) (fun j _ => (hψ₁_int.comp_add_right _).integrableOn)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [← integral_indicator hJ_meas, ← integral_indicator measurableSet_Icc]
    have hcomp := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ => (Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h)).indicator (psi1 k p) y) ((j : ℝ) * h)
    rw [← hcomp]
    congr 1; ext s
    have hiff : s ∈ J ↔ s + (j : ℝ) * h ∈ Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h) := by
      simp only [J, Set.mem_Icc]
      have hsub : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN.le
      rw [hsub]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hs : s ∈ J
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hiff.mp hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hiff.mpr hs)]
  have hdiff_le : ‖((N : ℝ) * h)⁻¹ • (∫ s in J, G₁ s) - (Ckp : ℂ)‖ ≤
      (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
        ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖ := by
    rw [hsum_int, ← hψ₁_integral]
    have hrew_diff : ((N : ℝ) * h)⁻¹ • ((h : ℂ) * ∑ j ∈ Finset.range N,
          ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range N,
          ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y) := by
      set S : ℂ := ∑ j ∈ Finset.range N,
        ∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y
      set Ival : ℂ := ∫ y : ℝ, psi1 k p y
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Complex.real_smul]
      change (((((N : ℝ) * h)⁻¹ : ℝ) : ℂ) * ((h : ℂ) * S)) - Ival =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * (S - (N : ℂ) * Ival)
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast
      field_simp [hNC, hhC]
    rw [hrew_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hterm_err : ∀ j ∈ Finset.range N,
        ‖(∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y‖ ≤
          if M ≤ j ∧ j + M ≤ N then
            ∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖
          else ∫ y : ℝ, ‖psi1 k p y‖ := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      let A : Set ℝ := Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h)
      have hA_meas : MeasurableSet A := measurableSet_Icc
      have hsub_int : (∫ y in A, psi1 k p y) - ∫ y : ℝ, psi1 k p y = -(∫ y in Aᶜ, psi1 k p y) := by
        have htot : (∫ y in A, psi1 k p y) + (∫ y in Aᶜ, psi1 k p y) = ∫ y : ℝ, psi1 k p y := by
          rw [← setIntegral_union disjoint_compl_right hA_meas.compl
            hψ₁_int.integrableOn hψ₁_int.integrableOn, Set.union_compl_self, setIntegral_univ]
        exact eq_neg_of_add_eq_zero_left (by linear_combination htot)
      rw [hsub_int, norm_neg]
      have hle_Ac : ‖∫ y in Aᶜ, psi1 k p y‖ ≤ ∫ y in Aᶜ, ‖psi1 k p y‖ :=
        norm_integral_le_integral_norm _
      split_ifs with hmid
      · refine le_trans hle_Ac (setIntegral_mono_set hψ₁_int.norm.integrableOn
          (ae_of_all _ fun _ => norm_nonneg _) (LE.le.eventuallyLE ?_))
        intro y hy hyM
        apply hy
        have hMj : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmid.1
        have hMNj : (M : ℝ) ≤ ((N - j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact ⟨by nlinarith [hyM.1], by nlinarith [hyM.2]⟩
      · refine le_trans hle_Ac ?_
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hψ₁_int.norm.integrableOn
          (ae_of_all _ fun _ => norm_nonneg _) (LE.le.eventuallyLE (Set.subset_univ _))
    have hbad_card : ((Finset.range N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card ≤ 2 * M := by
      have hsub : (Finset.range N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N)) ⊆
          Finset.range M ∪ Finset.Ico (N - M) N := by
        intro j hj
        have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hnot := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      calc ((Finset.range N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card
          ≤ (Finset.range M ∪ Finset.Ico (N - M) N).card := Finset.card_le_card hsub
        _ ≤ (Finset.range M).card + (Finset.Ico (N - M) N).card := Finset.card_union_le _ _
        _ = M + (N - (N - M)) := by simp
        _ = 2 * M := by omega
    have hsum_le : ‖∑ j ∈ Finset.range N,
          ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖ ≤
        (N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
          (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖ := by
      calc ‖∑ j ∈ Finset.range N,
              ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖
          ≤ ∑ j ∈ Finset.range N,
              ‖(∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N,
              (if M ≤ j ∧ j + M ≤ N then
                ∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖
              else ∫ y : ℝ, ‖psi1 k p y‖) := Finset.sum_le_sum hterm_err
        _ = (((Finset.range N).filter (fun j => M ≤ j ∧ j + M ≤ N)).card : ℝ) *
              (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (((Finset.range N).filter (fun j => ¬ (M ≤ j ∧ j + M ≤ N))).card : ℝ) *
              (∫ y : ℝ, ‖psi1 k p y‖) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖ := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => norm_nonneg _)
              have hle : ((Finset.range N).filter (fun j => M ≤ j ∧ j + M ≤ N)).card ≤ N := by
                simpa using Finset.card_filter_le (Finset.range N) (fun j => M ≤ j ∧ j + M ≤ N)
              exact Nat.cast_le.mpr hle
            · apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => norm_nonneg _)
              exact_mod_cast hbad_card
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N,
            ((∫ y in Set.Icc (-((N - j : ℕ) : ℝ) * h) ((j : ℝ) * h), psi1 k p y) - ∫ y : ℝ, psi1 k p y)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            (2 * M : ℝ) * ∫ y : ℝ, ‖psi1 k p y‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
      _ = (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) +
            ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖ := by
          field_simp [hN_pos.ne']
  have htri : Ckp ≤ ‖((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s‖ +
      ‖((N : ℝ) * h)⁻¹ • (∫ s in J, G₁ s) - (Ckp : ℂ)‖ := by
    have hCnorm : ‖(Ckp : ℂ)‖ = Ckp := by
      rw [Complex.norm_real, Real.norm_of_nonneg hCkp_pos.le]
    conv_lhs => rw [← hCnorm]
    calc ‖(Ckp : ℂ)‖
        = ‖(((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s) -
            ((((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s) - (Ckp : ℂ))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

lemma superposition_rieszPow_eLpNorm_ge (k : ℕ) {p h : ℝ} (hp : 2 < p) (hh : 0 < h) {N : ℕ} (hN : 0 < N) :
    let G₁ : ℝ → ℂ := fun s => (h : ℂ) * ∑ j ∈ Finset.range N, psi1 k p (s + (j : ℝ) * h)
    ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p) *
        ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0, G₁ s‖) ≤
      eLpNorm (rieszPow k ⇑(superpositionSchwartz k p h N)) (ENNReal.ofReal p) volume := by
  intro G₁
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hpq_conj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    dsimp only [q]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring⟩
  have hpq : 1 / p + 1 / q = 1 := by
    simpa [one_div] using hpq_conj.inv_add_inv_eq_one
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  have hG₁_int : Integrable G₁ volume :=
    (integrable_finsetSum (Finset.range N) fun j _ => hψ₁_int.comp_add_right ((j : ℝ) * h)).const_mul (h : ℂ)
  let J : Set ℝ := Set.Icc (-(N : ℝ) * h) 0
  have hJ_vol : volume J = ENNReal.ofReal ((N : ℝ) * h) := by
    simp [J, Real.volume_Icc]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm', ENNReal.toReal_ofReal hp_pos.le]
  have hzero : volume ({0} : Set ℂ) = 0 := by simp
  have hae_ne : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by rw [ae_iff]; simp [hzero]
  have hG₁_cont : Continuous G₁ := by
    have hψ₁_cont : Continuous (psi1 k p) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        ((phiComplex_continuous k).comp (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_id.div_const 2))))
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      hψ₁_cont.comp (continuous_id.add continuous_const))
  have hrew_RF : ∫⁻ x : ℂ, ‖rieszPow k (⇑(superpositionSchwartz k p h N)) x‖ₑ ^ p =
      ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p := by
    rw [← lintegral_log_polar_complex (fun s => ‖G₁ s‖ₑ ^ p)
      ((continuous_enorm.comp hG₁_cont).measurable.pow_const p)]
    apply lintegral_congr_ae
    filter_upwards [hae_ne] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [rieszPow_superposition_eq k p h N hx, enorm_mul, enorm_mul, enorm_pow, enorm_neg,
      ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx_pos.le _) hp_pos.le,
      ← Real.rpow_mul hx_pos.le, div_mul_cancel₀ (-2 : ℝ) hp_pos.ne',
      ← ENNReal.ofReal_rpow_of_pos hx_pos, ofReal_norm]
  rw [hrew_RF]
  have hholder_J : ENNReal.ofReal ‖∫ s in J, G₁ s‖ ≤
      (ENNReal.ofReal ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by
    calc ENNReal.ofReal ‖∫ s in J, G₁ s‖
        = ‖∫ s in J, G₁ s‖ₑ := ofReal_norm _
      _ ≤ ∫⁻ s in J, ‖G₁ s‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s in J, (1 : ENNReal) * ‖G₁ s‖ₑ := by simp
      _ ≤ (∫⁻ _ in J, (1 : ENNReal) ^ q) ^ (1 / q) * (∫⁻ s in J, ‖G₁ s‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict J) hpq_conj.symm
            (aemeasurable_const (b := (1 : ENNReal))) hG₁_int.aestronglyMeasurable.restrict.enorm
      _ ≤ (ENNReal.ofReal ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by
          rw [show (fun _ : ℝ => (1 : ENNReal) ^ q) = fun _ => 1 from by ext; simp,
            setLIntegral_one, hJ_vol]
          gcongr
          exact Measure.restrict_le_self
  have havg_norm : ‖((N : ℝ) * h)⁻¹ • ∫ s in J, G₁ s‖ = ((N : ℝ) * h)⁻¹ * ‖∫ s in J, G₁ s‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hN_pos.le hh.le))]
  rw [havg_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
  have hcoef : ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p)) * ENNReal.ofReal ((N : ℝ) * h)⁻¹ *
        (ENNReal.ofReal ((N : ℝ) * h)) ^ (1 / q) = ENNReal.ofReal Real.pi ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (by positivity)]
    congr 1
    have hNh : 0 < (N : ℝ) * h := mul_pos hN_pos hh
    rw [mul_assoc Real.pi (N : ℝ) h, Real.mul_rpow Real.pi_pos.le hNh.le,
      ← Real.rpow_neg_one ((N : ℝ) * h)]
    have hNh_c : ((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) * ((N : ℝ) * h) ^ (1 / q) = 1 := by
      rw [← Real.rpow_add hNh, ← Real.rpow_add hNh]
      have : 1 / p + -1 + 1 / q = 0 := by linarith [hpq]
      rw [this, Real.rpow_zero]
    calc Real.pi ^ (1 / p) * ((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) *
            ((N : ℝ) * h) ^ (1 / q)
        = Real.pi ^ (1 / p) *
            (((N : ℝ) * h) ^ (1 / p) * ((N : ℝ) * h) ^ (-1 : ℝ) * ((N : ℝ) * h) ^ (1 / q)) := by ring
      _ = Real.pi ^ (1 / p) := by rw [hNh_c, mul_one]
  calc ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p)) *
          (ENNReal.ofReal ((N : ℝ) * h)⁻¹ * ENNReal.ofReal ‖∫ s in J, G₁ s‖)
      ≤ ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p)) *
          (ENNReal.ofReal ((N : ℝ) * h)⁻¹ *
            ((ENNReal.ofReal ((N : ℝ) * h)) ^ (1 / q) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p))) := by
        gcongr
    _ = (ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p)) * ENNReal.ofReal ((N : ℝ) * h)⁻¹ *
          (ENNReal.ofReal ((N : ℝ) * h)) ^ (1 / q)) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by ring
    _ = ENNReal.ofReal Real.pi ^ (1 / p) * (∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) := by rw [hcoef]
    _ = (ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, ‖G₁ s‖ₑ ^ p) ^ (1 / p) :=
        (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm

/-! ### Part 8: Assembly of Theorem 1.2 (`H1`) -/

lemma solve_H1 (k : ℕ) (_hk : 1 ≤ k) (p : ℝ) (hp : 2 < p) :
    ENNReal.ofReal (gammaRatio k p (p / (p - 1))) ≤ rieszPowNorm k p := by
  set q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  set α : ℝ := 1 / p + (k : ℝ) / 2
  have hα : 0 < α := by positivity
  set I₀ : ℝ := Real.pi ^ (-α) * Real.Gamma α
  have hI₀_pos : 0 < I₀ := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hα)
  set Ckp : ℝ := Real.pi ^ (-α) * (Real.Gamma (1 / p) * Real.Gamma (1 / q + (k : ℝ) / 2) / Real.Gamma (1 / q))
  have hratio : Ckp / I₀ = gammaRatio k p q := by
    unfold gammaRatio
    dsimp only [Ckp, I₀, α]
    have hpi_ne : Real.pi ^ (-(1 / p + (k : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hGq_ne : Real.Gamma (1 / q) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGα_ne : Real.Gamma (1 / p + (k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hpi_ne, hGq_ne, hGα_ne]
  set M₀ : ℝ := psi0 α (Real.log (α / Real.pi))
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hψ₁_int : Integrable (psi1 k p) volume := psi1_integrable k hp
  -- If `rieszPowNorm k p = ⊤`, the inequality is trivial.
  by_cases htop : rieszPowNorm k p = ⊤
  · rw [htop]; exact le_top
  set Rnorm : ℝ := (rieszPowNorm k p).toReal
  suffices hreal : Ckp / I₀ ≤ Rnorm by
    rw [← hratio]
    calc ENNReal.ofReal (Ckp / I₀)
        ≤ ENNReal.ofReal Rnorm := ENNReal.ofReal_le_ofReal hreal
      _ = rieszPowNorm k p := ENNReal.ofReal_toReal htop
  -- Core estimate for any `h > 0`, `M ≥ 1`, `N ≥ 2 * M + 1`.
  have hcore : ∀ (h : ℝ), 0 < h → ∀ (M : ℕ), 1 ≤ M → ∀ (N : ℕ), 2 * M + 1 ≤ N →
      (Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) -
        ((2 * M : ℝ) / (N : ℝ)) * ∫ y : ℝ, ‖psi1 k p y‖) ≤
      Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh M _hM N hN
    have hN_pos_nat : 0 < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    let F := superpositionSchwartz k p h N
    have hF_ne0 : eLpNorm (⇑F) (ENNReal.ofReal p) volume ≠ 0 :=
      superposition_eLpNorm_ne_zero k hp_pos hh hN_pos_nat
    have hF_ne_top : eLpNorm (⇑F) (ENNReal.ofReal p) volume ≠ ⊤ :=
      (F.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne
    have hF_eLp_le := superposition_eLpNorm_le k hp hh N
    have hRF_eLp_ge := superposition_rieszPow_eLpNorm_ge k hp hh hN_pos_nat
    have hG₁_avg := superposition_avg_ge k hp hh hN
    have hsup : eLpNorm (rieszPow k ⇑F) (ENNReal.ofReal p) volume ≤
        rieszPowNorm k p * eLpNorm (⇑F) (ENNReal.ofReal p) volume := by
      have h := le_iSup₂ (f := fun (g : SchwartzMap ℂ ℂ) (_ : eLpNorm (⇑g) (ENNReal.ofReal p) volume ≠ 0) =>
        eLpNorm (rieszPow k ⇑g) (ENNReal.ofReal p) volume / eLpNorm (⇑g) (ENNReal.ofReal p) volume) F hF_ne0
      exact (ENNReal.div_le_iff hF_ne0 hF_ne_top).mp h
    have hchain : ENNReal.ofReal ((Real.pi * (N : ℝ) * h) ^ (1 / p) *
          ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0,
            ((h : ℂ) * ∑ j ∈ Finset.range N, psi1 k p (s + (j : ℝ) * h))‖) ≤
        rieszPowNorm k p *
          ENNReal.ofReal ((Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p)) :=
      le_trans hRF_eLp_ge (le_trans hsup (by gcongr))
    have hreal_chain := ENNReal.toReal_mono (ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top) hchain
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hreal_chain
    have hsplit_rhs : (Real.pi * (N : ℝ) * h * I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) =
        (Real.pi * (N : ℝ) * h) ^ (1 / p) * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
      rw [mul_assoc (Real.pi * (N : ℝ) * h), Real.mul_rpow (by positivity) (by positivity)]
    rw [hsplit_rhs] at hreal_chain
    have hpref_pos : 0 < (Real.pi * (N : ℝ) * h) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    have hnorm_le : ‖((N : ℝ) * h)⁻¹ • ∫ s in Set.Icc (-(N : ℝ) * h) 0,
          ((h : ℂ) * ∑ j ∈ Finset.range N, psi1 k p (s + (j : ℝ) * h))‖ ≤
        Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
      apply le_of_mul_le_mul_left _ hpref_pos
      linarith
    exact le_trans hG₁_avg hnorm_le
  -- Take `N → ∞`, then `M → ∞`, then `h → 0⁺`!
  have hstep_N : ∀ (h : ℝ), 0 < h → ∀ (M : ℕ), 1 ≤ M →
      Ckp - (∫ y in (Set.Icc (-(M : ℝ) * h) ((M : ℝ) * h))ᶜ, ‖psi1 k p y‖) ≤
        Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh M hM
    apply le_of_forall_pos_le_add
    intro ε hε
    set A : ℝ := ∫ y : ℝ, ‖psi1 k p y‖
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * M : ℝ) * A / ε)
    set N : ℕ := max N₀ (2 * M + 1)
    have hN_ge : 2 * M + 1 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have herr : ((2 * M : ℝ) / (N : ℝ)) * A ≤ ε := by
      have hN_gt : (2 * M : ℝ) * A / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left _ _))
      rw [div_lt_iff₀ hε] at hN_gt
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      linarith
    have hc := hcore h hh M hM N hN_ge
    linarith
  have hstep_M : ∀ (h : ℝ), 0 < h →
      Ckp ≤ Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) := by
    intro h hh
    have htend : Filter.Tendsto
        (fun M : ℕ => ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖)
        Filter.atTop (nhds 0) := by
      have hrew : (fun M : ℕ => ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖) =
          fun M : ℕ => ∫ y : ℝ, ((Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ).indicator
            (fun u => ‖psi1 k p u‖) y := by
        ext M; rw [integral_indicator measurableSet_Icc.compl]
      rw [hrew, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      apply tendsto_integral_of_dominated_convergence (fun y => ‖psi1 k p y‖)
      · intro M; exact hψ₁_int.norm.aestronglyMeasurable.indicator measurableSet_Icc.compl
      · exact hψ₁_int.norm
      · intro M; filter_upwards with y
        by_cases hy : y ∈ (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ
        · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (norm_nonneg _)]
        · rw [Set.indicator_of_notMem hy, norm_zero]
          exact norm_nonneg _
      · filter_upwards with y
        apply tendsto_const_nhds.congr'
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|y| / h)
        filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
        have hM_gt : |y| / h < ((M + 1 : ℕ) : ℝ) := by
          have h1 : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
          push_cast; linarith
        have hy_mem : y ∈ Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h) := by
          have habs : |y| < ((M + 1 : ℕ) : ℝ) * h := (div_lt_iff₀ hh).mp hM_gt
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy_mem)]
    have hle_ev : ∀ M : ℕ,
        Ckp - (∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖) ≤
          Rnorm * (I₀ * (I₀ + 2 * h * M₀) ^ (p - 1)) ^ (1 / p) :=
      fun M => hstep_N h hh (M + 1) (Nat.succ_pos M)
    have htend2 : Filter.Tendsto
        (fun M : ℕ => Ckp - ∫ y in (Set.Icc (-((M + 1 : ℕ) : ℝ) * h) (((M + 1 : ℕ) : ℝ) * h))ᶜ, ‖psi1 k p y‖)
        Filter.atTop (nhds (Ckp - 0)) := tendsto_const_nhds.sub htend
    simpa using le_of_tendsto htend2 (Filter.Eventually.of_forall hle_ev)
  -- Finally let `h → 0⁺` via `h = 1 / (n + 1)`!
  have htend_h : Filter.Tendsto
      (fun n : ℕ => Rnorm * (I₀ * (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1)) ^ (1 / p))
      Filter.atTop (nhds (Rnorm * (I₀ * I₀ ^ (p - 1)) ^ (1 / p))) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h1 : Filter.Tendsto (fun n : ℕ => I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) Filter.atTop (nhds I₀) := by
      simpa using (tendsto_const_nhds (x := I₀)).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hinv).mul tendsto_const_nhds)
    have h2 : Filter.Tendsto (fun n : ℕ => (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1))
        Filter.atTop (nhds (I₀ ^ (p - 1))) :=
      h1.rpow_const (Or.inl hI₀_pos.ne')
    have h3 : Filter.Tendsto (fun n : ℕ => (I₀ * (I₀ + 2 * ((n + 1 : ℕ) : ℝ)⁻¹ * M₀) ^ (p - 1)) ^ (1 / p))
        Filter.atTop (nhds ((I₀ * I₀ ^ (p - 1)) ^ (1 / p))) :=
      (tendsto_const_nhds.mul h2).rpow_const (Or.inl (mul_pos hI₀_pos (Real.rpow_pos_of_pos hI₀_pos _)).ne')
    exact tendsto_const_nhds.mul h3
  have hCkp_le : Ckp ≤ Rnorm * (I₀ * I₀ ^ (p - 1)) ^ (1 / p) :=
    ge_of_tendsto htend_h (Filter.Eventually.of_forall fun n =>
      hstep_M ((n + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))))
  have hI₀_simp : (I₀ * I₀ ^ (p - 1)) ^ (1 / p) = I₀ := by
    rw [show I₀ * I₀ ^ (p - 1) = I₀ ^ p from by
      nth_rw 1 [← Real.rpow_one I₀]
      rw [← Real.rpow_add hI₀_pos]; ring_nf]
    rw [← Real.rpow_mul hI₀_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hI₀_simp] at hCkp_le
  exact (div_le_iff₀ hI₀_pos).mpr hCkp_le

end OMA.P_arxiv_2109_08369_R1_H1

theorem OMA.solution : OMA.R_arxiv_2109_08369_R1.H1 :=
  fun k hk p hp => OMA.P_arxiv_2109_08369_R1_H1.solve_H1 k hk p hp
