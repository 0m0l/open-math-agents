import OMAStatements.S_mo_432134

/-!
# Equidistribution on admissible quadratic shells

The argument uses weighted Poisson summation, modular inversion for the finite
vector of lattice-coset theta functions, and a Fourier square-sum bound. A
single diagonal subsequence works for a countable generating family of
polynomial tests. Stone-Weierstrass extends the result to continuous tests,
and polar coordinates identify the specified ellipsoid measure.

The analytic strategy and the diagonal selection argument follow the
LeftToSolve wiki notes for mo-432134. The adapted TauCeti
lemmas are identified in their respective sections.
-/

section

/-!
Fourier transforms of powers of an isotropic complex linear form times a
Gaussian. The Gaussian derivative proof is adapted from TauCeti's
`Analysis/SpecialFunctions/Gaussian/Harmonic.lean` (Apache-2.0).
-/

noncomputable section

open Complex ContinuousLinearMap FourierTransform MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace EllipsoidShell

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def nullLinear (u v : V) : V →L[ℝ] ℂ :=
  ofRealCLM.comp ((innerSL ℝ).flip u) +
    I • (ofRealCLM.comp ((innerSL ℝ).flip v))

lemma nullLinear_apply (u v x : V) :
    nullLinear u v x = (⟪x, u⟫_ℝ : ℂ) + I * (⟪x, v⟫_ℝ : ℂ) := by
  rfl

lemma fderiv_gauss (b : ℂ) (x v : V) :
    fderiv ℝ (fun y : V ↦ cexp (-b * (‖y‖ : ℂ) ^ 2)) x v =
      -2 * b * (⟪x, v⟫_ℝ : ℂ) * cexp (-b * (‖x‖ : ℂ) ^ 2) := by
  have hsq : (fun y : V ↦ cexp (-b * (‖y‖ : ℂ) ^ 2)) =
      fun y : V ↦ cexp (-b * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by ext y; simp
  rw [hsq]
  have hinner := (ofRealCLM.hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-b)
  have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x hinner
  simp only [Function.comp_def, ofRealCLM_apply] at hexp
  rw [hexp.fderiv]
  simp only [ofReal_pow, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_apply,
    smul_apply, coe_innerSL_apply, ofRealCLM_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
  rw [real_inner_comm]
  ring

variable (u v : V) (b : ℂ) (n : ℕ)

def harmonicValue (x : V) : ℂ := nullLinear u v x ^ n * cexp (-b * (‖x‖ : ℂ) ^ 2)

lemma nullLinear_raising_cancel (huv : ⟪u, v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) :
    nullLinear u v u + I * nullLinear u v v = 0 := by
  have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [nullLinear_apply, nullLinear_apply, huv, hvu, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hnorm]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma harmonicValue_raising (huv : ⟪u, v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) (x : V) :
    fderiv ℝ (harmonicValue u v b n) x u + I * fderiv ℝ (harmonicValue u v b n) x v =
      (-2 * b) * harmonicValue u v b (n + 1) x := by
  have hpow := ((nullLinear u v).hasFDerivAt (x := x)).pow n
  have hg : DifferentiableAt ℝ (fun y : V ↦ cexp (-b * (‖y‖ : ℂ) ^ 2)) x := by
    have hinner := (ofRealCLM.hasFDerivAt.comp x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-b)
    have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x hinner
    simpa only [Function.comp_def, ofRealCLM_apply, ofReal_pow] using hexp.differentiableAt
  have h := (hpow.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (harmonicValue u v b n) x = _ at h
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_gauss, fderiv_gauss]
  calc _ = (-2 * b) * harmonicValue u v b (n + 1) x +
        cexp (-b * (‖x‖ : ℂ) ^ 2) * (n • nullLinear u v x ^ (n - 1)) *
          (nullLinear u v u + I * nullLinear u v v) := by
        rw [harmonicValue, pow_succ (nullLinear u v x) n, nullLinear_apply u v x]
        ring
    _ = _ := by rw [nullLinear_raising_cancel u v huv hnorm, mul_zero, add_zero]

def harmonicSchwartz (g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x ↦ nullLinear u v x ^ n) g

lemma harmonicSchwartz_apply {g : 𝓢(V, ℂ)}
    (hg : ∀ x, g x = cexp (-b * (‖x‖ : ℂ) ^ 2)) (x : V) :
    harmonicSchwartz u v n g x = harmonicValue u v b n x := by
  have h : (fun x ↦ nullLinear u v x ^ n).HasTemperateGrowth :=
    (nullLinear u v).hasTemperateGrowth.pow n
  rw [harmonicSchwartz, SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul, hg, harmonicValue]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma fourier_line_apply (g : 𝓢(V, ℂ)) (w ξ : V) :
    (𝓕 (∂_{w} g)) ξ = (2 * (Real.pi : ℂ) * I) * (⟪ξ, w⟫_ℝ : ℂ) * (𝓕 g) ξ := by
  have h : (inner ℝ · w : V → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip w).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul, Complex.real_smul]
  ring

/-- A degree-`n` power of a complex null form transforms with exactly one
homogeneous term, as the derivative in its own complex direction vanishes. -/
theorem fourier_harmonicGaussian {b : ℂ} (hb : 0 < b.re)
    (u v ξ : V) (huv : ⟪u, v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) (n : ℕ)
    {g : 𝓢(V, ℂ)} (hg : ∀ x, g x = cexp (-b * (‖x‖ : ℂ) ^ 2)) :
    (𝓕 (harmonicSchwartz u v n g)) ξ =
      ((Real.pi : ℂ) / b) ^ ((Module.finrank ℝ V : ℂ) / 2) *
      (-I * Real.pi / b) ^ n * nullLinear u v ξ ^ n *
      cexp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b) := by
  have hcoe (j : ℕ) : (harmonicSchwartz u v j g : V → ℂ) = harmonicValue u v b j :=
    funext (harmonicSchwartz_apply u v b j hg)
  induction n with
  | zero =>
    rw [SchwartzMap.fourier_coe, hcoe]
    have hzero : harmonicValue u v b 0 = fun x ↦ cexp (-b * (‖x‖ : ℂ) ^ 2) := by
      funext x
      simp [harmonicValue]
    rw [hzero]
    simpa only [pow_zero, one_mul, mul_one] using
      fourier_gaussian_innerProductSpace hb ξ
  | succ n ih =>
    have hraise : ∂_{u} (harmonicSchwartz u v n g) +
        I • ∂_{v} (harmonicSchwartz u v n g) =
        (-2 * b) • harmonicSchwartz u v (n + 1) g := by
      ext x
      simp only [add_apply, smul_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, hcoe, smul_eq_mul]
      exact harmonicValue_raising u v b n huv hnorm x
    have h := congrArg (fun f : 𝓢(V, ℂ) ↦ (𝓕 f) ξ) hraise
    simp only [FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply,
      smul_eq_mul, fourier_line_apply] at h
    have hb' : b ≠ 0 := fun h ↦ by simp [h] at hb
    apply mul_left_cancel₀ (a := -2 * b) (mul_ne_zero (by norm_num) hb')
    rw [← h, ih]
    simp only [pow_succ]
    rw [nullLinear_apply]
    field_simp

end EllipsoidShell

end

end

section

/- Adapted from TauCeti (Apache-2.0), Analysis/{SpecialFunctions/{Exp/Deriv,Gaussian/Basic},
   Distribution/SchwartzSpace/Gaussian}.lean. Copyright (c) 2026 The Tau Ceti contributors. -/

noncomputable section

open Complex Function
open scoped ContDiff FourierTransform Nat SchwartzMap

namespace EllipsoidShell

theorem norm_iteratedFDeriv_real_cexp (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← ((Complex.contDiff_exp (𝕜 := ℂ) (n := n)).contDiffAt).restrictScalars_iteratedFDeriv
      (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

theorem one_add_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ} :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ m ! / (a / 2) ^ m * Real.exp a := by
  set u := 1 + r
  rcases lt_or_ge |u| 1 with hu | hu
  · -- `|u| < 1`: the left-hand side is at most `1`, and so is no larger than the constant.
    have h := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) m
    rw [div_le_iff₀ (by positivity)] at h
    have hC : 1 ≤ m ! / (a / 2) ^ m * Real.exp a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc (a / 2) ^ m ≤ Real.exp (a / 2) * m ! := h
        _ ≤ Real.exp a * m ! := by gcongr; linarith
        _ = m ! * Real.exp a := mul_comm _ _
    refine le_trans ?_ hC
    calc u ^ m * Real.exp (-a * r ^ 2) ≤ |u| ^ m * Real.exp (-a * r ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow u m))
            (Real.exp_pos _).le
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg u) hu.le)
          (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · -- `r² ≥ u² / 2 - 1`, so `exp (-a r²) ≤ exp a * exp (-(a / 2) u²)`.
    have hexp : Real.exp (-a * r ^ 2) ≤ Real.exp a * Real.exp (-(a / 2 * u ^ 2)) := by
      rw [← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg (r - 1)]
    -- `u ^ m ≤ (u²) ^ m ≤ m! exp ((a / 2) u²) / (a / 2) ^ m`.
    have hpow : u ^ m ≤ m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (x := a / 2 * u ^ 2) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      calc u ^ m ≤ |u| ^ m := (le_abs_self _).trans_eq (abs_pow u m)
        _ ≤ (|u| ^ 2) ^ m := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hu (by omega)
        _ = (u ^ 2) ^ m := by rw [sq_abs]
        _ = (a / 2) ^ m * (u ^ 2) ^ m / (a / 2) ^ m := by field_simp
        _ ≤ Real.exp (a / 2 * u ^ 2) * m ! / (a / 2) ^ m := by gcongr
        _ = m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by ring
    calc u ^ m * Real.exp (-a * r ^ 2)
        ≤ m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) *
            (Real.exp a * Real.exp (-(a / 2 * u ^ 2))) := by gcongr
      _ = m ! / (a / 2) ^ m * Real.exp a := by
        rw [mul_assoc, mul_left_comm (Real.exp (a / 2 * u ^ 2)), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def gaussian {b : ℂ} (hb : 0 < b.re) : 𝓢(V, ℂ) where
  toFun x := cexp (-b * ‖x‖ ^ 2)
  smooth' := by
    have h : ContDiff ℝ ∞ fun x : V ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
    simp only [ofReal_pow] at h
    exact contDiff_exp.comp (contDiff_const.mul h)
  decay' k n := by
    -- The exponent `x ↦ -b * ‖x‖ ^ 2` has temperate growth.
    set f : V → ℂ := fun x ↦ -b * (‖x‖ : ℂ) ^ 2
    have hf : f.HasTemperateGrowth := by
      have : f = fun x ↦ (-b) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by ext; simp [f]
      rw [this]
      exact (HasTemperateGrowth.const _).mul
        (Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_norm_sq V))
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform n
    set m := k + k₁ * n
    refine ⟨n ! * (1 + C₁) ^ n * (m ! / (b.re / 2) ^ m * Real.exp b.re), fun x ↦ ?_⟩
    have hfx : ‖cexp (f x)‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
      rw [Complex.norm_exp]
      congr 1
      simp [f, ← ofReal_pow]
    -- Faà di Bruno for `Complex.exp ∘ f`, as in `Function.HasTemperateGrowth.comp'`.
    have hD : ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := by
      intro i hi hin
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hin x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp [hC₁])
            (one_le_pow₀ (by simp))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ ↦ (norm_iteratedFDeriv_real_cexp i (f x)).le) hD
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x ↦ cexp (-b * ‖x‖ ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k *
            (n ! * Real.exp (-b.re * ‖x‖ ^ 2) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n) := by
          rw [← hfx]
          gcongr
          · simp
          · exact hcomp
      _ = n ! * (1 + C₁) ^ n * ((1 + ‖x‖) ^ m * Real.exp (-b.re * ‖x‖ ^ 2)) := by
          simp only [m, mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_add_pow_mul_exp_neg_mul_sq_le hb m) (by positivity)

@[simp] theorem gaussian_apply {b : ℂ} (hb : 0 < b.re) (x : V) :
    gaussian hb x = cexp (-b * (‖x‖ : ℂ) ^ 2) := rfl

end EllipsoidShell

end

end

section

namespace EllipsoidShell

open MeasureTheory MeasureTheory.Measure Complex Set Metric Filter
open scoped InnerProductSpace FourierTransform SchwartzMap ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

lemma sphere_real_mass_pos : 0 < (volume : Measure E).toSphere.real univ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨pos_iff_ne_zero.mpr (fun h ↦ (volume : Measure E).toSphere_ne_zero
    (measure_univ_eq_zero.mp h)), measure_lt_top _ _⟩

lemma radial_gaussian_integral_pos (n k : ℕ) :
    0 < ∫ r : Ioi (0 : ℝ), (r : ℝ)^k * Real.exp (-(r : ℝ)^2)
      ∂volumeIoiPow n := by
  let f (r : ℝ) := r^(n+k) * Real.exp (-r^2)
  have hfi : IntegrableOn f (Ioi 0) := by
    simpa only [f, Real.rpow_natCast, neg_mul, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_sq one_pos
        (s := (n+k : ℕ)) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)))
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 < f r := by
    have : 0 < r := hr
    exact mul_pos (pow_pos this _) (Real.exp_pos _)
  have hInt : 0 < ∫ r in Ioi (0 : ℝ), f r := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact (hpos r hr).le) hfi]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support f := fun r hr ↦ (hpos r hr).ne'
    have : (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) ≠ 0 := by simp
    exact pos_iff_ne_zero.mpr fun h ↦ this (measure_mono_null hsub h)
  refine lt_of_lt_of_eq hInt ?_
  rw [volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  rw [← integral_subtype measurableSet_Ioi f]
  apply integral_congr_ae
  exact Eventually.of_forall fun r ↦ by
    have hp : 0 ≤ (r : ℝ) ^ n := pow_nonneg r.property.le _
    simp [f, pow_add, ENNReal.toReal_ofReal hp, smul_eq_mul, mul_assoc]

/-- Integrating a positive null-linear power on the sphere yields zero.
This is the Gaussian Fourier identity at frequency zero, with a
strictly positive radial factor removed by polar coordinates. -/
theorem integral_null_power (u v : E) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖)
    {k : ℕ} (hk : 0 < k) :
    ∫ s : UnitSphere E, nullLinear u v s.val ^ k ∂(volume : Measure E).toSphere = 0 := by
  let G := harmonicValue u v 1 k
  let g : 𝓢(E, ℂ) := gaussian (b := 1) (by simp)
  have hf := fourier_harmonicGaussian (b := 1) (by simp) u v (0 : E) huv hnorm k
    (g := g) (gaussian_apply (V := E) _)
  have hi : ∫ x : E, G x = 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hf
    have hg (x : E) : harmonicSchwartz u v k g x = G x :=
      harmonicSchwartz_apply u v 1 k (gaussian_apply (V := E) _) x
    simp only [hg] at hf
    simpa [hk.ne'] using hf
  let p := homeomorphUnitSphereProd E
  let H (s : UnitSphere E) := nullLinear u v s.val ^ k
  let D (r : Ioi (0 : ℝ)) := ((r.val^k * Real.exp (-r.val^2) : ℝ) : ℂ)
  let ρ := volumeIoiPow (Module.finrank ℝ E - 1)
  have hprod : ∫ z : UnitSphere E × Ioi (0 : ℝ),
      H z.1 * D z.2 ∂(volume : Measure E).toSphere.prod ρ = 0 := by
    have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    rw [← hp.integral_comp p.measurableEmbedding]
    trans ∫ x : ({0}ᶜ : Set E), G x.val ∂Measure.comap Subtype.val volume
    · apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        have hh (z : UnitSphere E × Ioi (0 : ℝ)) :
            H z.1 * D z.2 = G (p.symm z).val := by
          have hz : ‖z.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.1.property
          have hr : 0 < z.2.val := z.2.property
          rw [show (p.symm z).val = z.2.val • z.1.val from rfl]
          simp only [G, harmonicValue, H, D, map_smul, Complex.real_smul, norm_smul,
            Real.norm_of_nonneg hr.le, hz, mul_one, mul_pow, ofReal_mul, ofReal_pow,
            ofReal_exp, ofReal_neg]
          ring_nf
        simpa only [p.symm_apply_apply] using hh (p x)
    rw [integral_subtype_comap (measurableSet_singleton _).compl,
      restrict_compl_singleton, hi]
  rw [integral_prod_mul] at hprod
  have hr : (∫ r, D r ∂ρ) ≠ 0 := by
    rw [show (∫ r, D r ∂ρ) = ((∫ r : Ioi (0 : ℝ), r.val^k *
        Real.exp (-r.val^2) ∂ρ : ℝ) : ℂ) from integral_ofReal]
    exact ofReal_ne_zero.mpr (radial_gaussian_integral_pos _ k).ne'
  exact (mul_eq_zero.mp hprod).resolve_right hr

end
end EllipsoidShell

end

section

namespace EllipsoidShell

open MeasureTheory Set Finset
open scoped BigOperators

/-- A uniform bound on one horizontal line gives a bound for any finite
set of its squared Fourier coefficients. -/
theorem sum_sq_fourierCoeffOn_le (f : ℝ → ℂ) (hf : Continuous f) {B : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (I : Finset ℤ) :
    ∑ i ∈ I, ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f i‖ ^ 2 ≤ B ^ 2 := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hL : MemLp f 2 μ := by
    refine MemLp.of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact h x ⟨hx.1.le, hx.2⟩
  have hs := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hL
  have hb := hs.summable.sum_le_tsum I (fun i _ ↦ sq_nonneg _)
  rw [hs.tsum_eq] at hb
  simp only [sub_zero, inv_one, one_smul] at hb
  refine hb.trans ?_
  have hb' : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..1, B ^ 2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hf.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) _
  simpa using hb'

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable section

def charFrequency (n : ℤ) (x : ℝ) : ℂ :=
  cexp ((n : ℂ) * (2 * Real.pi * Complex.I) * (x : ℂ))

lemma continuous_charFrequency (n : ℤ) : Continuous (charFrequency n) := by
  unfold charFrequency
  fun_prop

@[simp] lemma norm_charFrequency (n : ℤ) (x : ℝ) : ‖charFrequency n x‖ = 1 := by
  simp [charFrequency, Complex.norm_exp, mul_re, mul_im]

lemma integral_charFrequency (n : ℤ) :
    (∫ x in (0 : ℝ)..1, charFrequency n x) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn, charFrequency]
  · have h : (n : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
      exact mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    unfold charFrequency
    rw [integral_exp_mul_complex h]
    simp [Complex.exp_int_mul_two_pi_mul_I]

lemma continuous_fourier_family {α : Type*} (freq : α → ℤ) (c : α → ℂ)
    (hc : Summable fun a ↦ ‖c a‖) :
    Continuous fun x ↦ ∑' a, c a * charFrequency (freq a) x := by
  exact continuous_tsum (fun a ↦ continuous_const.mul (continuous_charFrequency (freq a)))
    hc (fun a x ↦ by simp)

/-- The Fourier coefficient of an absolutely convergent family of characters
is the sum over the frequency fiber, without a distinct-frequency hypothesis. -/
theorem fourierCoeff_family {α : Type*} [Countable α] (freq : α → ℤ) (c : α → ℂ)
    (hc : Summable fun a ↦ ‖c a‖) (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun x ↦ ∑' a, c a * charFrequency (freq a) x) n =
      ∑' a, if freq a = n then c a else 0 := by
  classical
  have hf (x : ℝ) : fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = charFrequency (-n) x := by
    rw [fourier_coe_apply]
    simp [charFrequency]
    ring_nf
  rw [fourierCoeffOn_eq_integral]
  simp_rw [smul_eq_mul, hf, ← tsum_mul_left]
  simp only [sub_zero, div_one, one_smul]
  let g (a : α) (x : ℝ) : ℂ := charFrequency (-n) x * (c a * charFrequency (freq a) x)
  have hg (a : α) : Continuous (g a) :=
    (continuous_charFrequency _).mul (continuous_const.mul (continuous_charFrequency _))
  have hi (a : α) : Integrable (g a) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hg a).intervalIntegrable _ _).1
  have hs : Summable fun a ↦ ∫ x in Ioc (0 : ℝ) 1, ‖g a x‖ := by
    simpa [g, norm_mul, Real.volume_Ioc] using hc
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro a
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h : g a = fun x ↦ c a * charFrequency (freq a - n) x := by
    funext x
    unfold g charFrequency
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_charFrequency]
  by_cases he : freq a = n <;> simp [he, sub_eq_zero]

end

end EllipsoidShell

end

section

/- Adapted from TauCeti, Analysis/Distribution/SchwartzSpace/{Decay,ZLattice}.lean
   and Algebra/Module/ZLattice/Summable.lean (Apache-2.0).
   Copyright (c) 2026 The Tau Ceti contributors. -/

open Complex Filter Module Topology
open scoped Real InnerProductSpace SchwartzMap FourierTransform

namespace SchwartzMap

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_norm_le_mul_one_add_norm_pow_inv (f : 𝓢(E, F)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (y : E) (v : E'), 1 + ‖v‖ ≤ A * (1 + ‖y‖) →
      ‖f y‖ ≤ C * A ^ k * ((1 + ‖v‖) ^ k)⁻¹ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, (1 + ‖y‖) ^ k * ‖f y‖ ≤ C :=
    ⟨_, fun y ↦ by
      simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  refine ⟨C, le_trans (by positivity) (hC 0), fun A y v hv ↦ ?_⟩
  -- The premise forces `A > 0`, since both `1 + ‖v‖` and `1 + ‖y‖` are positive.
  have hA : 0 ≤ A := by nlinarith [norm_nonneg v, norm_nonneg y]
  have hpos : 0 < (1 + ‖v‖) ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖f y‖ * (1 + ‖v‖) ^ k
      ≤ ‖f y‖ * (A ^ k * (1 + ‖y‖) ^ k) := by
        rw [← mul_pow]
        gcongr
    _ = A ^ k * ((1 + ‖y‖) ^ k * ‖f y‖) := by ring
    _ ≤ A ^ k * C := by gcongr; exact hC y
    _ = C * A ^ k := mul_comm _ _

end SchwartzMap

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]

theorem summable_one_add_norm_rpow (r : ℝ) (hr : r < -Module.finrank ℤ L) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ r := by
  refine (summable_norm_rpow L r hr).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0 : L)] with ℓ hl
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_nonpos
    (by simpa using (norm_pos_iff.mpr hl : 0 < ‖ℓ‖)) (by simp) (by linarith)

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, `((1 + ‖ℓ‖) ^ r)⁻¹` is
summable as soon as the natural number `r` exceeds the rank of `L`. -/
theorem summable_one_add_norm_pow_inv {r : ℕ} (hr : Module.finrank ℤ L < r) :
    Summable fun ℓ : L ↦ ((1 + ‖(ℓ : E)‖) ^ r)⁻¹ :=
  (summable_one_add_norm_rpow L (-r) (neg_lt_neg (by exact_mod_cast hr))).congr fun ℓ ↦ by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem summable_norm_poisson_left (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ ‖f (v + ℓ)‖ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r < -finrank ℤ L := ⟨-finrank ℤ L - 1, by linarith⟩
  -- The points `v + ℓ` leave every compact set of `E`, because `L` is closed and discrete.
  have hL : Tendsto ((↑) : L → E) cofinite (cocompact E) :=
    L.toAddSubgroup.tendsto_coe_cofinite_of_discrete
      (isDiscrete_iff_discreteTopology.mpr ‹_›)
  have ht : Tendsto (fun ℓ : L ↦ v + (ℓ : E)) cofinite (cocompact E) :=
    (Homeomorph.addLeft v).isClosedEmbedding.tendsto_cocompact.comp hL
  refine summable_of_isBigO ((summable_norm_sub_rpow L r hr (-v)).congr fun ℓ ↦ ?_)
    ((f.isBigO_cocompact_rpow r).comp_tendsto ht).norm_left
  simp [add_comm]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function with values in a Banach space are
summable over a discrete subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ f (v + ℓ) :=
  (summable_norm_poisson_left L f v).of_norm

theorem exists_summable_forall_norm_poisson_left_le (f : 𝓢(E, F)) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  set k := finrank ℤ L + 1
  obtain ⟨C, -, hC⟩ := f.exists_norm_le_mul_one_add_norm_pow_inv (E' := E) k
  refine ⟨fun ℓ ↦ C * (1 + R) ^ k * ((1 + ‖(ℓ : E)‖) ^ k)⁻¹,
    (summable_one_add_norm_pow_inv L (r := k) (by omega)).mul_left _, fun ℓ x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  refine hC (1 + R) (x + ℓ) (ℓ : E) ?_
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have := norm_sub_le (x + ℓ) x
  rw [add_sub_cancel_left] at this
  nlinarith [norm_nonneg x, norm_nonneg (x + ℓ)]

/-- The periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` of a Schwartz function over a discrete subgroup
`L` is continuous. -/
theorem continuous_tsum_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) :
    Continuous fun x : E ↦ ∑' ℓ : L, f (x + ℓ) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_poisson_left_le L f (‖x₀‖ + 1)
  have : ContinuousOn (fun x : E ↦ ∑' ℓ : L, f (x + ℓ)) (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun ℓ ↦ (f.continuous.comp (continuous_add_const _)).continuousOn) hu
      fun ℓ x hx ↦ hle ℓ x <| mem_closedBall_zero_iff.2 <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

end ZLattice

end

section

/- Adapted from TauCeti, Analysis/Fourier/Poisson/Lattice.lean (Apache-2.0).
   Copyright (c) 2026 The Tau Ceti contributors. -/


open Complex Module MeasureTheory Set Submodule UnitAddTorus
open scoped Real InnerProductSpace SchwartzMap FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

namespace TauCeti.UnitAddTorus

variable {d : Type*}

theorem isOpenQuotientMap_coe :
    IsOpenQuotientMap fun x : d → ℝ ↦ fun i ↦ (x i : UnitAddCircle) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

variable [Fintype d]

theorem mFourier_coe_apply (n : d → ℤ) (x : d → ℝ) :
    mFourier n (fun i ↦ (x i : UnitAddCircle)) = cexp (2 * π * I * ∑ i, (n i : ℂ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ofReal_one, div_one, ← Complex.exp_sum]
  rw [Finset.mul_sum]
  refine congrArg cexp (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

end TauCeti.UnitAddTorus

namespace Module.Basis

variable {ι R S M : Type*} [Finite ι] [CommRing R] [IsDomain R] [Ring S] [Nontrivial S]
  [AddCommGroup M] [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M]
  [IsTorsionFree R S] (b : Basis ι S M)

/-- The `b`-coordinates of the vector with coordinates `n` in `b.restrictScalars R` are the
images `algebraMap R S (n i)` of its coordinates. -/
@[simp]
theorem repr_restrictScalars_equivFun_symm (n : ι → R) (i : ι) :
    b.repr ((b.restrictScalars R).equivFun.symm n : M) i = algebraMap R S (n i) := by
  rw [← b.restrictScalars_repr_apply R, ← equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The vector with coordinates `n` in `b.restrictScalars R` is, in `M`, the vector with
coordinates `fun i ↦ algebraMap R S (n i)` in `b`. -/
theorem coe_restrictScalars_equivFun_symm (n : ι → R) :
    ((b.restrictScalars R).equivFun.symm n : M) = b.equivFun.symm fun i ↦ algebraMap R S (n i) :=
  b.equivFun.eq_symm_apply.2 <| funext fun i ↦ by
    rw [equivFun_apply, repr_restrictScalars_equivFun_symm]

end Module.Basis

namespace OrthonormalBasis

noncomputable def latticeEquiv (o : OrthonormalBasis ι ℝ E) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

/-- The lattice equivalence is the inverse coordinate map of the restricted basis. -/
theorem latticeEquiv_def (o : OrthonormalBasis ι ℝ E) :
    o.latticeEquiv = (o.toBasis.restrictScalars ℤ).equivFun.symm := (rfl)

/-- The lattice vector with coordinates `n` in the basis `o` is `∑ i, n i • o i`. -/
theorem coe_latticeEquiv (o : OrthonormalBasis ι ℝ E) (n : ι → ℤ) :
    (o.latticeEquiv n : E) = ∑ i, (n i : ℝ) • o i := by
  rw [o.latticeEquiv_def, Basis.coe_restrictScalars_equivFun_symm, Basis.equivFun_symm_apply,
    o.coe_toBasis]
  simp only [eq_intCast]

/-- The real coordinates of an integer lattice vector are its integer coordinates cast to `ℝ`. -/
@[simp]
theorem repr_latticeEquiv (o : OrthonormalBasis ι ℝ E)
    (n : ι → ℤ) (i : ι) : o.repr (o.latticeEquiv n : E) i = (n i : ℝ) := by
  rw [← o.coe_toBasis_repr_apply, o.latticeEquiv_def, Basis.repr_restrictScalars_equivFun_symm,
    eq_intCast]


variable (o : OrthonormalBasis ι ℝ E)

/-! ### The torus of the lattice spanned by `o` -/

/-- The coordinates of `x` in the orthonormal basis `o`, read on the torus `(ℝ/ℤ)^ι`. -/
private noncomputable def toTorus (x : E) : UnitAddTorus ι :=
  fun i ↦ (o.repr x i : UnitAddCircle)

private theorem toTorus_def (x : E) : o.toTorus x = fun i ↦ (o.repr x i : UnitAddCircle) := rfl

/-- Two vectors have the same image on the torus exactly when they differ by a vector of the
lattice spanned by `o`. -/
private theorem toTorus_eq_toTorus_iff {x y : E} :
    o.toTorus x = o.toTorus y ↔ x - y ∈ span ℤ (range o.toBasis) := by
  rw [o.toBasis.mem_span_iff_repr_mem ℤ]
  simp [toTorus, funext_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]

private theorem toTorus_add (x : E) (ℓ : span ℤ (range o.toBasis)) :
    o.toTorus (x + ℓ) = o.toTorus x :=
  o.toTorus_eq_toTorus_iff.2 (by rw [add_sub_cancel_left]; exact ℓ.property)

/-- The torus is the quotient of `E` by the lattice spanned by `o`. -/
private theorem isQuotientMap_toTorus : Topology.IsQuotientMap o.toTorus :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.comp
    ((EuclideanSpace.equiv ι ℝ).toHomeomorph.isQuotientMap.comp o.repr.toHomeomorph.isQuotientMap)

/-- The exponential monomial of index `n` on the torus is the character `x ↦ exp (2πi ⟪x, m⟫_ℝ)`
of the lattice vector `m` with coordinates `n`. -/
private theorem mFourier_toTorus (n : ι → ℤ) (x : E) :
    mFourier n (o.toTorus x) = 𝐞 ⟪x, (o.latticeEquiv n : E)⟫_ℝ := by
  have h : ⟪x, (o.latticeEquiv n : E)⟫_ℝ = ∑ i, o.repr x i * n i := by
    rw [← o.sum_inner_mul_inner]
    simp only [real_inner_comm _ x, ← o.repr_apply_apply, o.repr_latticeEquiv]
  rw [h, toTorus_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem mFourier_neg_toTorus (n : ι → ℤ) (x : E) :
    mFourier (-n) (o.toTorus x) = 𝐞 (-⟪x, (o.latticeEquiv n : E)⟫_ℝ) := by
  rw [mFourier_toTorus, map_neg, Submodule.coe_neg, inner_neg_right]

/-! ### Measure theory of the coordinates -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinates in the basis `o`, as a measurable equivalence onto `ι → ℝ`. -/
private noncomputable def coords : E ≃ᵐ (ι → ℝ) :=
  o.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm

omit [FiniteDimensional ℝ E] in
private theorem coords_apply (x : E) : o.coords x = ⇑(o.repr x) := rfl

private theorem measurePreserving_coords : MeasurePreserving o.coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).comp
    o.measurePreserving_measurableEquiv

/-- The cube `(0, 1]^ι` in the coordinates of `o` is the fundamental domain of the lattice
spanned by `o`, up to a null set. -/
private theorem coords_preimage_ae_eq_fundamentalDomain :
    o.coords ⁻¹' {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      ZSpan.fundamentalDomain o.toBasis := by
  have hcube : {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1 := by
    have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    simpa [Set.pi, volume_pi] using this
  have hset : o.coords ⁻¹' (univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain o.toBasis := by
    ext x
    simp only [mem_preimage, mem_univ_pi, coords_apply, ZSpan.mem_fundamentalDomain,
      o.coe_toBasis_repr_apply]
  rw [← hset]
  exact o.measurePreserving_coords.quasiMeasurePreserving.preimage_ae_eq hcube

end OrthonormalBasis

namespace SchwartzMap

open OrthonormalBasis

variable (f : 𝓢(E, ℂ)) (o : OrthonormalBasis ι ℝ E)

/-! ### The periodization of a Schwartz function -/

variable [FiniteDimensional ℝ E]

/-- The periodization `x ↦ ∑' ℓ, f (x + ℓ)` of `f` over the lattice spanned by `o`, on `E`. -/
private noncomputable def periodizationAux : C(E, ℂ) :=
  ⟨fun x ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ), ZLattice.continuous_tsum_poisson_left _ f⟩

private theorem factorsThrough_periodizationAux :
    Function.FactorsThrough (periodizationAux f o) o.toTorus := fun x y h ↦ by
  obtain ⟨ℓ₀, rfl⟩ : ∃ ℓ₀ : span ℤ (range o.toBasis), y + ℓ₀ = x :=
    ⟨⟨x - y, o.toTorus_eq_toTorus_iff.1 h⟩, add_sub_cancel _ _⟩
  -- Translating by the lattice vector `ℓ₀` permutes the terms of the periodization.
  simp only [periodizationAux, ContinuousMap.coe_mk, add_assoc]
  exact (Equiv.addLeft ℓ₀).tsum_eq fun ℓ ↦ f (y + ℓ)

/-- The periodization of `f` over the lattice spanned by `o`, on the torus. -/
private noncomputable def periodization : C(UnitAddTorus ι, ℂ) :=
  o.isQuotientMap_toTorus.lift (f := ⟨o.toTorus, o.isQuotientMap_toTorus.continuous⟩)
    (periodizationAux f o) (factorsThrough_periodizationAux f o)

private theorem periodization_toTorus (x : E) :
    periodization f o (o.toTorus x) = ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) :=
  DFunLike.congr_fun (o.isQuotientMap_toTorus.lift_comp
    (f := ⟨o.toTorus, o.isQuotientMap_toTorus.continuous⟩) (periodizationAux f o)
    (factorsThrough_periodizationAux f o)) x

/-! ### The Fourier coefficients of the periodization -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The `n`-th Fourier coefficient of the periodization, as an integral over the fundamental
domain of the lattice spanned by `o`. -/
private theorem mFourierCoeff_periodization_eq_setIntegral (n : ι → ℤ) :
    mFourierCoeff (periodization f o) n =
      ∫ x in ZSpan.fundamentalDomain o.toBasis,
        mFourier (-n) (o.toTorus x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) := by
  rw [mFourierCoeff_eq_integral _ n 0,
    ← o.measurePreserving_coords.setIntegral_preimage_emb o.coords.measurableEmbedding,
    setIntegral_congr_set o.coords_preimage_ae_eq_fundamentalDomain]
  refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
  -- At `o.coords x`, the coordinates read on the torus are `o.toTorus x`.
  simp only [coords_apply, ← toTorus_def, smul_eq_mul, periodization_toTorus]

/-- Over the bounded fundamental domain, the periodization may be integrated term by term
against a character. -/
private theorem setIntegral_mul_tsum (n : ι → ℤ) :
    ∫ x in ZSpan.fundamentalDomain o.toBasis,
        mFourier (-n) (o.toTorus x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) =
      ∑' ℓ : span ℤ (range o.toBasis),
        ∫ x in ZSpan.fundamentalDomain o.toBasis, mFourier (-n) (o.toTorus x) * f (x + ℓ) := by
  set D := ZSpan.fundamentalDomain o.toBasis
  have hD := ZSpan.fundamentalDomain_isBounded o.toBasis
  have hχ : Continuous fun x ↦ mFourier (-n) (o.toTorus x) :=
    (mFourier (-n)).continuous.comp o.isQuotientMap_toTorus.continuous
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  obtain ⟨u, hu, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le
    (span ℤ (range o.toBasis)) f R
  have hint (ℓ : span ℤ (range o.toBasis)) :
      Integrable (fun x ↦ mFourier (-n) (o.toTorus x) * f (x + ℓ)) (volume.restrict D) :=
    ((hχ.mul (f.continuous.comp (continuous_add_const _))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hR
  -- The character has norm one, so the integral of the `ℓ`-th term is at most `u ℓ * vol D`.
  have hsum : Summable fun ℓ : span ℤ (range o.toBasis) ↦
      ∫ x in D, ‖mFourier (-n) (o.toTorus x) * f (x + ℓ)‖ := by
    refine Summable.of_nonneg_of_le (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun ℓ ↦ ?_) (hu.mul_right (volume.real D))
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
      (f := fun x ↦ ‖mFourier (-n) (o.toTorus x) * f (x + ℓ)‖) (C := u ℓ) hD.measure_lt_top
      fun x hx ↦ by simpa [mFourier_neg_toTorus, Circle.norm_coe] using hle ℓ x (hR hx)
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at this
  simp_rw [← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm hint hsum).symm

/-- The `n`-th Fourier coefficient of the periodization is the Fourier transform of `f` at the
lattice vector with coordinates `n`. -/
private theorem mFourierCoeff_periodization (n : ι → ℤ) :
    mFourierCoeff (periodization f o) n = 𝓕 (f : E → ℂ) (o.latticeEquiv n) := by
  have : VAddInvariantMeasure (span ℤ (range o.toBasis)) E volume :=
    inferInstanceAs (VAddInvariantMeasure (span ℤ (range o.toBasis)).toAddSubgroup E volume)
  rw [mFourierCoeff_periodization_eq_setIntegral, setIntegral_mul_tsum, Real.fourier_eq,
    (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _
      ((Real.fourierIntegral_convergent_iff _).2 f.integrable)]
  -- Reassemble the translates of the fundamental domain: the character is `L`-periodic.
  congr 1 with ℓ
  refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
  simp only [Submodule.vadd_def, vadd_eq_add, Circle.smul_def, smul_eq_mul, add_comm (ℓ : E) x]
  rw [← mFourier_neg_toTorus, toTorus_add]

private theorem summable_mFourierCoeff_periodization :
    Summable (mFourierCoeff (periodization f o)) := by
  have h : Summable fun ℓ : span ℤ (range o.toBasis) ↦ 𝓕 (f : E → ℂ) ℓ := by
    simpa [SchwartzMap.fourier_coe] using
      ZLattice.summable_poisson_left (span ℤ (range o.toBasis)) (𝓕 f) 0
  convert o.latticeEquiv.toEquiv.summable_iff.2 h using 1
  ext n
  exact mFourierCoeff_periodization f o n

/-! ### Poisson summation -/

/-- **Poisson's summation formula** over the lattice `L` spanned by an orthonormal basis `o` of a
finite-dimensional real inner product space: for a Schwartz function `f` and `v : E`,
`∑' ℓ : L, f (v + ℓ) = ∑' m : L, 𝓕 f m * exp (2πi ⟪v, m⟫_ℝ)`. For the standard basis of
`EuclideanSpace ℝ ι` this is Poisson summation over `ℤ^ι`. -/
theorem tsum_eq_tsum_fourier_span_orthonormalBasis (v : E) :
    ∑' ℓ : span ℤ (Set.range o), f (v + ℓ) =
      ∑' m : span ℤ (Set.range o), 𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫_ℝ) := by
  have h := hasSum_mFourier_series_apply_of_summable (summable_mFourierCoeff_periodization f o)
    (o.toTorus v)
  rw [periodization_toTorus] at h
  rw [← o.coe_toBasis, ← h.tsum_eq, ← o.latticeEquiv.toEquiv.tsum_eq]
  congr 1 with n
  rw [LinearEquiv.coe_toEquiv, mFourierCoeff_periodization, mFourier_toTorus, smul_eq_mul,
    Real.fourierChar_apply]
  congr 2
  push_cast
  ring


end SchwartzMap

end

section

namespace EllipsoidShell

open scoped BigOperators

noncomputable section

variable {G E : Type*} [AddCommGroup G]

/-- Separate a group element into a chosen coset representative and a
translation by the subgroup, without multiplicities. -/
def cosetEquiv (H : AddSubgroup G) : (G ⧸ H) × H ≃ G := by
  classical
  refine Equiv.ofBijective (fun p ↦ p.1.out + p.2.val) ⟨?_, ?_⟩
  · intro p q hpq
    have hc (a : (G ⧸ H) × H) :
        QuotientAddGroup.mk (a.1.out + a.2.val) = a.1 := by
      have hout : (QuotientAddGroup.mk a.1.out : G ⧸ H) = a.1 := Quotient.out_eq _
      rw [QuotientAddGroup.mk_add, hout, (QuotientAddGroup.eq_zero_iff _).mpr a.2.2, add_zero]
    have he := (hc p).symm.trans ((congrArg (QuotientAddGroup.mk (s := H)) hpq).trans (hc q))
    refine Prod.ext he (Subtype.ext ?_)
    change p.1.out + p.2.val = q.1.out + q.2.val at hpq
    rw [he] at hpq
    exact add_left_cancel hpq
  · intro x
    let c : G ⧸ H := QuotientAddGroup.mk x
    have h : x - c.out ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq c).symm
    exact ⟨(c, ⟨x - c.out, h⟩), by simp [sub_eq_add_neg, add_left_comm]⟩

lemma cosetEquiv_apply (H : AddSubgroup G) (c : G ⧸ H) (h : H) :
    cosetEquiv H (c,h) = c.out + h.val := rfl

theorem tsum_cosets (H : AddSubgroup G) [Fintype (G ⧸ H)]
    [NormedAddCommGroup E] [CompleteSpace E] (f : G → E) (hf : Summable f) :
    (∑' x, f x) = ∑ c : G ⧸ H, ∑' h : H, f (c.out + h.val) := by
  let e := cosetEquiv H
  rw [← e.tsum_eq]
  change (∑' x : (G ⧸ H) × H, (f ∘ e) x) = _
  rw [(e.summable_iff.mpr hf).tsum_prod, tsum_fintype]
  rfl

end

open Matrix

theorem finite_quotient_matrix_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    Finite ((ι → ℤ) ⧸ (M.mulVecLin.range.toAddSubgroup)) := by
  classical
  let H := M.mulVecLin.range.toAddSubgroup
  let f (z : ι → Fin M.det.natAbs) : (ι → ℤ) ⧸ H := QuotientAddGroup.mk fun i ↦ (z i).val
  apply Finite.of_surjective f
  intro q
  let a := q.out
  let r (i : ι) : ℤ := a i % M.det
  have hr0 (i : ι) : 0 ≤ r i := Int.emod_nonneg _ hM
  have hr (i : ι) : (r i).toNat < M.det.natAbs := by
    have h := Int.emod_lt_abs (a i) hM
    change r i < |M.det| at h
    rw [← Int.natCast_natAbs, ← Int.toNat_of_nonneg (hr0 i)] at h
    exact_mod_cast h
  let z (i : ι) : Fin M.det.natAbs := ⟨(r i).toNat, hr i⟩
  have ha : (QuotientAddGroup.mk a : (ι → ℤ) ⧸ H) = q := Quotient.out_eq _
  refine ⟨z, ?_⟩
  rw [← ha]
  change QuotientAddGroup.mk (fun i ↦ ((z i).val : ℤ)) = QuotientAddGroup.mk a
  have hz : (fun i ↦ ((z i).val : ℤ)) = r := funext fun i ↦ Int.toNat_of_nonneg (hr0 i)
  rw [hz, QuotientAddGroup.eq_iff_sub_mem]
  let t (i : ι) : ℤ := -(a i / M.det)
  refine ⟨M.adjugate *ᵥ t, ?_⟩
  change M *ᵥ (M.adjugate *ᵥ t) = r - a
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  change M.det * (-(a i / M.det)) = (a i % M.det) - a i
  have e := Int.emod_add_mul_ediv (a i) M.det
  linarith

lemma mulVec_injective_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) : Function.Injective M.mulVec := by
  intro x y hxy
  have h := congrArg M.adjugate.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  funext j
  exact mul_left_cancel₀ hM (congrFun h j)

noncomputable def matrixRangeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) : (ι → ℤ) ≃ M.mulVecLin.range.toAddSubgroup :=
  Equiv.ofBijective (fun x ↦ ⟨M *ᵥ x, ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ mulVec_injective_of_det_ne_zero M hM (congrArg Subtype.val h),
      fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

lemma matrixRangeEquiv_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (x : ι → ℤ) :
    (matrixRangeEquiv M hM x).val = M *ᵥ x := rfl

end EllipsoidShell

end

section

namespace EllipsoidShell

open Matrix Finset ContinuousLinearMap
open scoped BigOperators InnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def stdLattice (o : OrthonormalBasis ι ℝ E) : (ι → ℤ) →+ E :=
  (Submodule.subtype _).toAddMonoidHom.comp o.latticeEquiv.toAddEquiv.toAddMonoidHom

lemma stdLattice_coe (o : OrthonormalBasis ι ℝ E) (x : ι → ℤ) :
    stdLattice o x = ∑ i, (x i : ℝ) • o i := o.coe_latticeEquiv _

def primal (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) : (ι → ℤ) →+ E :=
  A.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp (stdLattice o)

def dual (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) : (ι → ℤ) →+ E :=
  (adjoint (A.symm : E →L[ℝ] E)).toLinearMap.toAddMonoidHom.comp (stdLattice o)

lemma primal_apply (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (x : ι → ℤ) :
    primal o A x = A (stdLattice o x) := rfl

lemma dual_apply (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (x : ι → ℤ) :
    dual o A x = adjoint (A.symm : E →L[ℝ] E) (stdLattice o x) := rfl

lemma inner_std_basis (o : OrthonormalBasis ι ℝ E) (x : ι → ℤ) (i : ι) :
    ⟪o i, stdLattice o x⟫_ℝ = (x i : ℝ) := by
  rw [← o.repr_apply_apply]
  exact o.repr_latticeEquiv _ _

lemma inner_dual_primal (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (x y : ι → ℤ) :
    ⟪dual o A x, primal o A y⟫_ℝ = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  rw [dual_apply, primal_apply, adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [← o.sum_inner_mul_inner]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (o i) (stdLattice o x), inner_std_basis, inner_std_basis]

lemma dual_gram (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ)) (x : ι → ℤ) :
    dual o A (M *ᵥ x) = primal o A x := by
  suffices hh : stdLattice o (M *ᵥ x) = adjoint (A : E →L[ℝ] E) (A (stdLattice o x)) by
    rw [dual_apply, primal_apply, hh]
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left, adjoint_inner_left]
    simp
  apply o.repr.injective
  apply (WithLp.equiv 2 (ι → ℝ)).injective
  funext i
  change o.repr (stdLattice o (M *ᵥ x)) i =
    o.repr (adjoint (A : E →L[ℝ] E) (A (stdLattice o x))) i
  rw [o.repr_apply_apply, o.repr_apply_apply, inner_std_basis, adjoint_inner_right]
  rw [stdLattice_coe o x, map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, Matrix.mulVec, dotProduct, Int.cast_sum,
    Int.cast_mul]
  apply sum_congr rfl fun j _ ↦ ?_
  change (M i j : ℝ) * (x j : ℝ) = (x j : ℝ) * ⟪A (o i), A (o j)⟫_ℝ
  rw [hM, mul_comm]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex ModularGroup UpperHalfPlane
open scoped UpperHalfPlane FourierTransform SchwartzMap InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def thetaParameter (z : ℍ) : ℂ := -(Real.pi : ℂ) * Complex.I * z

lemma re_thetaParameter_pos (z : ℍ) : 0 < (thetaParameter z).re := by
  have h := z.im_pos
  simpa [thetaParameter, mul_re, mul_im] using (mul_pos Real.pi_pos h)

def thetaSchwartz (u v : E) (k : ℕ) (z : ℍ) : 𝓢(E, ℂ) :=
  harmonicSchwartz u v k (gaussian (re_thetaParameter_pos z))

lemma thetaSchwartz_apply (u v : E) (k : ℕ) (z : ℍ) (x : E) :
    thetaSchwartz u v k z x = nullLinear u v x ^ k *
      cexp ((Real.pi : ℂ) * Complex.I * (z : ℂ) * (‖x‖ : ℂ)^2) := by
  rw [thetaSchwartz, harmonicSchwartz_apply u v (thetaParameter z) k
    (gaussian_apply (re_thetaParameter_pos z)), harmonicValue, thetaParameter]
  simp

def thetaFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (z : ℍ) : ℂ :=
  ((Real.pi : ℂ) / thetaParameter z) ^ ((Module.finrank ℝ E : ℂ) / 2) *
    (-Complex.I * Real.pi / thetaParameter z) ^ k

lemma norm_thetaFactor (k : ℕ) (z : ℍ) :
    ‖thetaFactor E k z‖ = ‖(z : ℂ)‖ ^ (-((Module.finrank ℝ E : ℝ) / 2 + k)) := by
  have hp := norm_pos_iff.mpr z.ne_zero
  have habs : ‖thetaParameter z‖ = Real.pi * ‖(z : ℂ)‖ := by
    simp [thetaParameter, abs_of_nonneg Real.pi_pos.le]
  unfold thetaFactor
  rw [norm_mul, ← ofReal_natCast, ← ofReal_ofNat, ← ofReal_div, norm_cpow_real,
    norm_pow, norm_div, norm_div, habs]
  simp only [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div, ← Real.rpow_natCast,
    ← Real.rpow_add (inv_pos.mpr hp), Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma thetaFourier (u v ξ : E) (huv : ⟪u, v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) (k : ℕ) (z : ℍ) :
    (𝓕 (thetaSchwartz u v k z)) ξ = thetaFactor E k z * thetaSchwartz u v k (S • z) ξ := by
  rw [thetaSchwartz, fourier_harmonicGaussian (re_thetaParameter_pos z) u v ξ huv hnorm k
    (gaussian_apply (re_thetaParameter_pos z)), thetaSchwartz_apply, thetaFactor]
  rw [mul_assoc]
  congr 2
  simp only [thetaParameter, modular_S_smul, coe_mk, inv_neg]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, I_ne_zero, z.ne_zero]
  ring_nf
  simp [I_sq]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex MeasureTheory MeasureTheory.Measure
open scoped Real InnerProductSpace SchwartzMap FourierTransform ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive change-of-variables scalar for Fourier transformation.
It need not be identified by a determinant when the same automorphism is
used in the two reciprocal theta transformations. -/
theorem fourier_change (A : E ≃L[ℝ] E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : E → ℂ) (y : E),
      𝓕 (f ∘ A) y = c • 𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  let μ : Measure E := volume
  let ν : Measure E := μ.map A.toLinearEquiv
  have : IsAddHaarMeasure ν := MeasureTheory.Measure.MapLinearEquiv.isAddHaarMeasure μ A.toLinearEquiv
  let c := addHaarScalarFactor ν μ
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  have hν : ν = (c : ℝ≥0∞) • μ := isAddLeftInvariant_eq_smul ν μ
  refine ⟨c, by exact_mod_cast hc, fun f y ↦ ?_⟩
  have hinner (x : E) :
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫_ℝ = ⟪x, y⟫_ℝ := by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  let g : E → ℂ := fun x ↦ 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫_ℝ) • f x
  change ∫ x, g (A x) = (c : ℝ) • ∫ x, g x
  have hmap : (∫ x, g (A x)) = ∫ x, g x ∂ν :=
    (integral_map_equiv (μ := μ) A.toHomeomorph.toMeasurableEquiv g).symm
  rw [hmap, hν, integral_smul_measure, ENNReal.coe_toReal]

/-- Poisson summation in basis coordinates, retaining the positive Haar
scalar rather than computing the lattice covolume. -/
theorem poisson_basis {ι : Type*} [Fintype ι] (o : OrthonormalBasis ι ℝ E)
    (A : E ≃L[ℝ] E) : ∃ c : ℝ, 0 < c ∧ ∀ (f : 𝓢(E, ℂ)) (x : E),
      (∑' n : ι → ℤ, f (x + A (o.latticeEquiv n))) =
        (c : ℂ) * ∑' n : ι → ℤ,
          let ξ := ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) (o.latticeEquiv n)
          𝓕 (f : E → ℂ) ξ * cexp (2 * Real.pi * I * ⟪x, ξ⟫_ℝ) := by
  obtain ⟨c, hc, hcv⟩ := fourier_change A
  refine ⟨c, hc, fun f x ↦ ?_⟩
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hp := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o (A.symm x)
  rw [← o.coe_toBasis, ← o.latticeEquiv.toEquiv.tsum_eq,
    ← o.latticeEquiv.toEquiv.tsum_eq] at hp
  have h (y : E) : (𝓕 (g : E → ℂ)) y = (c : ℂ) *
      𝓕 (f : E → ℂ) (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
    simpa [g, Complex.real_smul] using hcv f y
  simp only [LinearEquiv.coe_toEquiv] at hp
  calc (∑' n : ι → ℤ, f (x + A (o.latticeEquiv n))) =
      ∑' n : ι → ℤ, g (A.symm x + o.latticeEquiv n) := by
        apply tsum_congr
        intro n
        simp [g]
    _ = _ := hp.trans (by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp
      rw [h, ContinuousLinearMap.adjoint_inner_right]
      simp [mul_assoc])

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

def transform (K : ι → ι → ℂ) (u : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, K i j * u j

def energy (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

lemma energy_complex (u : ι → ℂ) :
    (energy u : ℂ) = ∑ i, conj (u i) * u i := by
  rw [energy, ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [← normSq_eq_norm_sq, mul_comm, mul_conj]

/-- Two inverse theta transformations control the energy without evaluating
the determinant or proving character orthogonality in the discriminant group.
Only the symmetry and the conjugate-row rule of the kernel are needed. -/
theorem energy_of_reciprocal_transform (K : ι → ι → ℂ) (negIdx : ι → ι)
    (hK : ∀ i j, conj (K i j) = K (negIdx j) i)
    (u v : ι → ℂ) (a b e : ℂ) (hb : b ≠ 0) (he : ‖e‖ = 1)
    (hu : ∀ i, u (negIdx i) = e * u i)
    (hv : ∀ i, v i = a * transform K u i)
    (hinv : ∀ i, u i = b * transform K v i) :
    energy v = (‖a‖ / ‖b‖) * energy u := by
  have hvb (i : ι) : transform K v i = b⁻¹ * u i := by
    rw [hinv i, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have expand : (energy v : ℂ) = (conj a * (b⁻¹ * e)) * (energy u : ℂ) := by
    rw [energy_complex, energy_complex]
    calc ∑ i, conj (v i) * v i =
        conj a * ∑ i, ∑ j, conj (u j) * (K (negIdx j) i * v i) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i _
          have hconj : conj (v i) = conj a * ∑ j, K (negIdx j) i * conj (u j) := by
            rw [hv i, map_mul, transform, map_sum]
            simp only [map_mul, hK]
          rw [hconj, mul_assoc, Finset.sum_mul]
          congr 1
          apply sum_congr rfl
          intro j _
          ring
      _ = _ := by
        rw [sum_comm]
        simp only [← mul_sum]
        change conj a * ∑ i, conj (u i) * transform K v (negIdx i) = _
        simp only [hvb, hu]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        ring
  have hnonneg (w : ι → ℂ) : 0 ≤ energy w := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := congrArg norm expand
  simpa [Complex.norm_real, Real.norm_of_nonneg (hnonneg u), Real.norm_of_nonneg (hnonneg v),
    norm_mul, norm_inv, he, div_eq_mul_inv] using h

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open ModularGroup UpperHalfPlane MatrixGroups
open scoped UpperHalfPlane

/-- A bound above height `1/2` propagates to all heights for a function
invariant under the generators of the modular group. -/
theorem globalBound_of_invariant (F : ℍ → ℝ) (C : ℝ)
    (hS : ∀ z, F (S • z) = F z) (hT : ∀ z, F (T • z) = F z)
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → F z ≤ C) (z : ℍ) : F z ≤ C := by
  let G : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ w : ℍ, F (g • w) = F w}
      mul_mem' := fun {a b} ha hb w ↦ by rw [mul_smul, ha, hb]
      one_mem' := fun w ↦ by rw [one_smul]
      inv_mem' := fun {a} ha w ↦ by simpa using (ha (a⁻¹ • w)).symm }
  have hG : G = ⊤ := by
    apply top_unique
    rw [← SpecialLinearGroup.SL2Z_generators]
    refine (Subgroup.closure_le _).mpr ?_
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | h
    · exact hS
    · rw [Set.mem_singleton_iff] at h
      subst a
      exact hT
  obtain ⟨γ, hγ⟩ := exists_one_half_le_im_smul z
  have hm : γ ∈ G := hG ▸ Subgroup.mem_top γ
  have e : F (γ • z) = F z := hm z
  rw [← e]
  exact hC _ hγ

theorem globalBound_of_weight (F : ℍ → ℝ) (κ C : ℝ)
    (hS : ∀ z : ℍ, F (S • z) = ‖(z : ℂ)‖ ^ (2 * κ) * F z)
    (hT : ∀ z, F (T • z) = F z)
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → z.im ^ κ * F z ≤ C) (z : ℍ) :
    z.im ^ κ * F z ≤ C := by
  refine globalBound_of_invariant (fun z ↦ z.im ^ κ * F z) C ?_ ?_ hC z
  · intro w
    have hp : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.ne_zero
    simp only [hS, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S,
      Complex.normSq_eq_norm_sq]
    rw [Real.div_rpow w.im_pos.le (sq_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul hp.le]
    push_cast
    field_simp [(Real.rpow_pos_of_pos hp _).ne']
  · intro w
    rw [im_T_smul, hT]

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Finset Matrix ContinuousLinearMap ModularGroup UpperHalfPlane
open scoped BigOperators ComplexConjugate FourierTransform InnerProductSpace SchwartzMap UpperHalfPlane

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

lemma adjoint_inverse_apply (A : E ≃L[ℝ] E) (x : E) :
    adjoint (A.symm : E →L[ℝ] E) (adjoint (A : E →L[ℝ] E) x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, adjoint_inner_left]
  simp

def adjointEquiv (A : E ≃L[ℝ] E) : E ≃L[ℝ] E where
  toFun := adjoint (A : E →L[ℝ] E)
  invFun := adjoint (A.symm : E →L[ℝ] E)
  left_inv := adjoint_inverse_apply A
  right_inv := adjoint_inverse_apply A.symm
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (adjoint _).continuous
  continuous_invFun := (adjoint _).continuous

lemma summable_image (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) (x : E) :
    Summable (fun n : ι → ℤ ↦ ‖f (x + primal o A n)‖) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have h := ZLattice.summable_norm_poisson_left
    (Submodule.span ℤ (Set.range o.toBasis)) g (A.symm x)
  have he := o.latticeEquiv.toEquiv.summable_iff.mpr h
  change Summable (fun n : ι → ℤ ↦ ‖f (x + A (o.latticeEquiv n))‖)
  convert he using 1
  funext n
  change ‖f (x + A (o.latticeEquiv n))‖ = ‖g (A.symm x + o.latticeEquiv n)‖
  simp [g]

lemma summable_dual (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (f : 𝓢(E, ℂ)) :
    Summable (fun n : ι → ℤ ↦ ‖f (dual o A n)‖) := by
  simpa [primal_apply, dual_apply, adjointEquiv] using summable_image o (adjointEquiv A.symm) f 0

abbrev LatticeQuot (M : Matrix ι ι ℤ) := (ι → ℤ) ⧸ M.mulVecLin.range.toAddSubgroup

def cosetTheta (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (u v : E) (k : ℕ) (z : ℍ) (γ : LatticeQuot M) : ℂ :=
  ∑' x : ι → ℤ, thetaSchwartz u v k z (dual o A γ.out + primal o A x)

def thetaPhase (x y : E) : ℂ := cexp (2 * Real.pi * Complex.I * ⟪x, y⟫_ℝ)

@[simp] lemma norm_thetaPhase (x y : E) : ‖thetaPhase x y‖ = 1 := by
  simp [thetaPhase, Complex.norm_exp, mul_re, mul_im]

lemma thetaPhase_add_right (x y z : E) :
    thetaPhase x (y + z) = thetaPhase x y * thetaPhase x z := by
  unfold thetaPhase
  rw [inner_add_right, ofReal_add, mul_add, Complex.exp_add]

lemma thetaPhase_comm (x y : E) : thetaPhase x y = thetaPhase y x := by
  simp only [thetaPhase, real_inner_comm x y]

lemma thetaPhase_dual_primal (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (x y : ι → ℤ) :
    thetaPhase (dual o A x) (primal o A y) = 1 := by
  rw [thetaPhase, inner_dual_primal, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

def thetaKernel (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (γ δ : LatticeQuot M) : ℂ := thetaPhase (dual o A γ.out) (dual o A δ.out)

lemma repr_difference (M : Matrix ι ι ℤ) (γ : LatticeQuot M) (q : ι → ℤ)
    (hq : (QuotientAddGroup.mk q : LatticeQuot M) = γ) : ∃ n, γ.out = q + M *ᵥ n := by
  have hout : (QuotientAddGroup.mk γ.out : LatticeQuot M) = γ := Quotient.out_eq _
  have he := QuotientAddGroup.eq_iff_sub_mem.mp (hout.trans hq.symm)
  obtain ⟨n, hn⟩ := he
  change M *ᵥ n = γ.out - q at hn
  exact ⟨n, by rw [hn]; abel⟩

lemma cosetTheta_at_repr (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ))
    (u v : E) (k : ℕ) (z : ℍ) (γ : LatticeQuot M) (q : ι → ℤ)
    (hq : (QuotientAddGroup.mk q : LatticeQuot M) = γ) :
    cosetTheta o A M u v k z γ =
      ∑' x : ι → ℤ, thetaSchwartz u v k z (dual o A q + primal o A x) := by
  obtain ⟨n, hn⟩ := repr_difference M γ q hq
  rw [cosetTheta, hn, map_add, dual_gram o A M hM, ← (Equiv.addLeft (-n)).tsum_eq]
  apply tsum_congr
  intro x
  simp [← add_assoc]

lemma cosetTheta_neg (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ))
    (u v : E) (k : ℕ) (z : ℍ) (γ : LatticeQuot M) :
    cosetTheta o A M u v k z (-γ) = (-1 : ℂ)^k * cosetTheta o A M u v k z γ := by
  have hout : (QuotientAddGroup.mk γ.out : LatticeQuot M) = γ := Quotient.out_eq _
  have hneg : (QuotientAddGroup.mk (-γ.out) : LatticeQuot M) = -γ := by
    rw [QuotientAddGroup.mk_neg, hout]
  rw [cosetTheta_at_repr o A M hM u v k z (-γ) (-γ.out) hneg, ← (Equiv.neg (ι → ℤ)).tsum_eq,
    cosetTheta, ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [Equiv.neg_apply, map_neg, ← neg_add, thetaSchwartz_apply, norm_neg]
  rw [← neg_one_mul (nullLinear u v (dual o A γ.out + primal o A i)), mul_pow, mul_assoc]

lemma thetaKernel_neg (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ)) (γ δ : LatticeQuot M) :
    conj (thetaKernel o A M γ δ) = thetaKernel o A M (-δ) γ := by
  have hout : (QuotientAddGroup.mk δ.out : LatticeQuot M) = δ := Quotient.out_eq _
  have hneg : (QuotientAddGroup.mk (-δ.out) : LatticeQuot M) = -δ := by
    rw [QuotientAddGroup.mk_neg, hout]
  obtain ⟨n, hn⟩ := repr_difference M (-δ) (-δ.out) hneg
  rw [thetaKernel, thetaKernel, hn, map_add, dual_gram o A M hM, thetaPhase_comm
      (dual o A (-δ.out) + primal o A n), thetaPhase_add_right, thetaPhase_dual_primal, mul_one,
    map_neg, thetaPhase, thetaPhase, inner_neg_right, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I, ofReal_neg]
  -- Complex conjugation reverses the sign of the exponent.
  ring

/-- The inversion of the lattice vector follows by Poisson summation,
homogeneous Gaussian Fourier transformation, and grouping the dual lattice
by cosets of the primal lattice. -/
theorem cosetTheta_S (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ)) (hdet : M.det ≠ 0)
    [Fintype (LatticeQuot M)] (u v : E) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : ℍ) (γ : LatticeQuot M), cosetTheta o A M u v k z γ =
      ((c : ℂ) * thetaFactor E k z) *
        transform (thetaKernel o A M) (cosetTheta o A M u v k (S • z)) γ := by
  obtain ⟨c, hc, hp⟩ := poisson_basis o A
  refine ⟨c, hc, fun z γ ↦ ?_⟩
  let f := thetaSchwartz u v k (S • z)
  have he : cosetTheta o A M u v k z γ = ((c : ℂ) * thetaFactor E k z) *
      ∑' n : ι → ℤ, f (dual o A n) * thetaPhase (dual o A γ.out) (dual o A n) := by
    have hh := hp (thetaSchwartz u v k z) (dual o A γ.out)
    change cosetTheta o A M u v k z γ = (c : ℂ) * ∑' n : ι → ℤ,
        (𝓕 (thetaSchwartz u v k z)) (dual o A n) *
          thetaPhase (dual o A γ.out) (dual o A n) at hh
    simp_rw [thetaFourier _ _ _ huv hnorm, mul_assoc, tsum_mul_left] at hh
    simpa [f, mul_assoc] using hh
  rw [he]
  congr 1
  have hs := (summable_dual o A f).of_norm_bounded (f := fun n ↦
    f (dual o A n) * thetaPhase (dual o A γ.out) (dual o A n))
    (fun n ↦ by simp)
  rw [tsum_cosets M.mulVecLin.range.toAddSubgroup _ hs, transform]
  apply sum_congr rfl fun δ _ ↦ ?_
  rw [← (matrixRangeEquiv M hdet).tsum_eq]
  rw [cosetTheta, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [matrixRangeEquiv_val, map_add, dual_gram o A M hM, thetaPhase_add_right,
    thetaPhase_dual_primal, mul_one, thetaKernel, f]
  rw [mul_comm]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Finset Matrix ModularGroup UpperHalfPlane
open scoped BigOperators FourierTransform InnerProductSpace SchwartzMap UpperHalfPlane

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

lemma norm_thetaSchwartz (u v : E) (k : ℕ) (z : ℍ) (x : E) :
    ‖thetaSchwartz u v k z x‖ = ‖nullLinear u v x‖ ^ k *
      Real.exp (-Real.pi * z.im * ‖x‖ ^ 2) := by
  rw [thetaSchwartz_apply, norm_mul, norm_pow, Complex.norm_exp]
  congr 2
  simp [pow_two, mul_re, mul_im]

lemma theta_T_term (u v x r : E) (k : ℕ) (z : ℍ) (m : ℤ)
    (hm : ‖x‖ ^ 2 = ‖r‖ ^ 2 + 2 * m) :
    thetaSchwartz u v k (T • z) x =
      cexp ((Real.pi : ℂ) * Complex.I * (‖r‖ : ℂ) ^ 2) * thetaSchwartz u v k z x := by
  have hz : ((T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    simpa using (coe_T_zpow_smul_eq z (n := 1))
  have ht : cexp ((Real.pi : ℂ) * Complex.I * (‖x‖ : ℂ)^2) =
      cexp ((Real.pi : ℂ) * Complex.I * (‖r‖ : ℂ)^2) := by
    rw [← ofReal_pow, hm, ofReal_add, ofReal_mul, ofReal_pow, mul_add, exp_add]
    have hp := Complex.exp_int_mul_two_pi_mul_I m
    have he : (Real.pi : ℂ) * Complex.I * ((↑(2 : ℝ) : ℂ) * (m : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [ofReal_intCast, he, hp, mul_one]
  rw [thetaSchwartz_apply, thetaSchwartz_apply, hz]
  rw [show (Real.pi : ℂ) * Complex.I * ((z : ℂ) + 1) * (‖x‖ : ℂ)^2 =
    (Real.pi : ℂ) * Complex.I * (z : ℂ) * (‖x‖ : ℂ)^2 +
      (Real.pi : ℂ) * Complex.I * (‖x‖ : ℂ)^2 by ring, exp_add, ht]
  ring

lemma cosetTheta_T (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (heven : ∀ x : ι → ℤ, ∃ m : ℤ, ‖primal o A x‖^2 = 2 * m)
    [Fintype (LatticeQuot M)] (u v : E) (k : ℕ) (z : ℍ) :
    energy (cosetTheta o A M u v k (T • z)) = energy (cosetTheta o A M u v k z) := by
  unfold energy
  refine sum_congr rfl fun γ _ ↦ ?_
  let r := dual o A γ.out
  have hh : cosetTheta o A M u v k (T • z) γ =
      cexp ((Real.pi : ℂ) * Complex.I * (‖r‖ : ℂ) ^ 2) * cosetTheta o A M u v k z γ := by
    unfold cosetTheta
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    obtain ⟨m, hm⟩ := heven x
    apply theta_T_term u v _ r k z (γ.out ⬝ᵥ x + m)
    rw [norm_add_sq_real, inner_dual_primal, hm]
    push_cast
    ring
  rw [hh, norm_mul]
  have hn : ‖cexp ((Real.pi : ℂ) * Complex.I * (‖r‖ : ℂ)^2)‖ = 1 := by
    simp [Complex.norm_exp, mul_re, mul_im, pow_two]
  rw [hn, one_mul]

lemma cosetTheta_energy_S (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ)) (hdet : M.det ≠ 0)
    [Fintype (LatticeQuot M)] (u v : E) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) (k : ℕ)
    (z : ℍ) : energy (cosetTheta o A M u v k (S • z)) =
      ‖(z : ℂ)‖ ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 + k)) *
        energy (cosetTheta o A M u v k z) := by
  obtain ⟨c, hc, hs⟩ := cosetTheta_S o A M hM hdet u v huv hnorm k
  have hcoe (w : ℍ) : ((S • w : ℍ) : ℂ) = -(w : ℂ)⁻¹ := by
    rw [modular_S_smul, coe_mk, inv_neg]
  have hss : S • (S • z) = z := by
    apply UpperHalfPlane.ext
    rw [hcoe, hcoe, inv_neg, inv_inv, neg_neg]
  have hn : ‖((S • z : ℍ) : ℂ)‖ = ‖(z : ℂ)‖⁻¹ := by rw [hcoe, norm_neg, norm_inv]
  have hp : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have hb : (c : ℂ) * thetaFactor E k z ≠ 0 := by
    apply mul_ne_zero (ofReal_ne_zero.mpr hc.ne')
    rw [← norm_ne_zero_iff, norm_thetaFactor]
    exact (Real.rpow_pos_of_pos hp _).ne'
  have hey := energy_of_reciprocal_transform (thetaKernel o A M) Neg.neg
      (thetaKernel_neg o A M hM) (cosetTheta o A M u v k z) (cosetTheta o A M u v k (S • z))
      ((c : ℂ) * thetaFactor E k (S • z)) ((c : ℂ) * thetaFactor E k z) ((-1 : ℂ)^k)
      hb (by simp) (cosetTheta_neg o A M hM u v k z)
      (fun γ ↦ by simpa only [hss] using hs (S • z) γ) (hs z)
  rw [hey]
  congr 1
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_thetaFactor, norm_thetaFactor, hn,
    mul_div_mul_left _ _ hc.ne', Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_neg,
    div_eq_mul_inv, ← Real.rpow_neg hp.le, neg_neg, ← Real.rpow_add hp]
  congr 1
  ring

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Filter Finset Set
open scoped Topology UpperHalfPlane

noncomputable section

lemma rpow_mul_exp_neg_bounded (s a : ℝ) (hs : 0 ≤ s) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 ≤ y → y ^ s * Real.exp (-a * y) ≤ B := by
  let n := ⌈s⌉₊
  refine ⟨max 1 ((n.factorial : ℝ) / a^n), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro y hy
  by_cases hy' : y ≤ 1
  · have h1 := Real.rpow_le_one hy hy' hs
    have h2 : Real.exp (-a * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le hy])
    calc y ^ s * Real.exp (-a * y) ≤ 1 * 1 := by gcongr
      _ ≤ _ := by simp
  · have hn : y ^ s ≤ y ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy') (Nat.le_ceil s)
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)).trans ?_
    trans (n.factorial : ℝ) / a ^ n
    · have hp := Real.pow_div_factorial_le_exp (x := a * y) (by positivity) n
      have h1 : (a * y)^n ≤ (n.factorial : ℝ) * Real.exp (a*y) := by
        simpa only [mul_comm (Real.exp _)] using (div_le_iff₀ (by positivity)).mp hp
      rw [le_div_iff₀ (by positivity), mul_right_comm, ← mul_pow]
      calc (y * a)^n * Real.exp (-a*y) ≤
          ((n.factorial : ℝ) * Real.exp (a*y)) * Real.exp (-a*y) := by
            rw [mul_comm y a]
            gcongr
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp [neg_mul]
    · exact le_max_right _ _

/-- A discrete translated lattice has a uniform gap between zero and its
nonzero norms. This needs no determinant or integral coordinates. -/
theorem positive_gap_of_cofinite {α : Type*} (r : α → ℝ)
    (ht : Tendsto r cofinite atTop) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < r i → ε ≤ r i := by
  classical
  have he : ∀ᶠ i in cofinite, 1 ≤ r i := ht (eventually_ge_atTop 1)
  have hf : {i | r i < 1}.Finite := by
    change {i | 1 ≤ r i} ∈ (cofinite : Filter α) at he
    simpa only [Set.compl_ofPred, not_le] using Filter.mem_cofinite.mp he
  let I := hf.toFinset.filter (fun i ↦ 0 < r i)
  by_cases hI : I.Nonempty
  · obtain ⟨j, hj, hmin⟩ := I.exists_min_image r hI
    have hj0 : 0 < r j := (mem_filter.mp hj).2
    have hj1 : r j < 1 := hf.mem_toFinset.mp (mem_filter.mp hj).1
    refine ⟨r j, hj0, fun i hi ↦ ?_⟩
    by_cases hri : r i < 1
    · exact hmin i (mem_filter.mpr ⟨hf.mem_toFinset.mpr hri, hi⟩)
    · exact hj1.le.trans (le_of_not_gt hri)
  · refine ⟨1, zero_lt_one, fun i hi ↦ ?_⟩
    by_contra! hh
    exact hI ⟨i, mem_filter.mpr ⟨hf.mem_toFinset.mpr hh, hi⟩⟩

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Filter Finset Matrix ModularGroup UpperHalfPlane
open scoped BigOperators InnerProductSpace UpperHalfPlane

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

lemma translated_norm_tendsto (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (r : E) :
    Tendsto (fun n : ι → ℤ ↦ ‖r + primal o A n‖) cofinite atTop := by
  let J := Submodule.span ℤ (Set.range o.toBasis)
  have : DiscreteTopology J :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range o.toBasis)))
  have hJ : Tendsto ((↑) : J → E) cofinite (cocompact E) :=
    J.toAddSubgroup.tendsto_coe_cofinite_of_discrete
      (isDiscrete_iff_discreteTopology.mpr (show DiscreteTopology J from ‹_›))
  have hA := A.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have hshift := (Homeomorph.addLeft r).isClosedEmbedding.tendsto_cocompact
  exact tendsto_norm_cocompact_atTop.comp
    (hshift.comp (hA.comp (hJ.comp o.latticeEquiv.injective.tendsto_cofinite)))

lemma cosetTheta_cusp (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (u v : E) {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) (γ : LatticeQuot M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, 1/2 ≤ z.im → z.im ^ s * ‖cosetTheta o A M u v k z γ‖ ≤ B := by
  let r := dual o A γ.out
  let x (n : ι → ℤ) := r + primal o A n
  obtain ⟨ε, hε, hgap⟩ := positive_gap_of_cofinite _ (translated_norm_tendsto o A r)
  let a := Real.pi * ε ^ 2 / 2
  have ha : 0 < a := by positivity
  obtain ⟨B, hB, hb⟩ := rpow_mul_exp_neg_bounded s a hs ha
  let τ : ℍ := ⟨Complex.I / 4, by norm_num [Complex.div_im]⟩
  have hτ : τ.im = 1 / 4 := by norm_num [τ, Complex.div_im]
  let f (n : ι → ℤ) := ‖thetaSchwartz u v k τ (x n)‖
  have hf : Summable f := summable_image o A (thetaSchwartz u v k τ) r
  refine ⟨B * ∑' n, f n, mul_nonneg hB (tsum_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  intro z hz
  have hterms (n : ι → ℤ) : z.im ^ s * ‖thetaSchwartz u v k z (x n)‖ ≤ B * f n := by
    by_cases hn : x n = 0
    · simp [f, hn, thetaSchwartz_apply, zero_pow hk.ne']
    have hεx : ε ≤ ‖x n‖ := hgap n (norm_pos_iff.mpr hn)
    have he : -Real.pi * z.im * ‖x n‖^2 ≤ -a * z.im + -Real.pi * τ.im * ‖x n‖^2 := by
      have h1 : a * z.im ≤ (Real.pi * ‖x n‖^2 / 2) * z.im := by
        unfold a
        gcongr
      have h2 : (Real.pi * ‖x n‖^2 / 2) * z.im ≤
          Real.pi * ‖x n‖^2 * (z.im - τ.im) := by
        rw [hτ]
        have h : z.im / 2 ≤ z.im - 1/4 := by linarith
        calc (Real.pi * ‖x n‖^2 / 2) * z.im = (Real.pi * ‖x n‖^2) * (z.im/2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      linarith [h1.trans h2]
    unfold f
    rw [norm_thetaSchwartz, norm_thetaSchwartz]
    calc z.im ^ s * (‖nullLinear u v (x n)‖ ^ k * Real.exp (-Real.pi * z.im * ‖x n‖ ^ 2)) ≤
        z.im ^ s * (‖nullLinear u v (x n)‖ ^ k *
          Real.exp (-a * z.im + -Real.pi * τ.im * ‖x n‖^2)) := by
          gcongr
      _ = (z.im ^ s * Real.exp (-a * z.im)) *
          (‖nullLinear u v (x n)‖ ^ k * Real.exp (-Real.pi * τ.im * ‖x n‖^2)) := by
          rw [Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb _ z.im_pos.le) (by positivity)
  have ht := summable_image o A (thetaSchwartz u v k z) r
  unfold cosetTheta
  calc z.im ^ s * ‖∑' n : ι → ℤ, thetaSchwartz u v k z (x n)‖ ≤
      z.im ^ s * ∑' n : ι → ℤ, ‖thetaSchwartz u v k z (x n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (by positivity)
    _ ≤ _ := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact (ht.mul_left _).tsum_le_tsum hterms (hf.mul_left _)

theorem cosetTheta_global (o : OrthonormalBasis ι ℝ E) (A : E ≃L[ℝ] E) (M : Matrix ι ι ℤ)
    (hM : ∀ i j, ⟪A (o i), A (o j)⟫_ℝ = (M i j : ℝ)) (hdet : M.det ≠ 0)
    (heven : ∀ x : ι → ℤ, ∃ m : ℤ, ‖primal o A x‖^2 = 2 * m)
    [Fintype (LatticeQuot M)] (u v : E) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖)
    {k : ℕ} (hk : 0 < k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ,
      z.im ^ ((Module.finrank ℝ E : ℝ) / 2 + k) *
        energy (cosetTheta o A M u v k z) ≤ B := by
  classical
  let κ : ℝ := ((Module.finrank ℝ E : ℝ) / 2 + k)
  have hκ : 0 ≤ κ := by positivity
  have h (γ : LatticeQuot M) := cosetTheta_cusp o A M u v hk (s := κ/2) (by positivity) γ
  choose b hb0 hb using h
  refine ⟨∑ γ, (b γ)^2, sum_nonneg (fun _ _ ↦ sq_nonneg _), fun z ↦ ?_⟩
  refine globalBound_of_weight (fun z ↦ energy (cosetTheta o A M u v k z)) κ _
    (cosetTheta_energy_S o A M hM hdet u v huv hnorm k)
    (cosetTheta_T o A M heven u v k) ?_ z
  intro w hw
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun γ _ ↦ ?_
  have he : w.im ^ κ = (w.im ^ (κ / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w.im_pos.le]
    norm_num
  rw [he, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hb γ w hw) _

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134
open Finset
open scoped BigOperators

noncomputable section

variable {d : ℕ} (Q : Form d)

lemma realValue_smul (t : ℝ) (x : Space d) : realValue Q (t • x) = t ^ 2 * realValue Q x := by
  unfold realValue
  simp only [PiLp.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

lemma realValue_realVector (v : Fin d → ℤ) :
    realValue Q (realVector v) = (integerValue Q v : ℝ) := by
  simp [realValue, realVector, integerValue]

lemma continuous_realValue : Continuous (realValue Q) := by
  unfold realValue
  exact continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).mul (PiLp.continuous_apply 2 _ j)))

lemma coercive_realValue (hQ : PositiveDefinite Q) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Space d, c * ‖x‖ ^ 2 ≤ realValue Q x := by
  have hunit : (Metric.sphere (0 : Space d) 1).Nonempty := by
    let b : Space d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    exact ⟨b, by simp [b]⟩
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : Space d) 1).exists_isMinOn hunit
    (continuous_realValue Q).continuousOn
  have hvn : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
  have hv' : v ≠ 0 := by intro h; simp [h] at hvn
  refine ⟨realValue Q v, hQ v hv', fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx, realValue]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hscaled : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space d) 1 := by
    simp [norm_smul, hnorm.ne']
  have h : realValue Q v ≤ realValue Q (‖x‖⁻¹ • x) := hmin hscaled
  rw [realValue_smul] at h
  calc realValue Q v * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * realValue Q x) * ‖x‖ ^ 2 := by gcongr
    _ = _ := by field_simp

lemma realVector_apply (v : Fin d → ℤ) (i : Fin d) : realVector v i = (v i : ℝ) := rfl

lemma finite_shell (hQ : PositiveDefinite Q) (hd : 0 < d)
    (C : Fin d → Finset ℕ) (n : ℕ) : Finite (Shell Q C n) := by
  obtain ⟨c, hc, hco⟩ := coercive_realValue Q hQ hd
  obtain ⟨M, hM⟩ := exists_int_gt (1 + (n : ℝ) / c)
  have hbound (v : Shell Q C n) (i : Fin d) :
      v.val i ∈ Set.Icc (-M) M := by
    have he := hco (realVector v.val)
    rw [realValue_realVector, v.property.1, Int.cast_natCast] at he
    have hn : ‖realVector v.val‖ ^ 2 ≤ (n : ℝ) / c :=
      (le_div_iff₀ hc).mpr (by simpa [mul_comm] using he)
    have hb : ‖realVector v.val‖ ≤ 1 + (n : ℝ) / c := by
      nlinarith [sq_nonneg (‖realVector v.val‖ - 1)]
    have hcoord := (PiLp.norm_apply_le (realVector v.val) i).trans hb
    rw [realVector_apply, Real.norm_eq_abs] at hcoord
    have hcoord' : |(v.val i : ℝ)| < (M : ℝ) := hcoord.trans_lt hM
    obtain ⟨l, r⟩ := abs_lt.mp hcoord'
    exact ⟨le_of_lt (by exact_mod_cast l), le_of_lt (by exact_mod_cast r)⟩
  exact Finite.of_injective
    (fun v : Shell Q C n ↦ fun i ↦ (⟨v.val i, hbound v i⟩ : Set.Icc (-M) M))
    (fun v w h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Matrix Finset
open scoped BigOperators InnerProductSpace MatrixOrder

noncomputable section

variable {d : ℕ} (Q : Form d)

def symGram : Matrix (Fin d) (Fin d) ℝ :=
  Q.map (Int.castRingHom ℝ) + (Q.map (Int.castRingHom ℝ))ᵀ

lemma symGram_apply (i j : Fin d) : symGram Q i j = (Q i j : ℝ) + Q j i := rfl

lemma gram_quad (x : Fin d → ℝ) :
    x ⬝ᵥ (symGram Q *ᵥ x) = 2 * realValue Q (WithLp.toLp 2 x) := by
  change (∑ i, x i * ∑ j, symGram Q i j * x j) =
    2 * ∑ i, ∑ j, (Q i j : ℝ) * x i * x j
  let F (i j : Fin d) : ℝ := (Q i j : ℝ) * x i * x j
  have he : (∑ i, x i * ∑ j, symGram Q i j * x j) =
      (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl fun j _ ↦ ?_
    rw [symGram_apply]
    dsimp [F]
    ring
  rw [he, sum_comm (f := fun i j ↦ F j i)]
  change (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F i j) = 2 * ∑ i, ∑ j, F i j
  ring

lemma symGram_posDef (hQ : PositiveDefinite Q) : (symGram Q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [symGram_apply, add_comm]
  · intro x hx
    simp only [star_trivial, gram_quad]
    exact mul_pos (by norm_num) (hQ _ (by simpa using hx))

/-- Choose Euclidean coordinates whose Gram matrix is the integral
symmetrization of the original quadratic form. -/
theorem exists_ellipsoid_equiv (hQ : PositiveDefinite Q) :
    ∃ U : Space d ≃L[ℝ] Space d,
      ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ := by
  let B := CFC.sqrt (symGram Q)
  have hn := (symGram_posDef Q hQ).posSemidef.nonneg
  have hB : Bᴴ * B = symGram Q := by
    rw [← star_eq_conjTranspose, (CFC.sqrt_nonneg (symGram Q)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hn
  let L : Space d →ₗ[ℝ] Space d := B.toEuclideanLin
  have he (x y : Space d) : ⟪L x, L y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← hB]
    congr 1
    change (B.toEuclideanLin.adjoint) (B.toEuclideanLin y) = (Bᴴ * B).toEuclideanLin y
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    simp [Matrix.mulVec_mulVec]
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hnz
    have h := he x x
    have hxzero : L x = 0 := hx
    rw [hxzero, inner_zero_left] at h
    have hy : 0 < realValue Q x := hQ x hnz
    have hz : ⟪x, (symGram Q).toEuclideanLin x⟫_ℝ = 2 * realValue Q x := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        gram_quad Q (WithLp.ofLp x)
    linarith
  exact ⟨(LinearEquiv.ofInjectiveEndo L hi).toContinuousLinearEquiv, he⟩

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Matrix Finset ContinuousLinearMap
open scoped BigOperators InnerProductSpace

noncomputable section

variable {d : ℕ}

def stdBasis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Space d) := EuclideanSpace.basisFun _ _

lemma stdLattice_eq_realVector (x : Fin d → ℤ) : stdLattice (stdBasis d) x = realVector x := by
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  funext i
  have h := inner_std_basis (stdBasis d) x i
  simpa [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, realVector] using h

def intGram (Q : Form d) : Matrix (Fin d) (Fin d) ℤ := Q + Qᵀ

lemma map_intGram (Q : Form d) : (intGram Q).map (Int.castRingHom ℝ) = symGram Q := by
  ext i j
  simp [intGram, symGram_apply]

lemma gram_eq_inner (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (i j : Fin d) : ⟪U (stdBasis d i), U (stdBasis d j)⟫_ℝ = (intGram Q i j : ℝ) := by
  rw [hU]
  simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, intGram, symGram_apply]

lemma metric_sq (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (x : Space d) : ‖U x‖^2 = 2 * realValue Q x := by
  rw [← real_inner_self_eq_norm_sq, hU]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using gram_quad Q (WithLp.ofLp x)

def scaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (hm : m ≠ 0) : E ≃L[ℝ] E where
  toFun := fun x ↦ m • x
  invFun := fun x ↦ m⁻¹ • x
  left_inv := fun x ↦ by simp [smul_smul, hm]
  right_inv := fun x ↦ by simp [smul_smul, hm]
  map_add' := smul_add _
  map_smul' := fun r x ↦ by change m • (r • x) = r • (m • x); rw [smul_comm]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def scaled (U : Space d ≃L[ℝ] Space d) (m : ℕ) (hm : 0 < m) : Space d ≃L[ℝ] Space d :=
  U.trans (scaleEquiv (m : ℝ) (by exact_mod_cast hm.ne'))

lemma scaled_apply (U : Space d ≃L[ℝ] Space d) (m : ℕ) (hm : 0 < m) (x : Space d) :
    scaled U m hm x = (m : ℝ) • U x := rfl

def scaledGram (Q : Form d) (m : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  ((m : ℤ)^2) • intGram Q

lemma scaled_gram_eq_inner (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (m : ℕ) (hm : 0 < m) (i j : Fin d) :
    ⟪scaled U m hm (stdBasis d i), scaled U m hm (stdBasis d j)⟫_ℝ =
      (scaledGram Q m i j : ℝ) := by
  simp only [scaled_apply, real_inner_smul_left, real_inner_smul_right, gram_eq_inner Q U hU,
    scaledGram, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ring

lemma scaledGram_det_ne_zero (Q : Form d) (hQ : PositiveDefinite Q) (m : ℕ) (hm : 0 < m) :
    (scaledGram Q m).det ≠ 0 := by
  have hh : (scaledGram Q m).map (Int.castRingHom ℝ) = ((m : ℝ)^2) • symGram Q := by
    ext i j
    change ((((m : ℤ)^2) * (Q i j + Q j i) : ℤ) : ℝ) =
      ((m : ℝ)^2) * ((Q i j : ℝ) + Q j i)
    push_cast
    rfl
  have hu : IsUnit ((scaledGram Q m).map (Int.castRingHom ℝ)) := by
    rw [hh]
    exact ((symGram_posDef Q hQ).smul (sq_pos_of_pos (by exact_mod_cast hm : 0 < (m : ℝ)))).isUnit
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  change ((Int.castRingHom ℝ).mapMatrix (scaledGram Q m)).det ≠ 0 at hdet
  rw [← RingHom.map_det] at hdet
  exact fun h ↦ hdet (by simp [h])

lemma scaled_even (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (m : ℕ) (hm : 0 < m) (x : Fin d → ℤ) :
    ∃ t : ℤ, ‖primal (stdBasis d) (scaled U m hm) x‖^2 = 2 * t := by
  refine ⟨(m : ℤ)^2 * integerValue Q x, ?_⟩
  rw [primal_apply, stdLattice_eq_realVector, scaled_apply, norm_smul, mul_pow,
    metric_sq Q U hU, realValue_realVector]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ring

lemma dual_scaled_repr (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (m : ℕ) (hm : 0 < m) (r : Fin d → ℤ) :
    dual (stdBasis d) (scaled U m hm) ((m : ℤ) • (intGram Q *ᵥ r)) = U (realVector r) := by
  have hh := dual_gram (stdBasis d) U (intGram Q) (gram_eq_inner Q U hU) r
  rw [dual_apply, primal_apply] at hh
  have hg : adjoint (U : Space d →L[ℝ] Space d) (U (stdLattice (stdBasis d) r)) =
      stdLattice (stdBasis d) (intGram Q *ᵥ r) := by
    rw [← hh]
    exact adjoint_inverse_apply U.symm _
  have ha : adjoint (scaled U m hm : Space d →L[ℝ] Space d) (U (stdLattice (stdBasis d) r)) =
      stdLattice (stdBasis d) ((m : ℤ) • (intGram Q *ᵥ r)) := by
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left, ContinuousLinearEquiv.coe_coe, scaled_apply,
      real_inner_smul_right]
    change ↑m * ⟪U (stdLattice (stdBasis d) r), (U : Space d →L[ℝ] Space d) y⟫_ℝ = _
    rw [← adjoint_inner_left (U : Space d →L[ℝ] Space d), hg, map_zsmul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, Int.cast_natCast]
  rw [dual_apply, ← ha, adjoint_inverse_apply, stdLattice_eq_realVector]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Finset
open scoped BigOperators

noncomputable section

variable {d : ℕ} (Q : Form d) (C : Fin d → Finset ℕ)

def modulus : ℕ := ∏ i, ∏ p ∈ C i, p

lemma modulus_pos (hc : ∀ i p, p ∈ C i → p.Prime) : 0 < modulus C := by
  exact prod_pos fun i _ ↦ prod_pos fun p hp ↦ (hc i p hp).pos

lemma dvd_modulus {i : Fin d} {p : ℕ} (hp : p ∈ C i) : p ∣ modulus C :=
  (dvd_prod_of_mem id hp).trans (dvd_prod_of_mem (fun j ↦ ∏ q ∈ C j, q) (mem_univ i))

private def point (L K : ℕ) (a : Fin d → Fin K) (i : Fin d) : ℤ :=
  (1 + modulus C * (L * K + (a i).val) : ℕ)

private lemma point_allowed (hc : ∀ i p, p ∈ C i → p.Prime)
    (L K : ℕ) (a : Fin d → Fin K) : ∀ i p, p ∈ C i → ¬ ((p : ℤ) ∣ point C L K a i) := by
  intro i p hp hbad
  have hm := Nat.dvd_mul_right_of_dvd (dvd_modulus C hp) (L*K+(a i).val)
  have hbad' : p ∣ 1 + modulus C * (L * K + (a i).val) := by
    unfold point at hbad
    exact_mod_cast hbad
  exact (hc i p hp).ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hm).mp (by rwa [add_comm])))

private lemma point_injective (hc : ∀ i p, p ∈ C i → p.Prime) (L K : ℕ) :
    Function.Injective (point C L K) := by
  intro a b hab
  funext i
  apply Fin.ext
  have he := congrFun hab i
  have h : 1 + modulus C * (L*K+(a i).val) = 1 + modulus C * (L*K+(b i).val) := by
    unfold point at he
    exact_mod_cast he
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (modulus_pos C hc)
    (Nat.add_left_cancel h))

private lemma point_lower (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (hco : ∀ x : Space d, c * ‖x‖^2 ≤ realValue Q x)
    (hm : 0 < modulus C) {L K : ℕ} (hL : (1 : ℝ) ≤ c * L ^ 2)
    (a : Fin d → Fin K) : (K ^ 2 : ℤ) ≤ integerValue Q (point C L K a) := by
  have hcoord := PiLp.norm_apply_le (realVector (point C L K a)) (⟨0, hd⟩ : Fin d)
  rw [realVector_apply] at hcoord
  have hnat : L*K ≤ 1 + modulus C * (L*K + (a ⟨0, hd⟩).val) :=
    (Nat.le_mul_of_pos_left _ hm).trans
      ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _))
  have hh : (L*K : ℝ) ≤ ‖realVector (point C L K a)‖ := by
    have hcast : (L*K : ℝ) ≤ (point C L K a ⟨0, hd⟩ : ℝ) := by
      unfold point
      exact_mod_cast hnat
    exact hcast.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hcoord))
  have hreal : (K : ℝ)^2 ≤ realValue Q (realVector (point C L K a)) := calc
    (K : ℝ)^2 ≤ (c * L ^ 2) * K ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hL
    _ = c * ((L : ℝ) * K)^2 := by ring
    _ ≤ c * ‖realVector (point C L K a)‖^2 := by gcongr
    _ ≤ _ := hco _
  rw [realValue_realVector] at hreal
  exact_mod_cast hreal

private lemma point_upper {L K : ℕ} (hK : 0 < K) (a : Fin d → Fin K) :
    integerValue Q (point C L K a) ≤
      ((1 + modulus C * (L+1) : ℕ)^2 * (∑ i, ∑ j, (Q i j).natAbs) : ℕ) * (K ^ 2 : ℤ) := by
  let R : ℤ := (1 + modulus C * (L+1) : ℕ) * (K : ℤ)
  have hR (i : Fin d) : |point C L K a i| ≤ R := by
    have h : 1 + modulus C * (L*K+(a i).val) ≤ (1+modulus C*(L+1))*K := by
      calc
        1 + modulus C * (L*K+(a i).val) ≤ K + modulus C * (L*K+K) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_left (a i).isLt.le _))
        _ = _ := by ring
    have eq : |point C L K a i| = point C L K a i := abs_of_nonneg (by unfold point; positivity)
    rw [eq]
    unfold R point
    exact_mod_cast h
  have hr : 0 ≤ R := by positivity
  have h : integerValue Q (point C L K a) ≤ (∑ i, ∑ j, |Q i j|) * R^2 := by
    unfold integerValue
    simp only [sum_mul]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    calc Q i j * point C L K a i * point C L K a j ≤
        |Q i j * point C L K a i * point C L K a j| := le_abs_self _
      _ = |Q i j| * |point C L K a i| * |point C L K a j| := by rw [abs_mul, abs_mul]
      _ ≤ |Q i j| * R * R := by gcongr <;> apply hR
      _ = _ := by ring
  convert h using 1
  unfold R
  push_cast
  ring

/-- Every large square-scale block contains at least `K^d` allowed points.
Only a single residue class is needed for this lower bound. -/
theorem block_mass_lower (hd : 0 < d) (hQ : PositiveDefinite Q)
    (hc : ∀ i p, p ∈ C i → p.Prime) : ∃ U : ℕ, ∀ {K : ℕ}, 0 < K →
      K ^ d ≤ ∑ n ∈ Icc (K^2) (U * K^2), Nat.card (Shell Q C n) := by
  classical
  obtain ⟨c, hcp, hco⟩ := coercive_realValue Q hQ hd
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / c + 1)
  have hL₁ : (1 : ℝ) ≤ L := by linarith [div_pos (by norm_num : (0 : ℝ) < 1) hcp]
  have hL₂ : (1 : ℝ) ≤ c * L := by
    have h : (1 : ℝ) / c ≤ L := by linarith
    nlinarith [(div_le_iff₀ hcp).mp h]
  have hL₃ : (1 : ℝ) ≤ c * L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL₁) (sub_nonneg.mpr hL₂)]
  let U := (1 + modulus C * (L+1)) ^ 2 * ∑ i, ∑ j, (Q i j).natAbs
  refine ⟨U, fun {K} hK ↦ ?_⟩
  let J := Icc (K^2) (U * K^2)
  have (n : J) : Finite (Shell Q C n.val) := finite_shell Q hQ hd C n.val
  let f (a : Fin d → Fin K) : Σ n : J, Shell Q C n.val := by
    let m := integerValue Q (point C L K a)
    have hl := point_lower Q C hd hcp hco (modulus_pos C hc) hL₃ a
    have hh := point_upper Q C (L := L) hK a
    have hm : 0 ≤ m := (by positivity : 0 ≤ (K ^ 2 : ℤ)).trans hl
    have hz : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
    have hmem : m.toNat ∈ J := by
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · have h : (K ^ 2 : ℤ) ≤ (m.toNat : ℤ) := by rw [hz]; exact hl
        exact_mod_cast h
      · have h : (m.toNat : ℤ) ≤ (U : ℤ) * K ^ 2 := by rw [hz]; exact hh
        exact_mod_cast h
    exact ⟨⟨m.toNat, hmem⟩, ⟨point C L K a, hz.symm, point_allowed C hc L K a⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply point_injective C hc L K
    simpa [f] using congrArg (fun q : Σ n : J, Shell Q C n.val ↦ q.2.val) hab
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hcard
  change K ^ d ≤ ∑ n ∈ J, Nat.card (Shell Q C n)
  rw [← sum_attach J (fun n ↦ Nat.card (Shell Q C n))]
  exact hcard

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134

noncomputable section

variable {ι : Type*} {m : ℕ}

def flattenResidue (a : ι → Fin m) (b : ι → ℤ) (i : ι) : ℤ := (a i).val + m * b i

lemma emod_flattenResidue (a : ι → Fin m) (b : ι → ℤ) (i : ι) :
    flattenResidue a b i % (m : ℤ) = (a i).val := by
  unfold flattenResidue
  rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a i).isLt)

def residueEquiv (hm : 0 < m) : ((ι → Fin m) × (ι → ℤ)) ≃ (ι → ℤ) := by
  refine Equiv.ofBijective (fun p ↦ flattenResidue p.1 p.2) ⟨?_, ?_⟩
  · intro a b he
    have h1 (i : ι) : a.1 i = b.1 i := by
      have h := congrArg (fun y : ι → ℤ ↦ y i % (m : ℤ)) he
      change flattenResidue a.1 a.2 i % m = flattenResidue b.1 b.2 i % m at h
      rw [emod_flattenResidue, emod_flattenResidue] at h
      exact Fin.ext (by exact_mod_cast h)
    refine Prod.ext (funext h1) (funext fun i ↦ ?_)
    have h := congrFun he i
    change (a.1 i).val + (m : ℤ) * a.2 i = (b.1 i).val + (m : ℤ) * b.2 i at h
    rw [h1] at h
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) (add_left_cancel h)
  · intro a
    have hp : 0 < (m : ℤ) := by exact_mod_cast hm
    have h0 (i : ι) : 0 ≤ a i % (m : ℤ) := Int.emod_nonneg _ hp.ne'
    have hb (i : ι) : (a i % (m : ℤ)).toNat < m := by
      have h := Int.emod_lt_of_pos (a i) hp
      rw [← Int.toNat_of_nonneg (h0 i)] at h
      exact_mod_cast h
    let r (i : ι) : Fin m := ⟨(a i % (m : ℤ)).toNat, hb i⟩
    refine ⟨(r, fun i ↦ a i / (m : ℤ)), funext fun i ↦ ?_⟩
    change ((a i % (m : ℤ)).toNat : ℤ) + (m : ℤ) * (a i / (m : ℤ)) = a i
    rw [Int.toNat_of_nonneg (h0 i), Int.emod_add_mul_ediv]

lemma residueEquiv_apply (hm : 0 < m) (a : ι → Fin m) (b : ι → ℤ) :
    residueEquiv hm (a,b) = flattenResidue a b := rfl

def allowed {d : ℕ} (C : Fin d → Finset ℕ) (x : Fin d → ℤ) : Prop :=
  ∀ i p, p ∈ C i → ¬ ((p : ℤ) ∣ x i)

lemma allowed_flattenResidue {d : ℕ} (C : Fin d → Finset ℕ)
    (a : Fin d → Fin (modulus C)) (b : Fin d → ℤ) :
    allowed C (flattenResidue a b) ↔ allowed C (fun i ↦ (a i).val) := by
  unfold allowed
  apply forall_congr' fun i ↦ forall_congr' fun p ↦ ?_
  by_cases hp : p ∈ C i
  · simp only [hp, true_implies, flattenResidue]
    have hd : (p : ℤ) ∣ (modulus C : ℤ) := by exact_mod_cast dvd_modulus C hp
    exact not_congr (Int.dvd_add_left (dvd_mul_of_dvd_left hd (b i)))
  · simp [hp]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Complex Matrix Finset UpperHalfPlane
open scoped BigOperators Classical InnerProductSpace UpperHalfPlane

noncomputable section

variable {d : ℕ}

def weightedTheta (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (u v : Space d) (k : ℕ) (z : ℍ) : ℂ :=
  ∑' x : Fin d → ℤ, if allowed C x then thetaSchwartz u v k z (U (realVector x)) else 0

lemma summable_weightedTheta (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (u v : Space d) (k : ℕ) (z : ℍ) :
    Summable fun x : Fin d → ℤ ↦ ‖if allowed C x then thetaSchwartz u v k z (U (realVector x)) else 0‖ := by
  classical
  have hs := summable_image (stdBasis d) U (thetaSchwartz u v k z) 0
  simp only [zero_add, primal_apply, stdLattice_eq_realVector] at hs
  exact hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by split_ifs <;> simp)

lemma realVector_flattenResidue {m : ℕ} (a : Fin d → Fin m) (b : Fin d → ℤ) :
    realVector (flattenResidue a b) = realVector (fun i ↦ (a i).val) + (m : ℝ) • realVector b := by
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  funext i
  change (flattenResidue a b i : ℝ) = ((a i).val : ℝ) + (m : ℝ) * (b i : ℝ)
  unfold flattenResidue
  push_cast
  rfl

lemma weightedTheta_cosets (Q : Form d) (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (hm : 0 < modulus C) (u v : Space d) (k : ℕ) (z : ℍ) :
    weightedTheta C U u v k z = ∑ a : Fin d → Fin (modulus C),
      if allowed C (fun i ↦ (a i).val) then
        cosetTheta (stdBasis d) (scaled U (modulus C) hm) (scaledGram Q (modulus C))
          u v k z (QuotientAddGroup.mk ((modulus C : ℤ) • (intGram Q *ᵥ fun i ↦ (a i).val)))
      else 0 := by
  classical
  let f (x : Fin d → ℤ) := if allowed C x then thetaSchwartz u v k z (U (realVector x)) else 0
  have hs : Summable f := (summable_weightedTheta C U u v k z).of_norm
  let e : ((Fin d → Fin (modulus C)) × (Fin d → ℤ)) ≃ (Fin d → ℤ) := residueEquiv hm
  change ∑' x, f x = _
  rw [← e.tsum_eq]
  change ∑' p : (Fin d → Fin (modulus C)) × (Fin d → ℤ), (f ∘ e) p = _
  rw [(e.summable_iff.mpr hs).tsum_prod, tsum_fintype]
  apply sum_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, e, residueEquiv_apply, f, allowed_flattenResidue]
  split_ifs with ha
  · rw [cosetTheta_at_repr _ _ _ (scaled_gram_eq_inner Q U hU (modulus C) hm)
      u v k z _ _ rfl]
    apply tsum_congr
    intro b
    rw [realVector_flattenResidue, map_add, map_smul, dual_scaled_repr Q U hU, primal_apply,
      scaled_apply, stdLattice_eq_realVector]
  · simp

theorem weightedTheta_global (Q : Form d) (hQ : PositiveDefinite Q) (C : Fin d → Finset ℕ)
    (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (hm : 0 < modulus C) (u v : Space d) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖)
    {k : ℕ} (hk : 0 < k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ,
      z.im ^ (((d : ℝ)/2 + k)/2) * ‖weightedTheta C U u v k z‖ ≤ B := by
  classical
  let m := modulus C
  let M := scaledGram Q m
  have hdet := scaledGram_det_ne_zero Q hQ m hm
  have : Finite (LatticeQuot M) := finite_quotient_matrix_range M hdet
  let : Fintype (LatticeQuot M) := Fintype.ofFinite _
  obtain ⟨D, hD, hd⟩ := cosetTheta_global (stdBasis d) (scaled U m hm) M
    (scaled_gram_eq_inner Q U hU m hm) hdet (scaled_even Q U hU m hm) u v huv hnorm hk
  let κ : ℝ := ((d : ℝ)/2 + k)
  refine ⟨(Fintype.card (Fin d → Fin m) : ℝ) * Real.sqrt D, by positivity, fun z ↦ ?_⟩
  have habs (γ : LatticeQuot M) : z.im ^ (κ/2) *
      ‖cosetTheta (stdBasis d) (scaled U m hm) M u v k z γ‖ ≤ Real.sqrt D := by
    have h1 := hd z
    rw [finrank_euclideanSpace_fin] at h1
    change z.im ^ κ * energy (cosetTheta (stdBasis d) (scaled U m hm) M u v k z) ≤ D at h1
    have hh := single_le_sum (f := fun δ : LatticeQuot M ↦
      ‖cosetTheta (stdBasis d) (scaled U m hm) M u v k z δ‖ ^ 2)
      (fun δ _ ↦ sq_nonneg _) (mem_univ γ)
    have he : z.im ^ κ = (z.im ^ (κ / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul z.im_pos.le]
      norm_num
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← he]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans h1
  rw [weightedTheta_cosets Q C U hU hm]
  change z.im ^ (κ / 2) * ‖∑ a : Fin d → Fin m, _‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [mul_sum]
  trans ∑ _ : Fin d → Fin m, Real.sqrt D
  · refine sum_le_sum fun a _ ↦ ?_
    split_ifs
    · apply habs
    · simp
  · simp

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Complex Finset UpperHalfPlane
open scoped BigOperators Classical InnerProductSpace UpperHalfPlane

noncomputable section

variable {d : ℕ}

def horizontal (y : ℝ) (hy : 0 < y) (t : ℝ) : ℍ := ⟨(t : ℂ) + Complex.I * (y : ℂ), by
  simpa [mul_im] using hy⟩

@[simp] lemma horizontal_im (y : ℝ) (hy : 0 < y) (t : ℝ) : (horizontal y hy t).im = y := by
  simp [horizontal, mul_im]

def shellCoeffWeight (Q : Form d) (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (u v : Space d) (k : ℕ) (y : ℝ) (x : Fin d → ℤ) : ℂ :=
  if allowed C x then
    nullLinear u v (U (realVector x)) ^ k *
      (Real.exp (-2 * Real.pi * y * (integerValue Q x : ℝ)) : ℂ)
  else 0

lemma shellCoeffWeight_term (Q : Form d) (C : Fin d → Finset ℕ)
    (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (u v : Space d) (k : ℕ) (y : ℝ) (hy : 0 < y) (t : ℝ) (x : Fin d → ℤ) :
    (if allowed C x then thetaSchwartz u v k (horizontal y hy t) (U (realVector x)) else 0) =
      shellCoeffWeight Q C U u v k y x * charFrequency (integerValue Q x) t := by
  by_cases h : allowed C x
  · simp only [h, if_true, thetaSchwartz_apply, shellCoeffWeight, horizontal,
      charFrequency, Complex.ofReal_exp]
    rw [mul_assoc ((nullLinear u v (U (realVector x)))^k), ← Complex.exp_add,
      ← ofReal_pow, metric_sq Q U hU,
      realValue_realVector]
    congr 2
    push_cast
    ring_nf
    simp [I_sq, sub_eq_add_neg]
  · simp [shellCoeffWeight, h]

lemma shellCoeffWeight_summable (Q : Form d) (C : Fin d → Finset ℕ)
    (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (u v : Space d) (k : ℕ) (y : ℝ) (hy : 0 < y) :
    Summable fun x ↦ ‖shellCoeffWeight Q C U u v k y x‖ := by
  have h := summable_weightedTheta C U u v k (horizontal y hy 0)
  simpa only [shellCoeffWeight_term Q C U hU, norm_mul, norm_charFrequency, mul_one] using h

def normalized (U : Space d ≃L[ℝ] Space d) (n : ℕ) (x : Fin d → ℤ) : Space d :=
  (Real.sqrt (2 * (n : ℝ)))⁻¹ • U (realVector x)

lemma norm_normalized (Q : Form d) (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (x : Shell Q C n) : ‖normalized U n x.val‖ = 1 := by
  have h := metric_sq Q U hU (realVector x.val)
  rw [realValue_realVector, x.property.1, Int.cast_natCast] at h
  have hnorm : ‖U (realVector x.val)‖ = Real.sqrt (2 * n) := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hs : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), hnorm,
    inv_mul_cancel₀ hs.ne']

def shellMoment (Q : Form d) (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (u v : Space d) (k n : ℕ) : ℂ :=
  ∑ᶠ x : Shell Q C n, nullLinear u v (normalized U n x.val) ^ k

theorem shellCoeffOn (Q : Form d) (C : Fin d → Finset ℕ) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (u v : Space d) (k : ℕ) (y : ℝ) (hy : 0 < y) {n : ℕ} (hn : 0 < n)
    [Finite (Shell Q C n)] :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
        (fun t ↦ weightedTheta C U u v k (horizontal y hy t)) n =
      ((Real.sqrt (2 * (n : ℝ)) : ℂ)^k * (Real.exp (-2*Real.pi*y*(n : ℝ)) : ℂ)) *
        shellMoment Q C U u v k n := by
  classical
  have hfun : (fun t ↦ weightedTheta C U u v k (horizontal y hy t)) =
      fun t ↦ ∑' x : Fin d → ℤ, shellCoeffWeight Q C U u v k y x * charFrequency (integerValue Q x) t := by
    funext t
    exact tsum_congr (shellCoeffWeight_term Q C U hU u v k y hy t)
  rw [hfun, fourierCoeff_family _ _ (shellCoeffWeight_summable Q C U hU u v k y hy)]
  let : Fintype (Shell Q C n) := Fintype.ofFinite _
  let g (x : Fin d → ℤ) := nullLinear u v (U (realVector x)) ^ k *
    (Real.exp (-2 * Real.pi * y * (integerValue Q x : ℝ)) : ℂ)
  have hsum : (∑' x : Fin d → ℤ, if integerValue Q x = (n : ℤ) then
      shellCoeffWeight Q C U u v k y x else 0) = ∑' x : Shell Q C n, g x.val := by
    let S : Set (Fin d → ℤ) := {x | integerValue Q x = (n : ℤ) ∧ allowed C x}
    change _ = ∑' x : S, g x.val
    rw [_root_.tsum_subtype S g]
    apply tsum_congr
    intro x
    by_cases h : integerValue Q x = (n : ℤ) <;> by_cases h' : allowed C x <;>
      simp [shellCoeffWeight, Set.indicator_apply, g, S, h, h']
  rw [hsum, tsum_fintype, shellMoment, finsum_eq_sum_of_fintype, mul_sum]
  apply sum_congr rfl fun x _ ↦ ?_
  have hs : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  simp only [g, x.property.1, Int.cast_natCast, normalized, map_smul, Complex.real_smul, ofReal_inv, mul_pow]
  generalize he : (Real.sqrt (2 * (n : ℝ)) : ℂ) = r
  have hr : r ≠ 0 := he ▸ Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [inv_pow]
  field_simp [pow_ne_zero k hr] <;> ring

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 MeasureTheory MeasureTheory.Measure Metric Set Filter
open scoped ENNReal InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Radial integration on the solid unit ball gives exactly the
normalized spherical measure. -/
theorem normalized_ball_radial (f : E → ℝ) :
    (∫ x in closedBall (0 : E) 1, f (‖x‖⁻¹ • x)) / volume.real (closedBall (0 : E) 1) =
      (∫ s : UnitSphere E, f s.val ∂(volume : Measure E).toSphere) /
        (volume : Measure E).toSphere.real univ := by
  let W := UnitSphere E
  let B := closedBall (0 : E) 1
  let I := Ioi (0 : ℝ)
  let p := homeomorphUnitSphereProd E
  let ν := volumeIoiPow (Module.finrank ℝ E - 1)
  let J : Set I := Iic ⟨1, mem_Ioi.mpr one_pos⟩
  let Z : Set (W × I) := univ ×ˢ J
  let σ := (volume : Measure E).toSphere
  have hset : p ⁻¹' Z = Subtype.val ⁻¹' B := by
    ext x
    change (p x ∈ Z) ↔ (x.val ∈ B)
    simp only [Z, mem_prod, mem_univ, true_and, J, mem_Iic, B, mem_closedBall_zero_iff]
    change (↑((p x).2) : ℝ) ≤ 1 ↔ ‖x.val‖ ≤ 1
    rw [show (↑((p x).2) : ℝ) = ‖x.val‖ by simp [p]]
  have hball (g : E → ℝ) :
      (∫ x in B, g (‖x‖⁻¹ • x)) = (∫ s : W, g s.val ∂σ) * ν.real J := by
    let F (z : W × I) := g z.1.val * (1 : ℝ)
    have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hp' : Measure.map p (Measure.comap Subtype.val volume) = σ.prod ν := hp.map_eq
    have h0 : (∫ z in Z, F z ∂σ.prod ν) =
        ∫ x in p ⁻¹' Z, F (p x) ∂Measure.comap Subtype.val volume := by
      rw [← hp']
      exact p.measurableEmbedding.setIntegral_map F Z
    have hF (x : ({0}ᶜ : Set E)) : F (p x) = g (‖x.val‖⁻¹ • x.val) := by
      simp [F, p, homeomorphUnitSphereProd_apply_fst_coe]
    rw [hset] at h0
    simp_rw [hF] at h0
    have hem := MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl
    have hcoe := hem.setIntegral_map (μ := Measure.comap Subtype.val volume) (fun x ↦ g (‖x‖⁻¹ • x)) B
    rw [map_comap_subtype_coe (measurableSet_singleton (0 : E)).compl,
      restrict_compl_singleton] at hcoe
    rw [hcoe, ← h0]
    change (∫ z in univ ×ˢ J, g z.1.val * (1 : ℝ) ∂σ.prod ν) = _
    rw [setIntegral_prod_mul (fun s : W ↦ g s.val) (fun _ : I ↦ (1 : ℝ)), restrict_univ, setIntegral_const, smul_eq_mul, mul_one]
  have hnorm : volume.real B = σ.real univ * ν.real J := by
    have h := hball (fun _ ↦ 1)
    change (∫ x in B, (1 : ℝ)) = (∫ s : W, (1 : ℝ) ∂σ) * ν.real J at h
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
    simpa [setIntegral_const, smul_eq_mul] using h
  have hpos : 0 < volume.real B := by
    apply ENNReal.toReal_pos (?_) (measure_closedBall_lt_top.ne)
    have hO := (isOpen_ball (x := (0 : E)) (ε := 1)).measure_ne_zero
      (μ := (volume : Measure E)) (nonempty_ball.mpr one_pos)
    intro h
    exact hO (measure_mono_null ball_subset_closedBall h)
  have hν : ν.real J ≠ 0 := fun h ↦ by simp [hnorm, h] at hpos
  rw [hball, hnorm, mul_div_mul_right _ _ hν]

variable {d : ℕ}

def unitMetric (U : Space d ≃L[ℝ] Space d) : Space d ≃L[ℝ] Space d :=
    U.trans (scaleEquiv (Real.sqrt 2)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))))

lemma unitMetric_apply (U : Space d ≃L[ℝ] Space d) (x : Space d) :
    unitMetric U x = (Real.sqrt 2)⁻¹ • U x := rfl

lemma unitMetric_sq (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (x : Space d) : ‖unitMetric U x‖^2 = realValue Q x := by
  rw [unitMetric_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, Real.sq_sqrt (by norm_num), metric_sq Q U hU]
  ring

lemma unitMetric_shell (U : Space d ≃L[ℝ] Space d) (n : ℕ) (x : Fin d → ℤ) :
    unitMetric U ((Real.sqrt n)⁻¹ • realVector x) = normalized U n x := by
  rw [map_smul, unitMetric_apply, normalized, smul_smul,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_inv_rev]

theorem angularMean_eq_sphere [Nontrivial (Space d)]
    (Q : Form d) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (f : Space d → ℝ) :
    angularMean Q f =
      (∫ s : UnitSphere (Space d), f ((unitMetric U).symm s.val)
        ∂(volume : Measure (Space d)).toSphere) /
        (volume : Measure (Space d)).toSphere.real univ := by
  let T := unitMetric U
  let μ : Measure (Space d) := volume
  let ν := μ.map T.toLinearEquiv
  let _ : IsAddHaarMeasure ν := MapLinearEquiv.isAddHaarMeasure μ T.toLinearEquiv
  let c := addHaarScalarFactor ν μ
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  have hn : ν = (c : ℝ≥0∞) • μ := isAddLeftInvariant_eq_smul ν μ
  let B := closedBall (0 : Space d) 1
  have hB : {x | realValue Q x ≤ 1} = T ⁻¹' B := by
    ext x
    change realValue Q x ≤ 1 ↔ T x ∈ B
    rw [← unitMetric_sq Q U hU x]
    change ‖T x‖^2 ≤ 1 ↔ T x ∈ B
    rw [mem_closedBall_zero_iff]
    constructor <;> intro h <;> nlinarith [norm_nonneg (T x)]
  let g (x : Space d) := f (T.symm (‖x‖⁻¹ • x))
  have hfunc (x : Space d) :
      g (T x) = f ((Real.sqrt (realValue Q x))⁻¹ • x) := by
    rw [show realValue Q x = ‖T x‖^2 from (unitMetric_sq Q U hU x).symm,
      Real.sqrt_sq (norm_nonneg _)]
    simp [g]
  refine Eq.trans ?_ (normalized_ball_radial (E := Space d) (fun x ↦ f (T.symm x)))
  unfold angularMean
  rw [hB]
  simp_rw [← hfunc]
  have hmap := T.toHomeomorph.measurableEmbedding.setIntegral_map g B (μ := μ)
  change (∫ x in B, g x ∂ν) = ∫ x in T ⁻¹' B, g (T x) ∂μ at hmap
  rw [← hmap]
  have hvol : μ (T ⁻¹' B) = ν B :=
    (T.toHomeomorph.measurableEmbedding.map_apply (μ := μ) B).symm
  rw [hvol, hn, Measure.restrict_smul, integral_smul_measure, Measure.smul_apply]
  change ((c : ℝ≥0∞).toReal • (∫ x in B, g x ∂μ)) / ((c : ℝ≥0∞) * μ B).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, smul_eq_mul]
  change (c : ℝ) * (∫ x in B, g x ∂μ) / ((c : ℝ) * (μ B).toReal) =
    (∫ x in B, g x ∂μ) / (μ B).toReal
  rw [mul_div_mul_left _ _ (by exact_mod_cast hc.ne')]

end
end EllipsoidShell

end

section

namespace EllipsoidShell

open Finset MvPolynomial
open scoped BigOperators Polynomial

noncomputable section

def normPolynomial (d : ℕ) : MvPolynomial (Fin d) ℂ := ∑ i, X i ^ 2

lemma eval_normPolynomial (d : ℕ) (x : Fin d → ℂ) :
    eval x (normPolynomial d) = ∑ i, x i ^ 2 := by simp [normPolynomial]

lemma normPolynomial_ne_zero {d : ℕ} (hd : 0 < d) : normPolynomial d ≠ 0 := by
  intro h
  have h' := congrArg (eval fun _ : Fin d ↦ (1 : ℂ)) h
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply hd'
  simpa [eval_normPolynomial] using h'

lemma finSuccEquiv_normPolynomial (d : ℕ) :
    finSuccEquiv ℂ d (normPolynomial (d+1)) = Polynomial.X ^ 2 + Polynomial.C (normPolynomial d) := by
  unfold normPolynomial
  rw [Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

lemma eval₂_finSucc (d : ℕ) (P : MvPolynomial (Fin (d+1)) ℂ) (z : ℂ) (x : Fin d → ℂ) :
    (finSuccEquiv ℂ d P).eval₂ (eval x) z = eval (Fin.cons z x) P := by
  have h := eval_polynomial_eval_finSuccEquiv (x := x) P (C z)
  rw [← Polynomial.eval₂_at_apply, MvPolynomial.eval_C] at h
  have h' : (fun i ↦ Fin.cases z x i) = Fin.cons z x := by
    funext i
    exact Fin.cases (by simp) (fun j ↦ by simp) i
  rwa [h'] at h

/-- For at least two variables, the complex isotropic cone of the sum of
squares has precisely the expected principal vanishing ideal. The proof
uses monic division in one variable and its two distinct roots. -/
theorem normPolynomial_dvd_of_null {d : ℕ} (hd : 0 < d)
    (P : MvPolynomial (Fin (d+1)) ℂ)
    (hnull : ∀ x : Fin (d+1) → ℂ, (∑ i, x i ^ 2) = 0 → eval x P = 0) :
    normPolynomial (d+1) ∣ P := by
  let F := finSuccEquiv ℂ d
  let D : Polynomial (MvPolynomial (Fin d) ℂ) := Polynomial.X^2 + Polynomial.C (normPolynomial d)
  have hD : D.Monic := Polynomial.monic_X_pow_add_C (normPolynomial d) (by omega)
  have hDdeg : D.natDegree = 2 := by
    simp only [D]
    rw [Polynomial.natDegree_X_pow_add_C]
  let R := F P %ₘ D
  let T := F P /ₘ D
  have hdiv : R + D * T = F P := Polynomial.modByMonic_add_div _ _
  have hD1 : D ≠ 1 := fun h ↦ by simp [h] at hDdeg
  have hdeg : R.natDegree < 2 := hDdeg ▸ Polynomial.natDegree_modByMonic_lt (F P) hD hD1
  have hR : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' hdeg]
    simp [Finset.sum_range_succ]
  have root_zero (x : Fin d → ℂ) (z : ℂ) (hz : z^2 = -eval x (normPolynomial d)) :
      eval x (R.coeff 0) + eval x (R.coeff 1) * z = 0 := by
    have hn : (∑ i : Fin (d+1), (Fin.cons (α := fun _ ↦ ℂ) z x i)^2) = 0 := by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ, ← eval_normPolynomial, hz, neg_add_cancel]
    have he : (F P).eval₂ (eval x) z = 0 := (eval₂_finSucc d P z x).trans (hnull _ hn)
    rw [← hdiv, hR, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at he
    have hDz : D.eval₂ (eval x) z = 0 := by simp [D, hz]
    rwa [hDz, zero_mul, add_zero] at he
  have vanish (x : Fin d → ℂ) (hx : eval x (normPolynomial d) ≠ 0) :
      eval x (R.coeff 0) = 0 ∧ eval x (R.coeff 1) = 0 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-eval x (normPolynomial d)) (n := 2) (by omega)
    have hz0 : z ≠ 0 := fun h ↦ by simp [h, hx] at hz
    have hp := root_zero x z hz
    have hm := root_zero x (-z) (by simpa using hz)
    have h0 : eval x (R.coeff 0) = 0 := by linear_combination (hp + hm) / 2
    have h1 : eval x (R.coeff 1) * z = 0 := by simpa [h0] using hp
    exact ⟨h0, (mul_eq_zero.mp h1).resolve_right hz0⟩
  have hz (j : ℕ) (hi : j = 0 ∨ j = 1) : R.coeff j = 0 := by
    have hprod : normPolynomial d * R.coeff j = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hx : eval x (normPolynomial d) = 0
      · rw [hx, zero_mul]
      · rcases hi with rfl | rfl
        · rw [(vanish x hx).1, mul_zero]
        · rw [(vanish x hx).2, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left (normPolynomial_ne_zero hd)
  have hR0 : R = 0 := by rw [hR, hz 0 (Or.inl rfl), hz 1 (Or.inr rfl)]; simp
  refine ⟨F.symm T, F.injective ?_⟩
  rw [map_mul, AlgEquiv.apply_symm_apply, ← hdiv, hR0, zero_add]
  rw [show F (normPolynomial (d+1)) = D from finSuccEquiv_normPolynomial d]

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open Complex Finset MvPolynomial
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

def linearPoly {d : ℕ} (a : Fin d → ℂ) : Poly d := ∑ i, C (a i) * X i

def wordPoly {d k : ℕ} (w : Fin k → Fin d) : Poly d := ∏ i, X (w i)

lemma degree_wordPoly {d k : ℕ} (w : Fin k → Fin d) : (wordPoly w).totalDegree ≤ k := by
  unfold wordPoly
  exact (totalDegree_finsetProd _ _).trans (by simp)

lemma wordPoly_map {d k : ℕ} (w : Fin k → Fin d) :
    MvPolynomial.map (starRingEnd ℂ) (wordPoly w) = wordPoly w := by
  simp [wordPoly]

lemma monomial_word {d : ℕ} (a : Fin d →₀ ℕ) :
    ∃ j : ℕ, j = (a.sum fun _ n ↦ n) ∧
      ∃ w : Fin j → Fin d, wordPoly w = monomial a (1 : ℂ) := by
  let l := a.toMultiset.toList
  have hlen : l.length = a.sum fun _ n ↦ n := by simp [l, Finsupp.card_toMultiset, Function.id_def]
  let w (i : Fin l.length) := l.get i
  have hp : wordPoly w = monomial a (1 : ℂ) := by
    rw [wordPoly, ← List.prod_ofFn]
    have he : List.ofFn (fun i ↦ (X (w i) : Poly d)) = l.map X := by
      change List.ofFn (X ∘ w) = l.map X
      rw [← List.map_ofFn, show List.ofFn w = l from List.ofFn_get l]
    rw [he, monomial_eq, map_one, one_mul]
    change (l.map (fun i ↦ (X i : Poly d))).prod = a.prod fun i n ↦ X i ^ n
    rw [show (l.map (fun i ↦ (X i : Poly d))).prod = (a.toMultiset.map X).prod by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]]
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    exact Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  exact ⟨l.length, hlen, w, hp⟩

lemma linear_zero_of_words {d k : ℕ} (L : Poly d →ₗ[ℂ] ℂ)
    (hw : ∀ j < k, ∀ w : Fin j → Fin d, L (wordPoly w) = 0)
    (P : Poly d) (hP : P.totalDegree < k) : L P = 0 := by
  rw [P.as_sum, map_sum]
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨j, hj, w, hw'⟩ := monomial_word s
  have hsk : (s.sum fun _ n ↦ n) < k := (le_totalDegree hs).trans_lt hP
  have hm : monomial s (coeff s P) = (coeff s P) • monomial s 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, ← hw', map_smul, hw j (hj ▸ hsk) w, smul_zero]

def functionalPolynomial {d : ℕ} (L : Poly d →ₗ[ℂ] ℂ) (k : ℕ) : Poly d :=
  ∑ w : Fin k → Fin d, L (wordPoly w) • wordPoly w

lemma eval_functionalPolynomial {d : ℕ} (L : Poly d →ₗ[ℂ] ℂ) (k : ℕ) (a : Fin d → ℂ) :
    eval a (functionalPolynomial L k) = L ((linearPoly a)^k) := by
  unfold functionalPolynomial linearPoly
  calc eval a (∑ w : Fin k → Fin d, L (wordPoly w) • wordPoly w) =
      L (∑ w : Fin k → Fin d, ∏ i : Fin k, C (a (w i)) * X (w i)) := by
        simp only [map_sum, wordPoly, smul_eq_C_mul, map_mul, eval_C, map_prod, eval_X,
          Finset.prod_mul_distrib]
        simp only [← map_prod, ← smul_eq_C_mul, map_smul, smul_eq_mul]
        apply sum_congr rfl fun w _ ↦ mul_comm _ _
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin d) ↦ C (a i) * X i)]
      simp

lemma degree_functionalPolynomial {d : ℕ} (L : Poly d →ₗ[ℂ] ℂ) (k : ℕ) :
    (functionalPolynomial L k).totalDegree ≤ k := by
  apply (totalDegree_finsetSum _ _).trans
  refine Finset.sup_le fun w _ ↦ ?_
  rw [smul_eq_C_mul]
  exact (totalDegree_mul _ _).trans (by simpa using degree_wordPoly w)

lemma degree_normPolynomial {d : ℕ} (hd : 0 < d) : (normPolynomial d).totalDegree = 2 := by
  have h : (normPolynomial d).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X ℂ i).pow 2
  exact h.totalDegree (normPolynomial_ne_zero hd)

lemma map_normPolynomial {d : ℕ} :
    MvPolynomial.map (starRingEnd ℂ) (normPolynomial d) = normPolynomial d := by
  simp [normPolynomial]

lemma degree_map_conj_le {d : ℕ} (P : Poly d) :
    (MvPolynomial.map (starRingEnd ℂ) P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

/-- Sphere polynomial restrictions are spanned by the constant and the
positive powers of null linear forms. The induction uses the pairing
of ordered monomials with their conjugate coefficients. -/
theorem vanish_of_null_tests {d : ℕ} (hd : 2 ≤ d) (L : Poly d →ₗ[ℂ] ℂ)
    (h1 : L 1 = 0)
    (hrel : ∀ P, L ((normPolynomial d - 1) * P) = 0)
    (hnull : ∀ (k : ℕ), 0 < k → ∀ a : Fin d → ℂ, (∑ i, a i ^ 2) = 0 →
      L ((linearPoly a)^k) = 0) : ∀ P, L P = 0 := by
  suffices hw : ∀ k, ∀ w : Fin k → Fin d, L (wordPoly w) = 0 by
    intro P
    exact linear_zero_of_words L (fun j _ ↦ hw j) P (Nat.lt_succ_self _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simpa [wordPoly] using h1
    let P := functionalPolynomial L k
    have hv : ∀ a : Fin d → ℂ, (∑ i, a i ^ 2) = 0 → eval a P = 0 := by
      intro a ha
      rw [show P = functionalPolynomial L k from rfl, eval_functionalPolynomial]
      exact hnull k (Nat.pos_of_ne_zero hk) a ha
    have hdiv : normPolynomial d ∣ P := by
      cases d with
      | zero => omega
      | succ d => exact normPolynomial_dvd_of_null (by omega) P hv
    obtain ⟨R, hR⟩ := hdiv
    have hRP : L (MvPolynomial.map (starRingEnd ℂ) P) = 0 := by
      by_cases hr : R = 0
      · simp [hR, hr]
      have hdeg : 2 + R.totalDegree ≤ k := by
        have h := degree_functionalPolynomial L k
        change P.totalDegree ≤ k at h
        rwa [hR, totalDegree_mul_of_isDomain (normPolynomial_ne_zero (by omega)) hr,
          degree_normPolynomial (by omega)] at h
      let S := MvPolynomial.map (starRingEnd ℂ) R
      have hS : L S = 0 := linear_zero_of_words L ih S
        ((degree_map_conj_le R).trans_lt (by omega))
      rw [hR, map_mul, map_normPolynomial]
      change L (normPolynomial d * S) = 0
      rw [show normPolynomial d * S = (normPolynomial d - 1) * S + S by ring,
        map_add, hrel, hS, add_zero]
    have hsum : ∑ w : Fin k → Fin d, Complex.normSq (L (wordPoly w)) = 0 := by
      have hc : (∑ w : Fin k → Fin d, (Complex.normSq (L (wordPoly w)) : ℂ)) = 0 := by
        simp only [P, functionalPolynomial, map_sum] at hRP
        rw [← hRP]
        apply sum_congr rfl
        intro w _
        rw [smul_eq_C_mul, map_mul, map_C, wordPoly_map, ← smul_eq_C_mul, map_smul,
          smul_eq_mul, Complex.normSq_eq_conj_mul_self]
      exact_mod_cast hc
    intro w
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg _)).mp
      hsum w (mem_univ w)

def sphereGenerators (d : ℕ) : Set (Poly d) :=
  {1} ∪ {P | ∃ k : ℕ, 0 < k ∧ ∃ a : Fin d → ℂ,
    (∑ i, a i ^ 2) = 0 ∧ P = (linearPoly a)^k} ∪
  Set.range (fun P : Poly d ↦ (normPolynomial d - 1) * P)

theorem span_sphereGenerators {d : ℕ} (hd : 2 ≤ d) :
    Submodule.span ℂ (sphereGenerators d) = ⊤ := by
  let S := Submodule.span ℂ (sphereGenerators d)
  change S = ⊤
  by_contra h
  obtain ⟨L, hL, hmap⟩ := S.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h)
    inferInstance
  have hz (P : Poly d) (hP : P ∈ sphereGenerators d) : L P = 0 := by
    have hm : L P ∈ S.map L := Submodule.mem_map_of_mem (Submodule.subset_span hP)
    rwa [hmap, Submodule.mem_bot] at hm
  apply hL
  apply LinearMap.ext
  intro P
  refine vanish_of_null_tests hd L (hz 1 (Or.inl (Or.inl rfl)))
    (fun R ↦ hz _ (Or.inr ⟨R, rfl⟩)) ?_ P
  intro k hk a ha
  exact hz _ (Or.inl (Or.inr ⟨k, hk, a, ha, rfl⟩))

def nullPowers (d k : ℕ) : Set (Poly d) :=
  {P | ∃ a : Fin d → ℂ, (∑ i, a i ^ 2) = 0 ∧ P = (linearPoly a)^k}

lemma linearPoly_pow_word {d : ℕ} (a : Fin d → ℂ) (k : ℕ) :
    (linearPoly a)^k = ∑ w : Fin k → Fin d, (∏ i, a (w i)) • wordPoly w := by
  have he := Fintype.prod_sum (fun (_ : Fin k) (i : Fin d) ↦ C (a i) * X i)
  simp only [prod_const, card_univ, Fintype.card_fin] at he
  rw [linearPoly, he]
  apply sum_congr rfl
  intro w _
  rw [prod_mul_distrib, smul_eq_C_mul, map_prod, wordPoly]

lemma finite_null_power_generators (d k : ℕ) :
    ∃ S : Finset (Poly d), ↑S ⊆ nullPowers d k ∧
      Submodule.span ℂ (nullPowers d k) = Submodule.span ℂ (S : Set (Poly d)) := by
  apply (Submodule.fg_span_iff_fg_span_finset_subset _).mp
  have hfg : (Submodule.span ℂ (Set.range (@wordPoly d k))).FG :=
    Submodule.fg_span (Set.finite_range _)
  apply hfg.of_le
  apply Submodule.span_le.mpr
  rintro P ⟨a, _, rfl⟩
  rw [linearPoly_pow_word]
  exact Submodule.sum_mem _ fun w _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Complex MvPolynomial Finset Metric
open scoped BigOperators InnerProductSpace

noncomputable section

variable {d : ℕ}

def testRe (a : Fin d → ℂ) : Space d := WithLp.toLp 2 (fun i ↦ (a i).re)
def testIm (a : Fin d → ℂ) : Space d := WithLp.toLp 2 (fun i ↦ (a i).im)

lemma test_inner (x y : Space d) : ⟪x,y⟫_ℝ = ∑ i, x i * y i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma test_pair (a : Fin d → ℂ) (ha : ∑ i, a i ^ 2 = 0) :
    ⟪testRe a, testIm a⟫_ℝ = 0 ∧ ‖testRe a‖ = ‖testIm a‖ := by
  have hr := congrArg Complex.reLm ha
  have hi := congrArg Complex.imLm ha
  simp only [map_sum, map_zero] at hr hi
  change (∑ i, ((a i)^2).re) = 0 at hr
  change (∑ i, ((a i)^2).im) = 0 at hi
  simp only [pow_two, mul_re] at hr
  simp only [pow_two, mul_im] at hi
  constructor
  · rw [test_inner]
    change (∑ i, (a i).re * (a i).im) = 0
    simp_rw [mul_comm ((a _).im) ((a _).re), ← two_mul] at hi
    rw [← mul_sum] at hi
    linarith
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (a i).re ^ 2) = ∑ i, (a i).im ^ 2
    simp only [← pow_two, sum_sub_distrib] at hr
    exact sub_eq_zero.mp hr

lemma eval_linearPoly (a : Fin d → ℂ) (x : Space d) :
    eval (fun i ↦ (x i : ℂ)) (linearPoly a) = nullLinear (testRe a) (testIm a) x := by
  simp only [linearPoly, map_sum, map_mul, eval_C, eval_X, nullLinear_apply, test_inner,
    ofReal_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change _ = (↑(x i * (a i).re) : ℂ) + I * (↑(x i * (a i).im) : ℂ)
  -- The coefficient is reconstructed from its real and imaginary coordinates.
  apply Complex.ext <;> simp [mul_re, mul_im, mul_comm, add_comm]

/- The sphere-evaluation and density arguments adapt the corresponding
   constructions in TauCeti's Analysis/MvPolynomial/Sphere.lean (Apache-2.0). -/
def polySphere : Poly d →ₐ[ℂ] C(UnitSphere (Space d), ℂ) :=
  aeval (fun i ↦ ⟨fun s ↦ (s.val i : ℂ), by fun_prop⟩)

@[simp] lemma polySphere_apply (P : Poly d) (s : UnitSphere (Space d)) :
    polySphere P s = eval (fun i ↦ (s.val i : ℂ)) P := by
  rw [polySphere, ← ContinuousMap.evalAlgHom_apply ℂ ℂ s, comp_aeval_apply]
  simp only [ContinuousMap.evalAlgHom_apply, ContinuousMap.coe_mk, aeval_eq_eval]

lemma polySphere_norm (s : UnitSphere (Space d)) : polySphere (normPolynomial d) s = 1 := by
  rw [polySphere_apply, eval_normPolynomial, ← ofReal_one]
  push_cast [← ofReal_pow, ← ofReal_sum]
  have h := mem_sphere_zero_iff_norm.mp s.property
  rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow, ofReal_one]

def polySphereStar (d : ℕ) : StarSubalgebra ℂ C(UnitSphere (Space d), ℂ) :=
  { (@polySphere d).range with
    star_mem' := by
      rintro _ ⟨P, rfl⟩
      refine ⟨MvPolynomial.map (starRingEnd ℂ) P, ?_⟩
      ext1 s
      change polySphere (MvPolynomial.map (starRingEnd ℂ) P) s = (star (polySphere P)) s
      simp only [polySphere_apply, ContinuousMap.star_apply]
      rw [← starRingEnd_apply, map_eval]
      apply congrArg (fun f : Fin d → ℂ ↦ eval f (MvPolynomial.map (starRingEnd ℂ) P))
      funext i
      simp }

lemma dense_polySphere (d : ℕ) : DenseRange (@polySphere d) := by
  let _ : CompactSpace (UnitSphere (Space d)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hsep : (polySphereStar d).SeparatesPoints := by
    intro x y hxy
    have h : ∃ i : Fin d, x.val i ≠ y.val i := by
      by_contra! hn
      exact hxy (Subtype.ext (PiLp.ext hn))
    obtain ⟨i, hi⟩ := h
    refine ⟨_, ⟨polySphere (X i : Poly d), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    simpa only [polySphere_apply, eval_X] using ofReal_injective.ne hi
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polySphereStar d) hsep
  intro f
  have h := congrArg (fun A : StarSubalgebra ℂ C(UnitSphere (Space d), ℂ) ↦ (A : Set (C(UnitSphere (Space d), ℂ)))) ht
  change closure (Set.range (@polySphere d)) = Set.univ at h
  exact h.symm ▸ Set.mem_univ f

end
end EllipsoidShell

end

section

namespace EllipsoidShell

open MeasureTheory Finset Filter Set
open scoped BigOperators Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

def finiteAverage {ι : Type*} [Fintype ι] (p : ι → X) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ i, f (p i)) / (Fintype.card ι : ℂ)
  map_add' f g := by simp [sum_add_distrib, add_div]
  map_smul' z f := by simp [← mul_sum, smul_eq_mul, mul_div_assoc]

lemma finiteAverage_one {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → X) :
    finiteAverage p 1 = 1 := by
  simp [finiteAverage, Fintype.card_ne_zero]

lemma norm_finiteAverage_le {ι : Type*} [Fintype ι] [Nonempty ι] [CompactSpace X]
    (p : ι → X) (f : C(X, ℂ)) : ‖finiteAverage p f‖ ≤ ‖f‖ := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  change ‖(∑ i, f (p i)) / (Fintype.card ι : ℂ)‖ ≤ ‖f‖
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hcard]
  calc
    ‖∑ i, f (p i)‖ ≤ ∑ i, ‖f (p i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖f‖ := sum_le_sum fun i _ ↦ ContinuousMap.norm_coe_le_norm f (p i)
    _ = _ := by simp [mul_comm]

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

def integralAverage (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∫ x, f x ∂μ) / (μ.real univ : ℂ)
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), add_div]
  map_smul' z f := by
    change (∫ x, z • f x ∂μ) / (μ.real univ : ℂ) = z • ((∫ x, f x ∂μ) / (μ.real univ : ℂ))
    rw [integral_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc]

lemma integralAverage_one (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ) :
    integralAverage μ 1 = 1 := by
  simp [integralAverage, Complex.real_smul, Complex.ofReal_ne_zero.mpr hμ.ne']

lemma norm_integralAverage_le (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (f : C(X, ℂ)) : ‖integralAverage μ f‖ ≤ ‖f‖ := by
  change ‖(∫ x, f x ∂μ) / (μ.real univ : ℂ)‖ ≤ ‖f‖
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le, div_le_iff₀ hμ]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f))

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

def convergenceSpace (A : ℕ → F →ₗ[ℂ] ℂ) (B : F →ₗ[ℂ] ℂ) : Submodule ℂ F where
  carrier := {f | Tendsto (fun j ↦ A j f) atTop (𝓝 (B f))}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    simpa only [Set.mem_ofPred_eq, map_add] using hf.add hg
  smul_mem' := by
    intro c f hf
    change Tendsto (fun j ↦ A j f) atTop (𝓝 (B f)) at hf
    simpa only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] using tendsto_const_nhds.mul hf

/-- Bounded linear averages converge everywhere once they converge on a
uniformly dense family of test functions. -/
theorem averages_converge_of_dense {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : ℕ → G →ₗ[ℂ] ℂ) (B : G →ₗ[ℂ] ℂ)
    (hA : ∀ j g, ‖A j g‖ ≤ ‖g‖) (hB : ∀ g, ‖B g‖ ≤ ‖g‖)
    (S : Set G) (hS : Dense S) (hconv : ∀ g ∈ S, Tendsto (fun j ↦ A j g) atTop (𝓝 (B g)))
    (g : G) : Tendsto (fun j ↦ A j g) atTop (𝓝 (B g)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.mp (hS g) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv f hf) (ε / 3) (by positivity)
  refine ⟨N, fun j hj ↦ ?_⟩
  have ha : dist (A j g) (A j f) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (hA j _).trans_lt (by simpa [dist_eq_norm] using hd)
  have hb : dist (B f) (B g) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (hB _).trans_lt (by simpa [dist_eq_norm] using hd)
  have hc := dist_triangle4 (A j g) (A j f) (B f) (B g)
  linarith [hN j hj]

end
end EllipsoidShell

end

section

namespace EllipsoidShell

open Filter Finset
open scoped BigOperators Topology

/-- Positive total mass cannot be concentrated on shells that fail a finite
family of tests if the summed absolute error is small enough. -/
theorem exists_good_of_sum {α ι : Type*} (B : Finset α) (I : Finset ι)
    (mass : α → ℝ) (err : ι → α → ℝ) (ε : ℝ)
    (hm : ∀ n ∈ B, 0 ≤ mass n)
    (h : ∑ i ∈ I, ∑ n ∈ B, |err i n| < ε * ∑ n ∈ B, mass n) :
    ∃ n ∈ B, 0 < mass n ∧ ∀ i ∈ I, |err i n| ≤ ε * mass n := by
  classical
  by_contra! hbad
  have pointwise (n : α) (hn : n ∈ B) :
      ε * mass n ≤ ∑ i ∈ I, |err i n| := by
    by_cases hpos : 0 < mass n
    · obtain ⟨i, hi, herr⟩ := hbad n hn hpos
      exact herr.le.trans (single_le_sum (f := fun i ↦ |err i n|)
        (fun j _ ↦ abs_nonneg (err j n)) hi)
    · have hzero : mass n = 0 := le_antisymm (le_of_not_gt hpos) (hm n hn)
      rw [hzero, mul_zero]
      exact sum_nonneg fun i _ ↦ abs_nonneg _
  have := sum_le_sum pointwise
  rw [← mul_sum, sum_comm] at this
  exact (not_le_of_gt h) this

/-- Pick one strictly increasing sequence for a countable collection of
tests. All tests may demand different error estimates before selection. -/
theorem select_common (mass : ℕ → ℝ) (err : ℕ → ℕ → ℝ)
    (good : ∀ k L : ℕ, ∃ n : ℕ, L ≤ n ∧ 0 < mass n ∧
      ∀ j < k + 1, |err j n| ≤ mass n / (↑k + 1)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ k, 0 < n k ∧ 0 < mass (n k)) ∧
      ∀ j, Tendsto (fun k ↦ err j (n k) / mass (n k)) atTop (𝓝 0) := by
  classical
  let step (k L : ℕ) := Classical.choose (good k L)
  have hstep (k L : ℕ) : L ≤ step k L ∧ 0 < mass (step k L) ∧
      ∀ j < k + 1, |err j (step k L)| ≤ mass (step k L) / (↑k + 1) :=
    Classical.choose_spec (good k L)
  let n : ℕ → ℕ := fun k ↦ Nat.rec (step 0 1) (fun i a ↦ step (i + 1) (a + 1)) k
  have hmono (k : ℕ) : n k < n (k + 1) := (hstep (k + 1) (n k + 1)).1
  have hnmono : StrictMono n := strictMono_nat_of_lt_succ hmono
  have hnzero : 1 ≤ n 0 := (hstep 0 1).1
  have hmass (k : ℕ) : 0 < mass (n k) ∧
      ∀ j < k + 1, |err j (n k)| ≤ mass (n k) / (↑k + 1) := by
    cases k with
    | zero => exact (hstep 0 1).2
    | succ k => exact (hstep (k + 1) (n k + 1)).2
  refine ⟨n, hnmono, fun k ↦ ⟨hnzero.trans (hnmono.monotone (Nat.zero_le k)), (hmass k).1⟩, ?_⟩
  intro j
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖err j (n k) / mass (n k)‖ ≤ ((↑k : ℝ) + 1)⁻¹ := by
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmass k).1, inv_eq_one_div,
      div_le_div_iff₀ (hmass k).1 (by positivity)]
    have h := (hmass k).2 j (Nat.lt_succ_of_le hk)
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (↑k : ℝ) + 1)).mp h
  have ht : Tendsto (fun k : ℕ ↦ ((↑k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact squeeze_zero_norm' hbound ht

end EllipsoidShell

end

section

namespace EllipsoidShell

open Filter Finset
open scoped BigOperators Topology

/-- A square-scale block with population growing as `K^d` has a shell
good for every one of a prescribed finite collection of tests, if each
test's squared error grows at most as `K^d` over the block. -/
theorem good_from_block_squares {d U : ℕ} (hd : 3 ≤ d)
    (mass : ℕ → ℝ) (err : ℕ → ℕ → ℂ) (hm : ∀ n, 0 ≤ mass n)
    (hpop : ∀ {K : ℕ}, 0 < K → (K : ℝ)^d ≤ ∑ n ∈ Icc (K^2) (U*K^2), mass n)
    (hvar : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℕ}, 0 < K →
      ∑ n ∈ Icc (K^2) (U*K^2), ‖err j n‖^2 ≤ C * (K : ℝ)^d) :
    ∀ k L : ℕ, ∃ n : ℕ, L ≤ n ∧ 0 < mass n ∧
      ∀ j < k + 1, ‖err j n‖ ≤ mass n / (↑k + 1) := by
  classical
  choose C hC hvar using hvar
  intro k L
  let I := range (k+1)
  let ε : ℝ := ((k : ℝ) + 1)⁻¹
  have hε : 0 < ε := by positivity
  let A : ℝ := (I.card : ℝ) * (U+1) * ∑ j ∈ I, C j
  have hA : 0 ≤ A := by
    unfold A
    exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ hC j)
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((L : ℝ)+1) (A/ε^2))
  have hL : L < K := by exact_mod_cast (show (L : ℝ) < K by linarith [(le_max_left (↑L+1 : ℝ) (A/ε^2)).trans_lt hK])
  have hK0 : 0 < K := (Nat.zero_le L).trans_lt hL
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hK' : A < ε^2 * (K : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ (by positivity : 0 < ε^2)).mp
      ((le_max_right ((L : ℝ)+1) (A/ε^2)).trans_lt hK)
  let J := Icc (K^2) (U*K^2)
  have hJ : (J.card : ℝ) ≤ (U+1 : ℝ) * (K : ℝ)^2 := by
    have hh : J.card ≤ U*K^2+1 := by
      rw [← card_range (U*K^2+1)]
      apply card_le_card
      intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp ha).2)
    have he : (J.card : ℝ) ≤ (U : ℝ) * (K : ℝ)^2 + 1 := by exact_mod_cast hh
    nlinarith [sq_nonneg ((K : ℝ)-1)]
  let E := ∑ j ∈ I, ∑ n ∈ J, ‖err j n‖
  have hvarSum : (∑ j ∈ I, ∑ n ∈ J, ‖err j n‖^2) ≤ (∑ j ∈ I, C j) * (K : ℝ)^d := by
    rw [sum_mul]
    exact sum_le_sum fun j _ ↦ hvar j hK0
  have hsq : E^2 ≤ A * (K : ℝ)^(d+2) := calc
    E^2 ≤ (I.card : ℝ) * (J.card : ℝ) * (∑ j ∈ I, ∑ n ∈ J, ‖err j n‖^2) := by
      simpa [E, sum_product, card_product] using
        (sq_sum_le_card_mul_sum_sq (s := I ×ˢ J) (f := fun p ↦ ‖err p.1 p.2‖))
    _ ≤ (I.card : ℝ) * ((U+1 : ℝ) * (K : ℝ)^2) * ((∑ j ∈ I, C j) * (K : ℝ)^d) := by
      gcongr
    _ = _ := by unfold A; rw [pow_add]; ring
  have hlt : E^2 < (ε * (K : ℝ)^d)^2 := calc
    _ ≤ _ := hsq
    _ < (ε^2 * (K : ℝ)) * (K : ℝ)^(d+2) :=
      mul_lt_mul_of_pos_right hK' (by positivity)
    _ = ε^2 * (K : ℝ)^(d+3) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul]
      gcongr
      omega
  have hmass : E < ε * ∑ n ∈ J, mass n :=
    (by nlinarith [mul_nonneg hε.le (pow_nonneg (Nat.cast_nonneg K) d)] :
      E < ε * (K : ℝ)^d).trans_le (mul_le_mul_of_nonneg_left (hpop hK0) hε.le)
  have hgood := exists_good_of_sum J I mass (fun j n ↦ ‖err j n‖) ε
    (fun n _ ↦ hm n) (by simpa [E, abs_of_nonneg (norm_nonneg _)] using hmass)
  obtain ⟨n, hn, hnpos, ht⟩ := hgood
  have hnK : K^2 ≤ n := (mem_Icc.mp hn).1
  refine ⟨n, (Nat.le_of_lt hL).trans (by nlinarith), hnpos, fun j hj ↦ ?_⟩
  have hh := ht j (mem_range.mpr hj)
  simpa [ε, div_eq_mul_inv, mul_comm, abs_of_nonneg (norm_nonneg _)] using hh

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Complex Finset
open scoped BigOperators InnerProductSpace UpperHalfPlane

noncomputable section

variable {d : ℕ}

/-- The square-sum consequence of the weighted theta bound. The interval
`[K²,R K²]` keeps the radial normalization bounded below, while the
imaginary height `1/K²` makes the exponential factors comparable. -/
theorem shellMoment_square_bound (Q : Form d) (hQ : PositiveDefinite Q) (C : Fin d → Finset ℕ)
    (hd : 0 < d) (hm : 0 < modulus C) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    (u v : Space d) (huv : ⟪u,v⟫_ℝ = 0) (hnorm : ‖u‖ = ‖v‖) {k : ℕ} (hk : 0 < k) (R : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {K : ℕ}, 0 < K →
      ∑ n ∈ Icc (K^2) (R*K^2), ‖shellMoment Q C U u v k n‖^2 ≤ D * (K : ℝ)^d := by
  classical
  obtain ⟨B, hB, htheta⟩ := weightedTheta_global Q hQ C U hU hm u v huv hnorm hk
  let a := Real.exp (-2*Real.pi*(R : ℝ))
  have ha : 0 < a := Real.exp_pos _
  refine ⟨B^2/a^2, by positivity, fun {K} hK ↦ ?_⟩
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hK2 : 0 < (K : ℝ)^2 := by positivity
  let y : ℝ := ((K : ℝ)^2)⁻¹
  have hy : 0 < y := inv_pos.mpr hK2
  let κ : ℝ := (d : ℝ)/2 + k
  let r := y ^ (κ/2)
  have hr : 0 < r := Real.rpow_pos_of_pos hy _
  let F (t : ℝ) := weightedTheta C U u v k (horizontal y hy t)
  have hF : F = fun t ↦ ∑' x : Fin d → ℤ, shellCoeffWeight Q C U u v k y x * charFrequency (integerValue Q x) t := by
    funext t
    exact tsum_congr (shellCoeffWeight_term Q C U hU u v k y hy t)
  have hcont : Continuous F := hF.symm ▸ continuous_fourier_family _ _
    (shellCoeffWeight_summable Q C U hU u v k y hy)
  have hb (t : ℝ) : ‖F t‖ ≤ B / r := by
    have h := htheta (horizontal y hy t)
    rw [horizontal_im] at h
    exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using h)
  let J := Icc (K^2) (R*K^2)
  let I := J.map (Nat.castEmbedding (R := ℤ))
  let coeff (n : ℤ) := fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) F n
  have hparseval := sum_sq_fourierCoeffOn_le F hcont (fun t _ ↦ hb t) I
  change ∑ j ∈ I, ‖coeff j‖^2 ≤ (B/r)^2 at hparseval
  rw [show I = J.map (Nat.castEmbedding (R := ℤ)) by rfl, sum_map] at hparseval
  let W := a * (K : ℝ)^k
  have hW : 0 < W := by positivity
  have hTerm (n : ℕ) (hn : n ∈ J) :
      W^2 * ‖shellMoment Q C U u v k n‖^2 ≤ ‖coeff n‖^2 := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    have hn' : 0 < n := (Nat.pow_pos hK).trans_le hlo
    have : Finite (Shell Q C n) := finite_shell Q hQ hd C n
    change _ ≤ ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (fun t ↦ weightedTheta C U u v k (horizontal y hy t)) (n : ℤ)‖^2
    rw [shellCoeffOn Q C U hU u v k y hy hn', norm_mul, norm_mul,
      norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hKle : (K : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      have h : (K : ℝ)^2 ≤ n := by exact_mod_cast hlo
      linarith
    have hyn : y * (n : ℝ) ≤ R := by
      have h : (n : ℝ) ≤ (R : ℝ) * (K : ℝ)^2 := by exact_mod_cast hhi
      unfold y
      rw [inv_mul_eq_div, div_le_iff₀ hK2]
      exact h
    have hae : a ≤ Real.exp (-2*Real.pi*y*(n : ℝ)) := by
      unfold a
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hyn)]
    unfold W
    rw [mul_comm a]
    gcongr
  have h1 : W^2 * (∑ n ∈ J, ‖shellMoment Q C U u v k n‖^2) ≤ (B/r)^2 := by
    rw [mul_sum]
    exact (sum_le_sum hTerm).trans hparseval
  have h2 : (r * W)^2 * (∑ n ∈ J, ‖shellMoment Q C U u v k n‖^2) ≤ B^2 := calc
    _ = r^2 * (W^2 * ∑ n ∈ J, ‖shellMoment Q C U u v k n‖^2) := by ring
    _ ≤ r^2 * (B/r)^2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by field_simp
  have hrW : r * W = a * (K : ℝ)^(-(d : ℝ)/2) := by
    unfold r W y
    rw [Real.inv_rpow hK2.le, ← Real.rpow_natCast, ← Real.rpow_mul hK'.le,
      ← Real.rpow_neg hK'.le, ← Real.rpow_natCast]
    rw [mul_left_comm, ← Real.rpow_add hK']
    congr 2
    unfold κ
    norm_num
    ring
  have hpow : ((K : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((K : ℝ) ^ d)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hK'.le,
      show -(d : ℝ)/2 * 2 = -(d : ℝ) by ring, Real.rpow_neg hK'.le, Real.rpow_natCast]
  rw [hrW, mul_pow, hpow] at h2
  have hp : 0 < (K : ℝ)^d := by positivity
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hp] at h2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity : 0 < a^2)).mpr (by simpa [mul_comm] using h2)

end

end EllipsoidShell

end

section

namespace EllipsoidShell

open OMA.S_mo_432134 Complex MvPolynomial Finset Metric MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section

variable {d : ℕ} (Q : Form d) (C : Fin d → Finset ℕ)

def shellPoint (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) (x : Shell Q C n) : UnitSphere (Space d) :=
  ⟨normalized U n x.val, mem_sphere_zero_iff_norm.mpr (norm_normalized Q C U hU hn x)⟩

def shellAverage (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) [Finite (Shell Q C n)] : C(UnitSphere (Space d), ℂ) →ₗ[ℂ] ℂ :=
  letI := Fintype.ofFinite (Shell Q C n)
  finiteAverage (shellPoint Q C U hU hn)

lemma shellAverage_nullPower (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ)
    {n : ℕ} (hn : 0 < n) [Finite (Shell Q C n)] (k : ℕ) (a : Fin d → ℂ) :
    shellAverage Q C U hU hn (polySphere ((linearPoly a)^k)) =
      shellMoment Q C U (testRe a) (testIm a) k n / (Nat.card (Shell Q C n) : ℂ) := by
  let _ := Fintype.ofFinite (Shell Q C n)
  unfold shellAverage finiteAverage shellMoment
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, polySphere_apply,
    eval_linearPoly, shellPoint]

/-- All positive null powers, and hence all continuous sphere tests,
converge on one increasing sequence of permitted shells. -/
theorem weak_sphere_shells [Nontrivial (Space d)] (hd : 3 ≤ d) (hQ : PositiveDefinite Q)
    (hc : ∀ i p, p ∈ C i → p.Prime) (U : Space d ≃L[ℝ] Space d)
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, (symGram Q).toEuclideanLin y⟫_ℝ) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ hn : ∀ j, 0 < n j, ∃ hF : ∀ j, Finite (Shell Q C (n j)),
      (∀ j, Nonempty (Shell Q C (n j))) ∧
      ∀ f : C(UnitSphere (Space d), ℂ),
        Tendsto (fun j ↦ @shellAverage d Q C U hU (n j) (hn j) (hF j) f) atTop
          (𝓝 (integralAverage (volume : Measure (Space d)).toSphere f)) := by
  classical
  let _ : CompactSpace (UnitSphere (Space d)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hd' : 0 < d := by omega
  have hfinite (n : ℕ) : Finite (Shell Q C n) := finite_shell Q hQ hd' C n
  obtain ⟨R, hR⟩ := block_mass_lower Q C hd' hQ hc
  choose S hS hspan using fun k : ℕ ↦ finite_null_power_generators d (k+1)
  let I := Σ k : ℕ, {P : Poly d // P ∈ S k}
  let _ : Encodable I := Encodable.ofCountable _
  have hgen (i : I) : ∃ a : Fin d → ℂ, (∑ j, a j ^ 2) = 0 ∧
      i.2.val = (linearPoly a)^(i.1+1) := hS i.1 i.2.property
  choose a0 ha0 hgen using hgen
  let test (j : ℕ) : ℕ × (Fin d → ℂ) :=
    (Encodable.decode (α := I) j).elim (1, 0) fun i ↦ (i.1+1, a0 i)
  have htest (j : ℕ) : 0 < (test j).1 ∧ (∑ i, (test j).2 i ^ 2) = 0 := by
    unfold test
    cases h : Encodable.decode (α := I) j with
    | none => simp
    | some i => exact ⟨Nat.succ_pos _, ha0 i⟩
  have hcode (i : I) : test (Encodable.encode i) = (i.1+1, a0 i) := by
    simp [test]
  let mass (n : ℕ) : ℝ := Nat.card (Shell Q C n)
  let err (j n : ℕ) : ℂ :=
    shellMoment Q C U (testRe (test j).2) (testIm (test j).2) (test j).1 n
  have hpop {K : ℕ} (hK : 0 < K) :
      (K : ℝ)^d ≤ ∑ n ∈ Icc (K^2) (R*K^2), mass n := by
    have h := hR hK
    simp only [mass, ← Nat.cast_pow, ← Nat.cast_sum]
    exact_mod_cast h
  have hvar (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {K : ℕ}, 0 < K →
      ∑ n ∈ Icc (K^2) (R*K^2), ‖err j n‖^2 ≤ D * (K : ℝ)^d := by
    have ht := test_pair (test j).2 (htest j).2
    exact shellMoment_square_bound Q hQ C hd' (modulus_pos C hc) U hU
      _ _ ht.1 ht.2 (htest j).1 R
  have good := good_from_block_squares hd mass err (fun _ ↦ by positivity) hpop hvar
  obtain ⟨n, hnmono, hn, ht⟩ := select_common mass (fun j n ↦ ‖err j n‖)
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using good)
  have hnpos (j : ℕ) : 0 < n j := (hn j).1
  have hne (j : ℕ) : Nonempty (Shell Q C (n j)) := by
    have h : 0 < (Nat.card (Shell Q C (n j)) : ℝ) := (hn j).2
    exact (Nat.card_pos_iff.mp (by exact_mod_cast h)).1
  refine ⟨n, hnmono, hnpos, fun j ↦ hfinite (n j), hne, ?_⟩
  let A (j : ℕ) := @shellAverage d Q C U hU (n j) (hnpos j) (hfinite (n j))
  let B := integralAverage (volume : Measure (Space d)).toSphere
  let L := convergenceSpace A B
  let P := L.comap (@polySphere d).toLinearMap
  change ∀ f, Tendsto (fun j ↦ A j f) atTop (𝓝 (B f))
  have hA (j : ℕ) (f : C(UnitSphere (Space d), ℂ)) : ‖A j f‖ ≤ ‖f‖ := by
    have := hne j
    let _ := hfinite (n j)
    let _ := Fintype.ofFinite (Shell Q C (n j))
    exact norm_finiteAverage_le _ f
  have hB (f : C(UnitSphere (Space d), ℂ)) : ‖B f‖ ≤ ‖f‖ :=
    norm_integralAverage_le _ sphere_real_mass_pos f
  have hnullTarget {k : ℕ} (hk : 0 < k) (a : Fin d → ℂ) (ha : ∑ i, a i ^ 2 = 0) :
      B (polySphere ((linearPoly a)^k)) = 0 := by
    have hp := test_pair a ha
    simp [B, integralAverage, polySphere_apply, eval_linearPoly,
      integral_null_power _ _ hp.1 hp.2 hk]
  have htestMem (j : ℕ) : (linearPoly (test j).2)^((test j).1) ∈ P := by
    change Tendsto (fun i ↦ A i (polySphere ((linearPoly (test j).2)^((test j).1)))) atTop
      (𝓝 (B (polySphere ((linearPoly (test j).2)^((test j).1)))))
    rw [hnullTarget (htest j).1 _ (htest j).2]
    simp_rw [A, shellAverage_nullPower]
    change Tendsto (fun i ↦ err j (n i) / (Nat.card (Shell Q C (n i)) : ℂ)) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_div, Complex.norm_natCast, mass] using ht j
  have hgenMem (k : ℕ) : Submodule.span ℂ (nullPowers d (k+1)) ≤ P := by
    rw [hspan k, Submodule.span_le]
    intro F hF
    let i : I := ⟨k, F, hF⟩
    have h := htestMem (Encodable.encode i)
    rw [hcode] at h
    change i.2.val ∈ P
    rw [hgen i]
    exact h
  have hP : P = ⊤ := by
    rw [eq_top_iff, ← span_sphereGenerators (by omega : 2 ≤ d), Submodule.span_le]
    intro F hF
    rcases hF with (h | h) | ⟨G, rfl⟩
    · change F = 1 at h
      subst F
      change Tendsto (fun j ↦ A j (polySphere 1)) atTop (𝓝 (B (polySphere 1)))
      have h1 (j : ℕ) : A j 1 = 1 := by
        have := hne j
        let _ := hfinite (n j)
        let _ := Fintype.ofFinite (Shell Q C (n j))
        exact finiteAverage_one _
      simpa only [map_one, h1, B, integralAverage_one _ sphere_real_mass_pos] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1))
    · obtain ⟨k, hk, a, ha, hF⟩ := h
      have hf₁ : F ∈ nullPowers d ((k-1)+1) := by
        rw [Nat.sub_add_cancel hk]
        exact ⟨a, ha, hF⟩
      exact hgenMem (k-1) (Submodule.subset_span hf₁)
    · have hzero : polySphere ((normPolynomial d - 1) * G) = 0 := by
        ext1 s
        simp only [map_mul, map_sub, map_one, ContinuousMap.mul_apply,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
          polySphere_norm, sub_self, zero_mul]
      change Tendsto (fun j ↦ A j (polySphere ((normPolynomial d - 1) * G))) atTop
        (𝓝 (B (polySphere ((normPolynomial d - 1) * G))))
      simp [hzero]
  intro f
  refine averages_converge_of_dense A B hA hB _ (dense_polySphere d) ?_ f
  rintro _ ⟨F, rfl⟩
  have hf : F ∈ P := hP.symm ▸ Submodule.mem_top
  exact hf

end
end EllipsoidShell

end

section

open EllipsoidShell OMA.S_mo_432134 MeasureTheory Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_432134.main := by
  classical
  intro d hd Q C hQ hc
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨U, hU⟩ := exists_ellipsoid_equiv Q hQ
  obtain ⟨n, hmono, hn, hF, hne, hweak⟩ := weak_sphere_shells Q C hd hQ hc U hU
  refine ⟨n, hmono, fun j ↦ ⟨hn j, hF j, hne j⟩, ?_⟩
  intro f hf
  let F : C(UnitSphere (Space d), ℂ) :=
    ⟨fun s ↦ (f ((unitMetric U).symm s.val) : ℂ), by fun_prop⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (hweak F)
  have hshell (j : ℕ) :
      (@shellAverage d Q C U hU (n j) (hn j) (hF j) F).re = shellMean Q C (n j) f := by
    let _ := hF j
    let _ := Fintype.ofFinite (Shell Q C (n j))
    have hx (x : Shell Q C (n j)) :
        F (shellPoint Q C U hU (hn j) x) =
          (f ((Real.sqrt (n j))⁻¹ • realVector x.val) : ℂ) := by
      change (f ((unitMetric U).symm (normalized U (n j) x.val)) : ℂ) = _
      rw [← unitMetric_shell, ContinuousLinearEquiv.symm_apply_apply]
    have hEq : @shellAverage d Q C U hU (n j) (hn j) (hF j) F =
        (shellMean Q C (n j) f : ℂ) := by
      simp [shellAverage, finiteAverage, shellMean, finsum_eq_sum_of_fintype,
        Nat.card_eq_fintype_card, hx]
    rw [hEq, Complex.ofReal_re]
  have href : (integralAverage (volume : Measure (Space d)).toSphere F).re = angularMean Q f := by
    rw [angularMean_eq_sphere Q U hU]
    have hEq : integralAverage (volume : Measure (Space d)).toSphere F =
        ((∫ s : UnitSphere (Space d), f ((unitMetric U).symm s.val)
          ∂(volume : Measure (Space d)).toSphere) /
          (volume : Measure (Space d)).toSphere.real Set.univ : ℝ) := by
      change (∫ s : UnitSphere (Space d), (f ((unitMetric U).symm s.val) : ℂ)
        ∂(volume : Measure (Space d)).toSphere) /
        ((volume : Measure (Space d)).toSphere.real Set.univ : ℂ) = _
      rw [integral_complex_ofReal, Complex.ofReal_div]
    rw [hEq, Complex.ofReal_re]
  change Tendsto (fun j ↦ (@shellAverage d Q C U hU (n j) (hn j) (hF j) F).re)
    atTop (𝓝 ((integralAverage (volume : Measure (Space d)).toSphere F).re)) at ht
  simpa only [hshell, href] using ht

end
