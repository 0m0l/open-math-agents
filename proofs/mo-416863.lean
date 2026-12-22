import OMAStatements.S_mo_416863
import Mathlib

/-! Proof: with `G(t) = μ([t, ∞)) - ν([t, ∞))`, Fubini gives `u(θ) = -∫ θ G` for every test function `θ`
of integral zero (such a `θ` is the derivative of the test function `x ↦ ∫_{-∞}^x θ`); splitting a
general `φ` as `(φ - c φ₀) + c φ₀` with `∫ φ₀ = 1`, `c = ∫ φ` yields `u = κ - G` for a constant `κ`. -/

namespace OMA.MO416863

open scoped Distributions ContDiff
open MeasureTheory Set

/-- Test functions on the real line. -/
abbrev TF := 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)

lemma tf_integrable (θ : TF) : Integrable (fun t => θ t) volume :=
  θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport

/-- A test function of integral zero is the derivative of a test function, namely of
`x ↦ ∫_{-∞}^x θ`. -/
lemma antideriv (θ : TF) (h0 : ∫ t, θ t = 0) :
    ∃ ψ : TF, (∀ x, ψ x = ∫ t in Iic x, θ t) ∧
      (TestFunction.lineDerivCLM ℝ (1 : ℝ) ψ : TF) = θ := by
  have θint := tf_integrable θ
  set Ψ : ℝ → ℝ := fun x => ∫ t in Iic x, θ t with hΨ
  have key : ∀ x, Ψ x = Ψ 0 + ∫ t in (0 : ℝ)..x, θ t := by
    intro x
    have := intervalIntegral.integral_Iic_sub_Iic (θint.integrableOn : IntegrableOn (fun t => θ t) (Iic 0))
      (θint.integrableOn : IntegrableOn (fun t => θ t) (Iic x))
    simp only [hΨ]
    linarith
  have hderiv : ∀ x, HasDerivAt Ψ (θ x) x := by
    intro x
    have h1 : HasDerivAt (fun x => Ψ 0 + ∫ t in (0 : ℝ)..x, θ t) (θ x) x :=
      ((θ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (Ψ 0)
    have h2 : Ψ = fun x => Ψ 0 + ∫ t in (0 : ℝ)..x, θ t := funext key
    rw [h2]; exact h1
  have hderiv' : deriv Ψ = fun x => θ x := funext fun x => (hderiv x).deriv
  have hsmooth : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hderiv x).differentiableAt, ?_⟩
    rw [hderiv']
    exact θ.contDiff
  obtain ⟨R, hR⟩ := θ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ t : ℝ, R < |t| → θ t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hsupp : HasCompactSupport Ψ := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      apply hzero
      rw [mem_Iic] at ht
      exact lt_abs.mpr (Or.inr (by linarith))
    · have h1 := integral_add_compl (measurableSet_Iic (a := x)) θint
      have h2 : ∫ t in (Iic x)ᶜ, θ t = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        apply hzero
        rw [compl_Iic, mem_Ioi] at ht
        exact lt_abs.mpr (Or.inl (lt_trans hx ht))
      simp only [hΨ]
      linarith
  refine ⟨⟨Ψ, hsmooth, hsupp, by simp⟩, fun x => rfl, ?_⟩
  apply TestFunction.ext
  intro x
  rw [TestFunction.lineDerivCLM_apply]
  have h3 : HasLineDerivAt ℝ Ψ (θ x) x 1 := by
    have := (hderiv x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    simpa using this
  simp only [le_top, if_true]
  exact h3.lineDeriv

/-- Fubini: `∫ (∫_{-∞}^x θ) dμ(x) = ∫ θ(t) μ([t, ∞)) dt`. -/
lemma fubini (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : TF) :
    ∫ x, (∫ t in Iic x, θ t) ∂μ = ∫ t, θ t * μ.real (Ici t) := by
  have θint := tf_integrable θ
  have h1 : Integrable (fun p : ℝ × ℝ => θ p.2) (μ.prod volume) := θint.comp_snd μ
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  have h2 := h1.indicator hS
  have h3 : (Function.uncurry fun (x t : ℝ) => (Iic x).indicator (fun t => θ t) t)
      = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ => θ p.2) := by
    funext p
    simp [Function.uncurry, Set.indicator]
  have h4 : ∀ x : ℝ, ∫ t in Iic x, θ t = ∫ t, (Iic x).indicator (fun t => θ t) t := fun x =>
    (integral_indicator measurableSet_Iic).symm
  simp_rw [h4]
  rw [integral_integral_swap (by rw [h3]; exact h2)]
  congr 1
  funext t
  have h5 : (fun x : ℝ => (Iic x).indicator (fun t => θ t) t)
      = (Ici t).indicator (fun _ => θ t) := by
    funext x
    simp [Set.indicator]
  rw [h5, integral_indicator_const _ measurableSet_Ici]
  simp [mul_comm]

lemma loc_int (μ : Measure ℝ) [IsFiniteMeasure μ] :
    LocallyIntegrable (fun t => μ.real (Ici t)) volume := by
  apply Antitone.locallyIntegrable
  intro a b hab
  exact measureReal_mono (Ici_subset_Ici.mpr hab)

lemma int_mul (G : ℝ → ℝ) (hG : LocallyIntegrable G volume) (φ : TF) :
    Integrable (fun t => φ t * G t) volume := by
  have := hG.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  simpa using this

lemma int_lin (G : ℝ → ℝ) (hG : LocallyIntegrable G volume) (φ φ₀ : TF) (c : ℝ) :
    ∫ t, (φ - c • φ₀) t * G t = (∫ t, φ t * G t) - c * ∫ t, φ₀ t * G t := by
  have h1 := int_mul G hG φ
  have h2 := int_mul G hG φ₀
  have h3 : (fun t => (φ - c • φ₀) t * G t) = fun t => φ t * G t - c * (φ₀ t * G t) := by
    funext t
    simp [sub_mul, mul_assoc]
  rw [h3, integral_sub h1 (h2.const_mul c), integral_const_mul]

/-- A test function of integral one. -/
lemma exists_unit : ∃ φ₀ : TF, ∫ t, φ₀ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, by simp⟩, ?_⟩
  exact b.integral_normed

end OMA.MO416863

open scoped Distributions in
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_416863.main := by
  rintro u ⟨μ, ν, hμ, hν, hD⟩
  obtain ⟨φ₀, hφ₀⟩ := OMA.MO416863.exists_unit
  set G1 : ℝ → ℝ := fun t => μ.real (Ici t) with hG1
  set G2 : ℝ → ℝ := fun t => ν.real (Ici t) with hG2
  have lG1 : LocallyIntegrable G1 volume := OMA.MO416863.loc_int μ
  have lG2 : LocallyIntegrable G2 volume := OMA.MO416863.loc_int ν
  have key : ∀ θ : OMA.MO416863.TF, ∫ t, θ t = 0 →
      u θ = -((∫ t, θ t * G1 t) - ∫ t, θ t * G2 t) := by
    intro θ h0
    obtain ⟨ψ, hψ, hψ'⟩ := OMA.MO416863.antideriv θ h0
    have h1 := hD ψ
    rw [Distribution.lineDerivCLM_apply, hψ'] at h1
    simp_rw [hψ] at h1
    rw [OMA.MO416863.fubini μ θ, OMA.MO416863.fubini ν θ] at h1
    linarith
  set κ : ℝ := u φ₀ + (∫ t, φ₀ t * G1 t) - (∫ t, φ₀ t * G2 t) with hκ
  refine ⟨fun t => κ - G1 t + G2 t, ?_, ?_⟩
  · exact ((locallyIntegrable_const κ).sub lG1).add lG2
  · intro φ
    set c : ℝ := ∫ t, φ t with hc
    have hθ0 : ∫ t, (φ - c • φ₀) t = 0 := by
      have h3 : (fun t => (φ - c • φ₀) t) = fun t => φ t - c * φ₀ t := by
        funext t; simp
      rw [h3, integral_sub (OMA.MO416863.tf_integrable φ)
        ((OMA.MO416863.tf_integrable φ₀).const_mul c), integral_const_mul, hφ₀]
      simp [hc]
    have h1 := key (φ - c • φ₀) hθ0
    rw [map_sub, map_smul, OMA.MO416863.int_lin G1 lG1, OMA.MO416863.int_lin G2 lG2] at h1
    have i1 := OMA.MO416863.int_mul G1 lG1 φ
    have i2 := OMA.MO416863.int_mul G2 lG2 φ
    have i0 := OMA.MO416863.tf_integrable φ
    have h4 : (fun t => φ t * (κ - G1 t + G2 t))
        = fun t => (φ t * κ - φ t * G1 t) + φ t * G2 t := by
      funext t; ring
    have e1 : ∫ t, ((φ t * κ - φ t * G1 t) + φ t * G2 t)
        = (∫ t, (φ t * κ - φ t * G1 t)) + ∫ t, φ t * G2 t :=
      integral_add ((i0.mul_const κ).sub i1) i2
    have e2 : ∫ t, (φ t * κ - φ t * G1 t) = (∫ t, φ t * κ) - ∫ t, φ t * G1 t :=
      integral_sub (i0.mul_const κ) i1
    have e3 : ∫ t, φ t * κ = c * κ := by rw [integral_mul_const]
    simp only [smul_eq_mul] at h1
    rw [h4, e1, e2, e3, hκ]
    linarith
