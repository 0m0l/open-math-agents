import OMAReductions.R_oeis_a076823_R1

/-!
Sharp lower bound on the gap via a continuous uncertainty inequality.
First smooth the coefficients in the unit interval. The change of variable
y = log(t/(1-t)) converts negative frequencies into a logistic weight.
Its slope at infinity is 2π and the largest value of dt/dy is 1/4.
Jensen's inequality then yields the constant 2/π.
-/

namespace OMA.R_oeis_a076823_R1_H3_R1
open Filter MeasureTheory
open scoped Topology

/-- The logistic moment cannot be too small at fixed positive first moment. -/
def H1 : Prop := ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    Integrable (fun s => max s 0) μ →
    Real.exp (-(2 * Real.pi) * (∫ s, max s 0 ∂μ)) ≤ 2 * (∫ s, (1 + Real.exp (2 * Real.pi * s))⁻¹ ∂μ)

/-- Scalar inversion of the exponential bound. -/
def H2 : Prop := ∀ ε C : ℝ, 0 < ε → 0 < C → ∀ᶠ R : ℕ in atTop,
    ∀ E : ℝ, Real.exp (-(2 * Real.pi) * (R * E / 4 + C)) ≤ C * Real.log (R : ℝ) / R →
      (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤ E

/-- Interval transform. The measure can be taken to be the spectral
distribution in the log odds coordinate. -/
def H3 : Prop := ∃ A : ℝ, 0 < A ∧ ∀ f : ℝ → ℂ,
    let p := fun ξ : ℝ => ‖∫ t : ℝ, f t * Complex.exp (-(ξ:ℂ) * Complex.I * t)‖^2 / (2 * Real.pi)
    (Continuous f ∧ Function.support f ⊆ Set.Icc 0 1 ∧
    (∫ t : ℝ, ‖f t‖^2) = 1 ∧ Integrable (fun ξ => max ξ 0 * p ξ)) →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun s => max s 0) μ ∧
      (∫ s, (1 + Real.exp (2 * Real.pi * s))⁻¹ ∂μ) = (∫ ξ in Set.Iio (0:ℝ), p ξ) ∧
      (∫ s, max s 0 ∂μ) ≤ (∫ ξ : ℝ, max ξ 0 * p ξ) / 4 + A

/-- Smooth interpolation with bounded additive first-moment loss. -/
def H4 : Prop := ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (x : EuclideanSpace ℂ (Fin R)) (E : ℝ), E ≤ (2 / Real.pi * Real.log (R : ℝ) / R) →
    (Real.pi - E) * ‖x‖^2 < |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| →
    ∃ f : ℝ → ℂ,
    let p := fun ξ : ℝ => ‖∫ t : ℝ, f t * Complex.exp (-(ξ:ℂ) * Complex.I * t)‖^2 / (2 * Real.pi)
    Continuous f ∧ Function.support f ⊆ Set.Icc 0 1 ∧
    (∫ t : ℝ, ‖f t‖^2) = 1 ∧ Integrable (fun ξ => max ξ 0 * p ξ) ∧
    (∫ ξ in Set.Iio (0:ℝ), p ξ) ≤ B * Real.log (R:ℝ) / R ∧
    (∫ ξ : ℝ, max ξ 0 * p ξ) ≤ R * E + B

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a076823_R1.H3 := by
  rintro logistic scalar ⟨A,ha,lift⟩ ⟨B,hb,smooth⟩ ε he
  let C := A + 2 * B
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [scalar ε C he hc,smooth,eventually_gt_atTop 1] with R invR smoothR hr
  intro x
  have hl := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
  let z := (2 / Real.pi * Real.log (R : ℝ) / R)
  have hz : 0 < z := by unfold z; positivity
  let E := (1-ε) * z
  have e : E < z := by unfold E; nlinarith
  by_contra! bad
  let y := |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))|
  have small : (Real.pi - E) * ‖x‖^2 < y := bad
  have cont : Continuous (fun t : ℝ => (Real.pi - t) * ‖x‖^2) := by fun_prop
  have near := (cont.continuousAt (x := E)).eventually (gt_mem_nhds small)
  have below : ∀ᶠ u in 𝓝[<] E, u < E := self_mem_nhdsWithin
  obtain ⟨u,hu,h⟩ := ((near.filter_mono nhdsWithin_le_nhds).and below).exists
  obtain ⟨f,fc,fs,fn,fi,mass,cost⟩ := smoothR x u (h.trans e).le hu
  obtain ⟨μ,prob,finite,eq,le⟩ := lift f ⟨fc,fs,fn,fi⟩
  apply h.not_ge
  apply invR
  calc
    _ ≤ Real.exp (-(2 * Real.pi) * (∫ s, max s 0 ∂μ)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by have := Real.pi_pos; linarith)
      unfold C
      linarith
    _ ≤ _ := logistic μ prob finite
    _ ≤ _ := by
      rw [eq]
      apply le_trans (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 2))
      unfold C
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith

end OMA.R_oeis_a076823_R1_H3_R1
