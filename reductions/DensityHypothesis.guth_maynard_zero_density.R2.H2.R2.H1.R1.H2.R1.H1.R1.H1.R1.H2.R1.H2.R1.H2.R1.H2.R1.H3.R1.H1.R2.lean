import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Short-interval fourth moment from the fourth-moment asymptotic

Write the fourth moment of zeta on the critical line up to height T as
T P(log T) + E(T) with P a real polynomial (of degree four). The error
bound E(T) = O(T^(2/3+η)) is due to Zavorotnyi (1989) and Motohashi
(Ivic and Motohashi, J. Number Theory 51 (1995), with a power of log T).
The main term T P(log T) grows by at most H T^η over an interval of
length H at most T. Over an interval of length H at least T^(2/3), the
two error terms are at most a constant times H T^η.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2

open Complex MeasureTheory

/-- Fourth-moment asymptotic with error exponent 2/3 (Zavorotnyi 1989,
Motohashi; see Ivic, The Riemann Zeta-Function, and Motohashi, Spectral
Theory of the Riemann Zeta-Function, Theorem 5.1 and its corollaries). -/
def H1 : Prop :=
  ∃ P : Polynomial ℝ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t in (0 : ℝ)..T, (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4))
        - T * P.eval (Real.log T)| ≤ C * T ^ (2 / 3 + η)

/-- Elementary growth bound for a main term of the form x P(log x): its
increment over an interval of length H at most T is at most C H T^η. -/
def H2 : Prop :=
  ∀ P : Polynomial ℝ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ H : ℝ, 0 ≤ H → H ≤ T →
      |(T + H) * P.eval (Real.log (T + H)) - T * P.eval (Real.log T)| ≤ C * H * T ^ η

section

private theorem continuous_fourth :
    Continuous (fun t : ℝ => (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4)) := by
  have hz : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hn : (1 / 2 : ℂ) + I * (t : ℂ) ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hr
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 / 2 : ℂ) + I * (u : ℂ))
      (differentiableAt_riemannZeta hn).continuousAt (by fun_prop)
  exact hz.norm.pow 4

private theorem err_le {T H η : ℝ} (hT : 1 ≤ T) (hH : T ^ (2 / 3 : ℝ) ≤ H) (hHT : H ≤ T)
    (hη : 0 < η) :
    (T + H) ^ (2 / 3 + η) + T ^ (2 / 3 + η) ≤ ((2 : ℝ) ^ (2 / 3 + η) + 1) * (H * T ^ η) := by
  have hT0 : 0 < T := by linarith
  have hTη : 0 ≤ T ^ η := by positivity
  have hsplit : T ^ (2 / 3 + η) = T ^ (2 / 3 : ℝ) * T ^ η := Real.rpow_add hT0 _ _
  have h1 : (T + H) ^ (2 / 3 + η) ≤ (2 * T) ^ (2 / 3 + η) :=
    Real.rpow_le_rpow (by linarith [Real.rpow_nonneg hT0.le (2 / 3 : ℝ)]) (by linarith)
      (by positivity)
  have h2 : (2 * T) ^ (2 / 3 + η) = (2 : ℝ) ^ (2 / 3 + η) * T ^ (2 / 3 + η) :=
    Real.mul_rpow (by norm_num) hT0.le
  have h3 : T ^ (2 / 3 + η) ≤ H * T ^ η := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hH hTη
  have h4 : 0 ≤ (2 : ℝ) ^ (2 / 3 + η) := by positivity
  have h5 : (2 : ℝ) ^ (2 / 3 + η) * T ^ (2 / 3 + η) ≤ (2 : ℝ) ^ (2 / 3 + η) * (H * T ^ η) :=
    mul_le_mul_of_nonneg_left h3 h4
  linarith

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨P, hP⟩ := h1
  obtain ⟨C₁, hC₁, T₁, hT₁, hE⟩ := hP η hη
  obtain ⟨C₂, hC₂, T₂, hT₂, hM⟩ := h2 P η hη
  refine ⟨C₂ + C₁ * ((2 : ℝ) ^ (2 / 3 + η) + 1), add_pos hC₂ (mul_pos hC₁ (by positivity)), max T₁ T₂, le_max_of_le_left hT₁,
    ?_⟩
  intro T hT H hH hHT
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) hT
  have hTge1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hH0 : 0 ≤ H := le_trans (Real.rpow_nonneg hT0.le _) hH
  have hsub : (∫ t in (0 : ℝ)..(T + H), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4))
      - (∫ t in (0 : ℝ)..T, (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4))
      = ∫ t in T..(T + H), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) :=
    intervalIntegral.integral_interval_sub_left (continuous_fourth.intervalIntegrable _ _)
      (continuous_fourth.intervalIntegrable _ _)
  have eA := hE (T + H) (by linarith)
  have eB := hE T hT1
  have mm := hM T hT2 H hH0 hHT
  have er := err_le hTge1 hH hHT hη
  have kA := (abs_le.mp eA).2
  have kB := (abs_le.mp eB).1
  have km := (abs_le.mp mm).2
  have hC1er : C₁ * ((T + H) ^ (2 / 3 + η) + T ^ (2 / 3 + η))
      ≤ C₁ * (((2 : ℝ) ^ (2 / 3 + η) + 1) * (H * T ^ η)) :=
    mul_le_mul_of_nonneg_left er hC₁.le
  have goal_rhs : (C₂ + C₁ * ((2 : ℝ) ^ (2 / 3 + η) + 1)) * H * T ^ η
      = C₂ * H * T ^ η + C₁ * (((2 : ℝ) ^ (2 / 3 + η) + 1) * (H * T ^ η)) := by ring
  rw [goal_rhs]
  linarith

end

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2
