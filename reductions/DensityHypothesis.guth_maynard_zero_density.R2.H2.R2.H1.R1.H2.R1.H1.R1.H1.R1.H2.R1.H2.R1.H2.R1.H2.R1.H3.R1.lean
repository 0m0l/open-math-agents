import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Complex MeasureTheory

/-- Short-interval fourth moment of zeta on the critical line, for intervals
of length at least T^(2/3) at large height T. This is the estimate of
Iwaniec (1980), see also Ivic, The Riemann Zeta-Function, and Motohashi,
Spectral Theory of the Riemann Zeta-Function. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ H : ℝ, T ^ (2 / 3 : ℝ) ≤ H → H ≤ T →
    ∫ t in T..(T + H), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) ≤ C * H * T ^ η

/-- The fourth power of zeta on the critical line is bounded on each bounded
height range. -/
def H2 : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ R →
    ‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 ≤ M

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

private theorem quarter_root : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
  rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num,
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

private theorem width_ge {X Y : ℝ} (hX : 4096 ≤ X) (hY : Y ≤ 2 * X) (hY0 : 0 ≤ Y) :
    Y ^ (2 / 3 : ℝ) ≤ X ^ (19 / 20 : ℝ) / 4 := by
  have hX0 : 0 < X := by linarith
  have h1 : Y ^ (2 / 3 : ℝ) ≤ (2 * X) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hY0 hY (by norm_num)
  have h2 : (2 * X) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * X ^ (2 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) hX0.le
  have h3 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have h4 : (8 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    rw [← quarter_root]
    exact Real.rpow_le_rpow (by norm_num) hX (by norm_num)
  have h5 : X ^ (1 / 4 : ℝ) ≤ X ^ (17 / 60 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h6 : X ^ (19 / 20 : ℝ) = X ^ (17 / 60 : ℝ) * X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hX0]
    norm_num
  have hp : 0 < X ^ (2 / 3 : ℝ) := by positivity
  rw [h6]
  rw [h2] at h1
  nlinarith

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 η hη hηmax
  obtain ⟨C, hC, T₀, hT₀, big⟩ := h1 η hη
  let R : ℝ := max T₀ 8192
  have hRT : T₀ ≤ R := le_max_left _ _
  have hR8 : (8192 : ℝ) ≤ R := le_max_right _ _
  obtain ⟨M, hM⟩ := h2 (2 * R)
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hMM : M ≤ M' := le_max_left _ _
  refine ⟨C + M' * R + 1, by positivity, ?_⟩
  intro X hX Y hXY hYw
  have hX0 : 0 < X := by linarith
  have hwpos : 0 < X ^ (19 / 20 : ℝ) / 4 := by positivity
  have hwX : X ^ (19 / 20 : ℝ) / 4 ≤ X / 4 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by norm_num : (19 / 20 : ℝ) ≤ 1))
  have hXpow : 1 ≤ X ^ (19 / 20 + η) := Real.one_le_rpow (by linarith) (by positivity)
  have hYle : Y ≤ 2 * X := by linarith
  by_cases hbig : 4096 ≤ X ∧ T₀ ≤ Y
  · have key := width_ge hbig.1 hYle (by linarith)
    have hint := big Y hbig.2 (X ^ (19 / 20 : ℝ) / 4) key (by linarith)
    have hYη : Y ^ η ≤ 2 * X ^ η := by
      have a1 : Y ^ η ≤ (2 * X) ^ η := Real.rpow_le_rpow (by linarith) hYle hη.le
      have a2 : (2 * X) ^ η = (2 : ℝ) ^ η * X ^ η := Real.mul_rpow (by norm_num) hX0.le
      have a3 : (2 : ℝ) ^ η ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : η ≤ 1)
      have a4 : 0 ≤ X ^ η := by positivity
      rw [a2] at a1
      nlinarith
    have hsplit : X ^ (19 / 20 + η) = X ^ (19 / 20 : ℝ) * X ^ η := Real.rpow_add hX0 _ _
    have hw0 : 0 ≤ X ^ (19 / 20 : ℝ) := by positivity
    have hb : C * (X ^ (19 / 20 : ℝ) / 4) * Y ^ η ≤ C * X ^ (19 / 20 + η) := by
      rw [hsplit]
      have : (X ^ (19 / 20 : ℝ) / 4) * Y ^ η ≤ X ^ (19 / 20 : ℝ) * X ^ η := by
        have hXη : 0 ≤ X ^ η := by positivity
        nlinarith
      calc C * (X ^ (19 / 20 : ℝ) / 4) * Y ^ η = C * ((X ^ (19 / 20 : ℝ) / 4) * Y ^ η) := by ring
        _ ≤ C * (X ^ (19 / 20 : ℝ) * X ^ η) := mul_le_mul_of_nonneg_left this hC.le
    have hc : C * X ^ (19 / 20 + η) ≤ (C + M' * R + 1) * X ^ (19 / 20 + η) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have : 0 ≤ M' * R := mul_nonneg hM' (by linarith)
      linarith
    linarith
  · have hYR : Y ≤ R := by
      rcases not_and_or.mp hbig with h | h
      · push_neg at h
        linarith
      · push_neg at h
        linarith
    have hab : Y ≤ Y + X ^ (19 / 20 : ℝ) / 4 := by linarith
    have hmono : ∫ t in Y..(Y + X ^ (19 / 20 : ℝ) / 4),
        (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) ≤
        ∫ t in Y..(Y + X ^ (19 / 20 : ℝ) / 4), M' := by
      apply intervalIntegral.integral_mono_on hab
        (continuous_fourth.intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      have h0 : 0 ≤ t := by linarith [ht.1]
      have hle : t ≤ 2 * R := by linarith [ht.2]
      exact (hM t h0 hle).trans hMM
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : Y + X ^ (19 / 20 : ℝ) / 4 - Y ≤ R := by linarith
    have h1' : (Y + X ^ (19 / 20 : ℝ) / 4 - Y) * M' ≤ M' * R := by nlinarith
    have hMR : 0 ≤ M' * R := mul_nonneg hM' (by linarith)
    have hc : M' * R ≤ (C + M' * R + 1) * X ^ (19 / 20 + η) := by
      have : M' * R ≤ C + M' * R + 1 := by linarith
      nlinarith
    linarith

end

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
