import OMAStatements.S_mo_496970
import Mathlib


namespace OMA.P_mo_496970
open MeasureTheory Complex OMA.S_mo_496970

theorem term_nonneg (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    0 ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
  positivity

theorem term_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
      _ = 2 := by norm_num
  have h2 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem bdd (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range fun t : ℝ =>
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact term_le μ ν t

end OMA.P_mo_496970

open MeasureTheory Complex OMA.S_mo_496970 OMA.P_mo_496970 in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨fun μ ν => Real.iSup_nonneg (term_nonneg μ ν), ?_, ?_, ?_, ?_⟩
  · intro μ ν
    constructor
    · intro h
      have hcf : charFun (μ : Measure ℝ) = charFun (ν : Measure ℝ) := by
        funext t
        have h1 := le_ciSup (bdd μ ν) t
        unfold fourierDist at h
        rw [h] at h1
        have h2 := term_nonneg μ ν t
        have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) = 0 :=
          le_antisymm h1 h2
        rw [div_eq_zero_iff] at h3
        rcases h3 with h3 | h3
        · exact sub_eq_zero.mp (norm_eq_zero.mp h3)
        · exact absurd h3 (Real.exp_pos _).ne'
      exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hcf)
    · rintro rfl
      unfold fourierDist
      simp
  · intro μ ν
    unfold fourierDist
    simp_rw [norm_sub_rev]
  · intro μ ν ξ
    unfold fourierDist
    apply ciSup_le
    intro t
    have h1 := le_ciSup (bdd μ ν) t
    have h2 := le_ciSup (bdd ν ξ) t
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|)
        ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖
          + ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) := by
          gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add h1 h2
  · intro n C μ ν hn hC _ _ hT
    unfold fourierDist
    apply ciSup_le
    intro t
    have hf : DifferentiableOn ℂ (fun z : ℂ => cexp (t * z * I)) (Metric.ball 0 2) := by
      fun_prop
    have hK : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖cexp (t * z * I)‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hz' : ‖z‖ < 2 := by simpa using hz
      have : (t * z * I).re = -(t * z.im) := by simp [Complex.mul_re, Complex.mul_im]
      rw [this]
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : -(t * z.im) ≤ |t| * |z.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg t]
    have := hT _ _ hf hK
    rw [← charFun_apply_real, ← charFun_apply_real] at this
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact this
