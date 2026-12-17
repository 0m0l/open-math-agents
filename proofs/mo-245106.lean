import OMAStatements.S_mo_245106
import Mathlib

namespace OMA.P_mo_245106

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_245106
open scoped ENNReal NNReal Topology

noncomputable def fstep (x : State 1) : State 1 := fun i => x i + (1 + x i)⁻¹

theorem fstep_meas : Measurable fstep := by
  unfold fstep
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).add ((measurable_const.add (measurable_pi_apply i)).inv)

noncomputable def Kd : Kernel (State 1) (State 1) := Kernel.deterministic fstep fstep_meas

theorem Kd_apply (x : State 1) : Kd x = Measure.dirac (fstep x) := by
  simp [Kd, Kernel.deterministic_apply]

theorem radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  simp [radius, Real.sqrt_sq (NNReal.coe_nonneg _)]

theorem fstep_zero (x : State 1) : ((fstep x 0 : ℝ≥0) : ℝ) = (x 0 : ℝ) + (1 + (x 0 : ℝ))⁻¹ := by
  simp [fstep]

theorem radius_meas : Measurable (fun x : State 1 => ENNReal.ofReal (radius x)) := by
  have : (fun x : State 1 => ENNReal.ofReal (radius x)) =
      fun x : State 1 => ENNReal.ofReal ((x 0 : ℝ)) := by
    funext x; rw [radius_one]
  rw [this]
  exact ENNReal.measurable_ofReal.comp (measurable_coe_nnreal_real.comp (measurable_pi_apply 0))

noncomputable def pt (k : ℕ) : State 1 := fun _ => (2 : ℝ≥0) ^ (k + 1)

noncomputable def μ0 : Measure (State 1) :=
  Measure.sum (fun k : ℕ => ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ • Measure.dirac (pt k))

theorem half_sum : (∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹) = 1 := by
  have e : ∀ k : ℕ, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ = 2⁻¹ * (2⁻¹) ^ k := by
    intro k; rw [ENNReal.inv_pow, pow_succ]; ring
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : IsProbabilityMeasure μ0 := by
  constructor
  simp [μ0, Measure.sum_apply _ MeasurableSet.univ, half_sum]

theorem mean_μ0 : meanRadius μ0 = ∞ := by
  unfold meanRadius μ0
  rw [lintegral_sum_measure]
  have : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (radius x) ∂(((2 : ℝ≥0∞) ^ (k + 1))⁻¹ •
      Measure.dirac (pt k)) = 1 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac, radius_one]
    have : ENNReal.ofReal (((pt k 0 : ℝ≥0) : ℝ)) = (2 : ℝ≥0∞) ^ (k + 1) := by
      simp [pt]
    rw [this]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  simp_rw [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem mean_mono (ν : Measure (State 1)) : meanRadius ν ≤ meanRadius (ν.bind Kd) := by
  unfold meanRadius
  rw [Measure.lintegral_bind Kd.measurable.aemeasurable radius_meas.aemeasurable]
  apply lintegral_mono
  intro x
  simp only [Kd_apply]
  rw [lintegral_dirac]
  apply ENNReal.ofReal_le_ofReal
  rw [radius_one, radius_one, fstep_zero]
  have : 0 < (1 + (x 0 : ℝ))⁻¹ := by positivity
  linarith

theorem mean_top : ∀ n, meanRadius (lawAt Kd μ0 n) = ∞ := by
  intro n
  induction n with
  | zero => exact mean_μ0
  | succ n ih =>
    apply top_le_iff.1
    rw [← ih]
    exact mean_mono _

end OMA.P_mo_245106

open OMA.P_mo_245106 Filter MeasureTheory ProbabilityTheory OMA.S_mo_245106 in
open scoped ENNReal NNReal Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro H
  have hK : IsMarkovKernel Kd := by unfold Kd; infer_instance
  have h := H 1 Kd μ0 hK inferInstance
    (fun x => ⟨{fstep x}, by simp [Kd_apply]⟩)
    ⟨1, fun n => ae_of_all _ (fun x => by
      rw [Kd_apply, ae_dirac_eq]
      show stepDist x (fstep x) ≤ 1
      unfold stepDist
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [fstep_zero]
      have h0 : 0 ≤ (x 0 : ℝ) := NNReal.coe_nonneg _
      have h1 : ((x 0 : ℝ) + (1 + (x 0 : ℝ))⁻¹ - (x 0 : ℝ)) = (1 + (x 0 : ℝ))⁻¹ := by ring
      rw [h1, Real.sqrt_sq (by positivity)]
      apply inv_le_one_of_one_le₀
      linarith)⟩
    (fun x => by
      unfold drift
      rw [Kd_apply, integral_dirac, radius_one, radius_one, fstep_zero]
      have : 0 < (1 + (x 0 : ℝ))⁻¹ := by positivity
      linarith)
    (fun ε hε => ⟨ε⁻¹, fun x hx => by
      unfold drift
      rw [Kd_apply, integral_dirac, radius_one, radius_one, fstep_zero]
      rw [radius_one] at hx
      have h0 : 0 ≤ (x 0 : ℝ) := NNReal.coe_nonneg _
      have e : (x 0 : ℝ) + (1 + (x 0 : ℝ))⁻¹ - (x 0 : ℝ) = (1 + (x 0 : ℝ))⁻¹ := by ring
      rw [e]
      rw [inv_le_comm₀ (by positivity) hε]
      linarith⟩)
  simp only [mean_top] at h
  have h1 := (tendsto_order.1 h).2 1 one_pos
  have h2 : ∀ᶠ n : ℕ in atTop, (∞ : ℝ≥0∞) / (n : ℝ≥0∞) = ∞ := by
    filter_upwards with n
    exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  rw [hn2] at hn1
  exact absurd hn1 (not_lt.2 le_top)
