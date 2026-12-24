import OMAStatements.S_mo_245106
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Fab3
open OMA.S_mo_245106

noncomputable def f : State 1 → State 1 := fun x _ => x 0 + (1 + x 0)⁻¹

theorem f_meas : Measurable f := by
  unfold f
  refine measurable_pi_lambda _ fun _ => ?_
  exact (measurable_pi_apply 0).add ((measurable_const.add (measurable_pi_apply 0)).inv)

theorem radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  rw [radius, Fin.sum_univ_one, Real.sqrt_sq (NNReal.coe_nonneg _)]

theorem radius_meas : Measurable (radius : State 1 → ℝ) := by
  have : (radius : State 1 → ℝ) = fun x => (x 0 : ℝ) := funext radius_one
  rw [this]
  exact (measurable_pi_apply 0).coe_nnreal_real

theorem radius_f (x : State 1) : radius (f x) = radius x + (1 + (x 0 : ℝ))⁻¹ := by
  rw [radius_one, radius_one]; simp [f]

theorem stepDist_f (x : State 1) : stepDist x (f x) = (1 + (x 0 : ℝ))⁻¹ := by
  rw [stepDist, Fin.sum_univ_one]
  have h : ((f x 0 : ℝ) - (x 0 : ℝ)) = (1 + (x 0 : ℝ))⁻¹ := by simp [f]
  have h0 : (0 : ℝ) ≤ (1 + (x 0 : ℝ))⁻¹ := by
    have := (x 0).coe_nonneg; positivity
  rw [h, Real.sqrt_sq h0]

noncomputable def K : Kernel (State 1) (State 1) := Kernel.deterministic f f_meas

theorem K_apply (x : State 1) : K x = Measure.dirac (f x) :=
  Kernel.deterministic_apply f_meas x

instance : IsMarkovKernel K := by unfold K; infer_instance

theorem drift_K (x : State 1) : drift K x = (1 + (x 0 : ℝ))⁻¹ := by
  rw [drift, K_apply, integral_dirac, radius_f]; ring

noncomputable def pt (k : ℕ) : State 1 := fun _ => (2 : ℝ≥0) ^ (k + 1)

noncomputable def μ : Measure (State 1) :=
  Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (pt k)

theorem μ_prob : IsProbabilityMeasure μ := by
  constructor
  rw [μ, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem μ_mean : meanRadius μ = ⊤ := by
  rw [meanRadius, μ, lintegral_sum_measure]
  have h : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (radius x)
      ∂(((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (pt k)) = 1 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac, radius_one]
    simp only [pt, smul_eq_mul]
    rw [ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem mean_bind (ν : Measure (State 1)) : meanRadius ν ≤ meanRadius (ν.bind K) := by
  rw [meanRadius, meanRadius, Measure.lintegral_bind K.measurable.aemeasurable
    (radius_meas.ennreal_ofReal).aemeasurable]
  refine lintegral_mono fun x => ?_
  rw [K_apply, lintegral_dirac]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [radius_f]
  have h0 : (0 : ℝ) ≤ (1 + (x 0 : ℝ))⁻¹ := by
    have := (x 0).coe_nonneg; positivity
  linarith

theorem mean_top : ∀ n : ℕ, meanRadius (lawAt K μ n) = ⊤ := by
  intro n
  induction n with
  | zero => exact μ_mean
  | succ n ih =>
    have h := mean_bind (lawAt K μ n)
    rw [ih] at h
    exact top_le_iff.mp h

end Fab3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro h
  have ht := h 1 Fab3.K Fab3.μ inferInstance Fab3.μ_prob
    (fun x => ⟨{Fab3.f x}, by rw [Fab3.K_apply]; simp⟩)
    ⟨1, fun n => Filter.Eventually.of_forall fun x => by
      simp only [Fab3.K_apply, ae_dirac_eq, Filter.eventually_pure]
      rw [Fab3.stepDist_f]
      have := (x 0).coe_nonneg
      exact inv_le_one_of_one_le₀ (by linarith)⟩
    (fun x => by
      rw [Fab3.drift_K]
      have := (x 0).coe_nonneg
      positivity)
    (fun ε hε => ⟨1 / ε, fun x hx => by
      rw [Fab3.drift_K]
      rw [Fab3.radius_one, one_div] at hx
      have h0 := (x 0).coe_nonneg
      rw [inv_le_comm₀ (by linarith) hε]
      linarith⟩)
  have e : (fun n : ℕ => OMA.S_mo_245106.meanRadius (OMA.S_mo_245106.lawAt Fab3.K Fab3.μ n) /
      (n : ℝ≥0∞)) = fun _ => ⊤ := by
    funext n
    rw [Fab3.mean_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  rw [e] at ht
  exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
