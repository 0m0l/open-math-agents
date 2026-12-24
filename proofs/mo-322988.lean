import OMAStatements.S_mo_322988
import Mathlib

open MeasureTheory ProbabilityTheory

namespace MO322988Aux

open OMA.S_mo_322988

theorem part1 : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℤ → Ω → ℝ),
    IsProbabilityMeasure μ → (∀ t, MemLp (X t) 2 μ) →
    (∀ t, windowCovariance μ X t = windowCovariance μ X 0) →
    Toeplitz (windowCovariance μ X 0) := by
  intro Ω _ μ X _ _ hc i j k l hijkl
  have h1 := congrFun (congrFun (hc ((k.val : ℤ) - i.val)) i) j
  simp only [windowCovariance] at h1 ⊢
  rw [← h1]
  have e1 : (k.val : ℤ) - i.val + i.val = 0 + k.val := by omega
  have e2 : (k.val : ℤ) - i.val + j.val = 0 + l.val := by omega
  rw [e1, e2]

def Z (b : Bool) : ℝ := if b then 1 else -1

def X (t : ℤ) (b : Bool) : ℝ := if t = 2 then -Z b else Z b

noncomputable def μ : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure μ :=
  ⟨by
    rw [μ, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem integ (f : Bool → ℝ) : ∫ b, f b ∂μ = (f true + f false) / 2 := by
  simp only [μ, integral_smul_measure]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  simp
  ring

theorem cov_eq (f g : Bool → ℝ) : covariance f g μ =
    ((f true - (f true + f false) / 2) * (g true - (g true + g false) / 2) +
      (f false - (f true + f false) / 2) * (g false - (g true + g false) / 2)) / 2 := by
  unfold covariance
  simp only [integ]

theorem map_eq (t : ℤ) : μ.map (X t) = μ.map (X 0) := by
  by_cases ht : t = 2
  · have h0 : X 0 = Z := by funext b; simp [X]
    have h2 : X t = Z ∘ not := by
      funext b; cases b <;> simp [X, Z, ht]
    rw [h0, h2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    simp only [μ, Measure.map_smul, Measure.map_add _ _ Measurable.of_discrete]
    rw [Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete]
    simp [add_comm]
  · have : X t = X 0 := by funext b; simp [X, ht]
    rw [this]

end MO322988Aux

open MO322988Aux in
theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  refine ⟨part1, Bool, inferInstance, μ, X, 1, inferInstance, one_pos, ?_, ?_⟩
  · intro t
    refine ⟨MemLp.of_bound AEStronglyMeasurable.of_discrete 1 (ae_of_all _ fun b => ?_), ?_,
      map_eq t⟩
    · by_cases ht : t = 2 <;> cases b <;> simp [X, Z, ht]
    · rw [cov_eq]
      by_cases ht : t = 2 <;> simp [X, Z, ht]
  · intro hT
    have := hT 0 1 1 2 (by simp)
    simp only [OMA.S_mo_322988.windowCovariance] at this
    rw [cov_eq, cov_eq] at this
    simp [X, Z] at this
    norm_num at this
