import OMAStatements.S_mo_229385
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open OMA.S_mo_229385 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_229385.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ s scale i k
    constructor
    · unfold sobolevInner waveletBasis
      have hterm : ∀ m : ι,
          (2 : ℝ) ^ (2 * (scale m : ℝ) * s) * (Pi.single i (1 : ℝ) : ι → ℝ) m *
              (Pi.single k (1 : ℝ) : ι → ℝ) m =
            if m = i then (if i = k then (2 : ℝ) ^ (2 * (scale i : ℝ) * s) else 0) else 0 := by
        intro m
        by_cases hmi : m = i
        · subst hmi
          by_cases hik : m = k
          · subst hik; simp
          · simp [hik, Pi.single_eq_of_ne]
        · simp [hmi, Pi.single_eq_of_ne]
      simp_rw [hterm]
      exact tsum_ite_eq i _
    · unfold sobolevInner rescaledWavelet waveletBasis
      have hterm : ∀ m : ι,
          (2 : ℝ) ^ (2 * (scale m : ℝ) * s) *
              (((2 : ℝ) ^ (-((scale i : ℝ) * s)) • Pi.single i (1 : ℝ)) m) *
              (((2 : ℝ) ^ (-((scale k : ℝ) * s)) • Pi.single k (1 : ℝ)) m) =
            if m = i then (if i = k then 1 else 0) else 0 := by
        intro m
        by_cases hmi : m = i
        · subst hmi
          by_cases hik : m = k
          · subst hik
            simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hexp : 2 * (scale m : ℝ) * s + (-((scale m : ℝ) * s) + -((scale m : ℝ) * s)) = 0 := by
              ring
            rw [hexp, Real.rpow_zero]
          · simp [hik, Pi.single_eq_of_ne]
        · simp [hmi, Pi.single_eq_of_ne]
      simp_rw [hterm]
      exact tsum_ite_eq i _
  · intro X ι _ μ s scale c Ψ F hInt hNorm
    have hsq : ∀ x : X,
        (Real.sqrt (∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2)) ^ 2 =
          ∑ i ∈ F, ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2) * (Ψ i x) ^ 2 := by
      intro x
      have hnn : 0 ≤ ∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2 :=
        Finset.sum_nonneg (fun i _ =>
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _))
      rw [Real.sq_sqrt hnn]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    simp_rw [hsq]
    rw [integral_finsetSum F (fun i hi => (hInt i hi).const_mul _)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [integral_const_mul, hNorm i hi, mul_one]
  · intro X ι _ _ μ s scale c Ψ hMeas hNorm
    have hmeas_term : ∀ i : ι,
        Measurable (fun x : X =>
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2)) := by
      intro i
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.mul (hMeas i)).pow_const 2))
    rw [lintegral_tsum (fun i => (hmeas_term i).aemeasurable)]
    refine tsum_congr (fun i => ?_)
    have hrew : ∀ x : X,
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2) =
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2) *
            ENNReal.ofReal ((Ψ i x) ^ 2) := by
      intro x
      have h1 : (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2 =
          ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2) * (Ψ i x) ^ 2 := by ring
      rw [h1, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _))]
    simp_rw [hrew]
    have hmeas_sq : Measurable (fun x : X => ENNReal.ofReal ((Ψ i x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hMeas i).pow_const 2)
    rw [lintegral_const_mul _ hmeas_sq, hNorm i, mul_one]
