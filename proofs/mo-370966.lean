import OMAStatements.S_mo_370966
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory OMA.S_mo_370966
open scoped BigOperators NNReal

theorem OMA.solution : type_of% @OMA.S_mo_370966.main := by
  intro Ω S mΩ _ _ μ _ ℱ X κ _ f u m B hX hu hB p hp hmean n ε hn hε
  have hpm : Measurable p := hu.stronglyMeasurable.integral_kernel.measurable
  have hBp (s : S) : p s ∈ Set.Icc 0 (B : ℝ) := by
    have hi : Integrable u (κ s) :=
      Integrable.of_mem_Icc 0 B hu.aemeasurable (Filter.Eventually.of_forall hB)
    refine ⟨integral_nonneg (fun y => (hB y).1), ?_⟩
    simpa using integral_mono hi (integrable_const (B : ℝ)) (fun y => (hB y).2)
  let D := increment X u p
  let c : ℝ≥0 := (‖(B : ℝ) - (-(B : ℝ))‖₊ / 2) ^ 2
  let v (k : ℕ) : ℝ≥0 := if k = 0 then 0 else c
  have hD : StronglyAdapted ℱ D := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      exact ((hu.comp (hX (k + 1))).sub
        (hpm.comp ((hX k).mono (ℱ.mono (Nat.le_succ k)) le_rfl))).stronglyMeasurable
  have hDb (k : ℕ) (ω : Ω) : D (k + 1) ω ∈ Set.Icc (-(B : ℝ)) (B : ℝ) := by
    have h1 := hB (X (k + 1) ω)
    have h2 := hBp (X k ω)
    change -(B : ℝ) ≤ u (X (k + 1) ω) - p (X k ω) ∧
      u (X (k + 1) ω) - p (X k ω) ≤ B
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcond (k : ℕ) : HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (D (k + 1)) (v (k + 1)) μ := by
    have hmeas : Measurable (D (k + 1)) :=
      (hD (k + 1)).measurable.mono (ℱ.le (k + 1)) le_rfl
    change Kernel.HasSubgaussianMGF (D (k + 1)) (v (k + 1))
      (condExpKernel μ (ℱ k)) (μ.trim (ℱ.le k))
    simp only [v, Nat.succ_ne_zero, if_false]
    constructor
    · rw [condExpKernel_comp_trim (ℱ.le k)]
      intro t
      exact integrable_exp_mul_of_mem_Icc hmeas.aemeasurable
        (Filter.Eventually.of_forall (hDb k))
    · filter_upwards [hmean k] with ω hω
      exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas.aemeasurable
        (Filter.Eventually.of_forall (hDb k)) hω).mgf_le
  have h0 : HasSubgaussianMGF (D 0) (v 0) μ := by simp [D, increment, v]
  have htail := measure_sum_ge_le_of_hasCondSubgaussianMGF (μ := μ)
    hD h0 (n + 1) (fun k _ => hcond k)
    (ε := (n : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg n) hε)
  have hvar : (∑ k ∈ Finset.range (n + 1), v k) = (n : ℝ≥0) * c := by
    rw [Finset.sum_range_succ']
    simp [v, nsmul_eq_mul]
  have hc : (c : ℝ) = (B : ℝ) ^ 2 := by
    have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := NNReal.coe_nonneg B
    have hnonneg : 0 ≤ (B : ℝ) - -(B : ℝ) :=
      sub_nonneg.mpr (le_trans (neg_nonpos.mpr hBnonneg) hBnonneg)
    have hnorm : ‖(B : ℝ) - -(B : ℝ)‖ = (B : ℝ) * 2 := by
      calc
        _ = (B : ℝ) - -(B : ℝ) := Real.norm_of_nonneg hnonneg
        _ = _ := by ring
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, hnorm]
    ring
  rw [hvar, NNReal.coe_mul, NNReal.coe_natCast, hc, ← mul_assoc] at htail
  refine (measureReal_mono ?_).trans htail
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsum (r : ℕ) : (∑ k ∈ Finset.range (r + 1), D k ω) =
      (∑ k ∈ Finset.range r, (f (X k ω) - m)) + (u (X r ω) - u (X 0 ω)) := by
    induction r with
    | zero => simp [D, increment]
    | succ k ih =>
      rw [Finset.sum_range_succ (fun i => D i ω) (k + 1),
        Finset.sum_range_succ (fun i => f (X i ω) - m) k, ih]
      change _ + (u (X (k + 1) ω) - p (X k ω)) =
        _ + (f (X k ω) - m) + _
      rw [hp (X k ω)]
      ring
  have hω' := (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).1 hω
  rw [hsum n, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hmul : (m + ε + (B : ℝ) / n) * n = (n : ℝ) * m + n * ε + B := by
    field_simp
  rw [hmul] at hω'
  linarith [(hB (X n ω)).1, (hB (X 0 ω)).2]
