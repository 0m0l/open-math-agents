import OMAStatements.S_mo_180160
import Mathlib

open MeasureTheory ProbabilityTheory in
open scoped ENNReal unitInterval in
theorem mo180160_inner (N : ℕ) (p : unitInterval) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ j, ENNReal.ofReal (s ^ j) ∂(binomial N p) = ENNReal.ofReal ((1 - (p : ℝ) + (p : ℝ) * s) ^ N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _)
    (Filter.Eventually.of_forall fun j => pow_nonneg hs j)]
  congr 1
  rw [integral_binomial]
  have hI : Finset.Iic N = Finset.range (N + 1) := by
    ext k; simp [Nat.lt_succ_iff]
  rw [hI, show (1 - (p : ℝ) + (p : ℝ) * s) = (p : ℝ) * s + (1 - p) by ring, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_eq_mul]
  ring

open MeasureTheory ProbabilityTheory in
open scoped ENNReal unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro n p μ h0 hstep
  have hp0 : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have hoff : ∀ s : ℝ, 0 ≤ s → 0 ≤ OMA.S_mo_180160.offspring n p s := by
    intro s hs
    unfold OMA.S_mo_180160.offspring
    apply pow_nonneg
    nlinarith
  have key : ∀ i : ℕ, ∀ s : ℝ, 0 ≤ s →
      ∫⁻ k, ENNReal.ofReal (s ^ k) ∂(μ i) =
        ENNReal.ofReal ((OMA.S_mo_180160.offspring n p)^[i] s) := by
    intro i
    induction i with
    | zero =>
      intro s hs
      rw [h0, lintegral_dirac]
      simp
    | succ i ih =>
      intro s hs
      rw [hstep, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
      have e : ∀ k : ℕ, ∫⁻ j, ENNReal.ofReal (s ^ j) ∂(binomial (n * k) p) =
          ENNReal.ofReal ((OMA.S_mo_180160.offspring n p s) ^ k) := by
        intro k
        rw [mo180160_inner _ p s hs, OMA.S_mo_180160.offspring, ← pow_mul]
      simp_rw [e]
      rw [ih _ (hoff s hs), Function.iterate_succ_apply]
  intro i m s hs
  have hs0 : 0 ≤ s := by linarith
  have hsm : 0 < s ^ m := pow_pos (by linarith) m
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ i) (f := fun k : ℕ => ENNReal.ofReal (s ^ k))
    (measurable_of_countable _).aemeasurable (ENNReal.ofReal (s ^ m))
  rw [key i s hs0] at hmk
  have hsub : {k : ℕ | m ≤ k} ⊆ {k : ℕ | ENNReal.ofReal (s ^ m) ≤ ENNReal.ofReal (s ^ k)} := by
    intro k hk
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs.le hk)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp [hsm])) (Or.inl ENNReal.ofReal_ne_top)]
  calc μ i {k | m ≤ k} * ENNReal.ofReal (s ^ m)
      = ENNReal.ofReal (s ^ m) * μ i {k | m ≤ k} := mul_comm _ _
    _ ≤ ENNReal.ofReal (s ^ m) *
        μ i {k : ℕ | ENNReal.ofReal (s ^ m) ≤ ENNReal.ofReal (s ^ k)} := by
      gcongr
    _ ≤ _ := hmk
