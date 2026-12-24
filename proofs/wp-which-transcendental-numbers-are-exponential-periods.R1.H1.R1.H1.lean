import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R1

-- Credit: @abulafia123

open MeasureTheory MvPolynomial

namespace RationalBox

lemma powerIntegral (a b : ℚ) (k : ℕ) :
    ∃ r : ℚ, (∫ x in Set.Icc (a : ℝ) (b : ℝ), x ^ k) = (r : ℝ) := by
  rcases le_or_gt (a : ℝ) (b : ℝ) with hab | hab
  · refine ⟨(b ^ (k + 1) - a ^ (k + 1)) / ((k : ℚ) + 1), ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]
    push_cast
    rfl
  · exact ⟨0, by simp [Set.Icc_eq_empty_of_lt hab]⟩

lemma polynomialIntegral {n : ℕ} (a b : Fin n → ℚ) (A : MvPolynomial (Fin n) ℚ) :
    Continuous (fun x : Fin n → ℝ => aeval x A) ∧
    ∃ r : ℚ, (∫ x in Set.Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ)),
      aeval x A) = (r : ℝ) := by
  induction A using MvPolynomial.induction_on' with
  | monomial d c =>
    have eval (x : Fin n → ℝ) :
        aeval x (monomial d c) = (c : ℝ) * ∏ i, x i ^ d i := by
      rw [aeval_monomial]
      exact congrArg ((c : ℝ) * ·)
        (Finsupp.prod_fintype d (fun i k => x i ^ k) (fun i => pow_zero _))
    simp only [eval]
    constructor
    · exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
        (continuous_apply i).pow (d i))
    · choose r hr using fun i => powerIntegral (a i) (b i) (d i)
      refine ⟨c * ∏ i, r i, ?_⟩
      rw [integral_const_mul, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
        integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ d i), Rat.cast_mul, Rat.cast_prod]
      simp_rw [hr]
  | add P Q hp hq =>
    obtain ⟨cp, p, ep⟩ := hp
    obtain ⟨cq, q, eq⟩ := hq
    simp only [map_add]
    refine ⟨cp.add cq, p + q, ?_⟩
    rw [integral_add cp.integrableOn_Icc cq.integrableOn_Icc, ep, eq, Rat.cast_add]

end RationalBox

theorem OMA.solution : OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H1_R1.H1 := by
  intro q _ hirr n _ a b A b₀ _ _ h
  obtain ⟨r, hr⟩ := (RationalBox.polynomialIntegral a b A).2
  simp only [aeval_C] at h
  rw [integral_div, hr] at h
  exact hirr ⟨r / b₀, by rw [Rat.cast_div]; exact h⟩
