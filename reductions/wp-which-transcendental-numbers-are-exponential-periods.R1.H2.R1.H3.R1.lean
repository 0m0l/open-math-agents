import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1

/-!
Splits `wp-which-transcendental-numbers-are-exponential-periods.R1.H2.R1.H3` (`2 ≤ n`) into
planar period integrals (`n = 2`) and higher-dimensional period integrals (`3 ≤ n`).
-/

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1_H3_R1

/-- Two-dimensional non-box-polynomial rational period integrals never equal `(q : ℝ) * exp 1`. -/
def H1 : Prop :=
  (∀ r : ℚ, IsPeriod (r : ℝ)) → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) * Real.exp 1) →
    ∀ (D : Set (Fin 2 → ℝ)) (A B : MvPolynomial (Fin 2) ℚ),
      IsRatSemialgebraic 2 D → B ≠ 0 →
      ¬ (∃ (a b : Fin 2 → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin 2 => (a i : ℝ)) (fun i : Fin 2 => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin 2 → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) * Real.exp 1

/-- Higher-dimensional (`3 ≤ n`) non-box-polynomial rational period integrals never equal `(q : ℝ) * exp 1`. -/
def H2 : Prop :=
  (∀ r : ℚ, IsPeriod (r : ℝ)) → ∀ (q : ℚ), q ≠ 0 → Irrational ((q : ℝ) * Real.exp 1) →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (D : Set (Fin n → ℝ)) (A B : MvPolynomial (Fin n) ℚ),
      IsRatSemialgebraic n D → B ≠ 0 →
      ¬ (∃ (a b : Fin n → ℚ) (b₀ : ℚ), b₀ ≠ 0 ∧
          D = Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)) ∧
          B = MvPolynomial.C b₀) →
      IntegrableOn (fun x : Fin n → ℝ => MvPolynomial.aeval x A / MvPolynomial.aeval x B) D volume →
      ∫ x in D, (MvPolynomial.aeval x A / MvPolynomial.aeval x B : ℝ) ≠ (q : ℝ) * Real.exp 1

theorem main : H1 → H2 →
    OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1.H3 := by
  intro h1 h2 hrat q hq hirr n hn D A B hsemi hB hnotbox hint
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 hrat q hq hirr D A B hsemi hB hnotbox hint
  · exact h2 hrat q hq hirr n (by omega) D A B hsemi hB hnotbox hint

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1_H3_R1
