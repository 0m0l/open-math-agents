import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1

open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
open scoped BigOperators NumberField

/-- Effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for cubic and quartic
number fields (`degree = 3` or `degree = 4`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ),
    3 ≤ degree → degree ≤ 4 →
    ∀ (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
      ∃ φ : PolynomialInput 1 → PolynomialInput degree,
        Computable φ ∧
        ∀ input : PolynomialInput 1,
          ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
            ∃ x : Fin input.1 → ℤ,
              (input.2.map (fun monomial =>
                monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
          HasIntegralSolution basis (φ input)

/-- Effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for number fields of
degree at least `5`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ),
    5 ≤ degree →
    ∀ (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
      ∃ φ : PolynomialInput 1 → PolynomialInput degree,
        Computable φ ∧
        ∀ input : PolynomialInput 1,
          ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
            ∃ x : Fin input.1 → ℤ,
              (input.2.map (fun monomial =>
                monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
          HasIntegralSolution basis (φ input)

theorem main : H1 → H2 →
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1.H2 := by
  intro h34 h5 K _ _ degree hdeg3 basis
  by_cases h4 : degree ≤ 4
  · exact h34 K degree hdeg3 h4 basis
  · exact h5 K degree (by omega) basis

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1
