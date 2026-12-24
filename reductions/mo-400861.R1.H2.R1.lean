import OMAReductions.R_mo_400861_R1

namespace OMA.R_mo_400861_R1_H2_R1

open MeasureTheory

/-- Base case (`n = 2`): random 2×2 asymmetric zero-sum games have expected support size `> 1`. -/
def H1 : Prop :=
  ∀ opt : (Fin 2 → Fin 2 → ℝ) → Fin 2 → ℝ,
    (∀ M : Fin 2 → Fin 2 → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin 2 → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin 2 → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j) →
    (2 : ENNReal) / 2 <
      ∫⁻ A, ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin 2 =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))

/-- Higher-dimension case (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ opt : (Fin n → Fin n → ℝ) → Fin n → ℝ,
    (∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j) →
    (n : ENNReal) / 2 <
      ∫⁻ A, ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))

theorem main : H1 → H2 → OMA.R_mo_400861_R1.H2 := by
  intro h1 h2 n hn opt hopt
  by_cases h2n : n = 2
  · subst h2n
    exact h1 opt hopt
  · exact h2 n (by omega) opt hopt

end OMA.R_mo_400861_R1_H2_R1
