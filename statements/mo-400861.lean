import Mathlib

open MeasureTheory

namespace OMA.S_mo_400861

theorem main :
    ∀ n : ℕ, 2 ≤ n →
    ∀ opt : (Fin n → Fin n → ℝ) → Fin n → ℝ,
    (∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j) →
    ∫⁻ A, ((Finset.univ.filter fun i =>
          opt (fun i j => if i < j then A i j else if j < i then -A j i else 0) i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1))
      < ∫⁻ A, ((Finset.univ.filter fun i => opt A i ≠ 0).card : ENNReal)
        ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)) := by
  sorry

end OMA.S_mo_400861
