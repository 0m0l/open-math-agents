import Mathlib

/-!
# Pettis versus Dunford integrability of operator-valued functions
Source: https://mathoverflow.net/questions/380464

Question 1 asks for a Dunford integrable map into bounded operators on a Hilbert
space which is not Pettis integrable. The answer is yes. On the naturals with
counting measure, take the sequence of one-coordinate orthogonal projections
on complex ℓ². Every continuous linear scalar test is integrable, but there is
no operator representing the full integral against all scalar tests. The statement
uses Mathlib's bounded linear maps and scalar integrals, with the Pettis condition
quantified over all measurable sets. Question 2, concerning arbitrary nonreflexive
spaces, is left open. There are no posted answers.
-/

namespace OMA.S_mo_380464

noncomputable abbrev Hilbert := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev Operators := Hilbert →L[ℂ] Hilbert

theorem main : ∃ f : ℕ → Operators,
    (∀ φ : Operators →L[ℂ] ℂ, MeasureTheory.Integrable (fun n => φ (f n)) .count) ∧
    ¬ (∀ s : Set ℕ, MeasurableSet s → ∃ T : Operators,
      ∀ φ : Operators →L[ℂ] ℂ,
        (∫ n in s, φ (f n) ∂MeasureTheory.Measure.count) = φ T) := by
  sorry

end OMA.S_mo_380464
