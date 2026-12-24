import Mathlib

/-!
The law of a sum of smooth maps is the addition push-forward of their joint law.
The coordinate push-forwards of that joint law are the original marginal laws.
Even for a probability measure on the plane and smooth real-valued maps, the
marginal laws alone do not determine the law of the sum.

Source: https://mathoverflow.net/questions/203006
-/

namespace OMA.S_mo_203006

open MeasureTheory

abbrev Coordinates (n : ℕ) := Fin n → ℝ

theorem main :
    (∀ (n m : ℕ), m < n → ∀ (μ : Measure (Coordinates n)) [IsProbabilityMeasure μ]
      (f g : Coordinates n → Coordinates m), ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g →
      let joint := μ.map (fun x => (f x, g x))
      joint.map Prod.fst = μ.map f ∧ joint.map Prod.snd = μ.map g ∧
        joint.map (fun z => z.1 + z.2) = μ.map (fun x => f x + g x)) ∧
    (∃ (μ : Measure (Coordinates 2)) (f g h : Coordinates 2 → ℝ),
      IsProbabilityMeasure μ ∧ ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ ContDiff ℝ ⊤ h ∧
        μ.map g = μ.map h ∧ μ.map (fun x => f x + g x) ≠ μ.map (fun x => f x + h x)) :=
  by sorry

end OMA.S_mo_203006
