import OMAReductions.R_mo_432963_R1

namespace OMA.R_mo_432963_R1_H2_R1

open OMA.S_mo_432963 (IsTarskiPlane SegmentCircle CircleCircle)

/-- Countable non-Euclidean Tarski planes. -/
def H1 : Prop :=
  ∀ (P : Type) (B : P → P → P → Prop) (C : P → P → P → P → Prop),
    Countable P → IsTarskiPlane B C → SegmentCircle B C →
    (¬ ∃ e : P ≃ EuclideanSpace ℝ (Fin 2),
      (∀ x y z, B x y z ↔ Wbtw ℝ (e x) (e y) (e z)) ∧
      (∀ x y z w, C x y z w ↔ dist (e x) (e y) = dist (e z) (e w))) →
    CircleCircle B C

/-- Uncountable non-Euclidean Tarski planes. -/
def H2 : Prop :=
  ∀ (P : Type) (B : P → P → P → Prop) (C : P → P → P → P → Prop),
    ¬ Countable P → IsTarskiPlane B C → SegmentCircle B C →
    (¬ ∃ e : P ≃ EuclideanSpace ℝ (Fin 2),
      (∀ x y z, B x y z ↔ Wbtw ℝ (e x) (e y) (e z)) ∧
      (∀ x y z w, C x y z w ↔ dist (e x) (e y) = dist (e z) (e w))) →
    CircleCircle B C

theorem main : H1 → H2 → OMA.R_mo_432963_R1.H2 := by
  intro h1 h2 P B C hplane hseg hnot
  by_cases hc : Countable P
  · exact h1 P B C hc hplane hseg hnot
  · exact h2 P B C hc hplane hseg hnot

end OMA.R_mo_432963_R1_H2_R1
