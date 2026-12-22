import Mathlib

namespace OMA.S_mo_178994

abbrev Point (d : ℕ) := Fin d → ℝ

def hull {n d} (X : Fin n → Point d) : Set (Point d) :=
  {z | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ j, ∑ i, w i * X i j = z j}

noncomputable def linear {d} (u z : Point d) : ℝ := ∑ j, u j * z j

def faces {n d} (X : Fin n → Point d) : Set (Set (Point d)) :=
  {F | ∃ u : Point d, ∃ b : ℝ, (∀ z ∈ hull X, linear u z ≤ b) ∧
    F = {z ∈ hull X | linear u z = b}}

def patterns {n d} (X : Fin n → Point d) : Set (Set (Fin n)) :=
  {T | ∃ u : Point d, ∃ b : ℝ, (∀ i, linear u (X i) ≤ b) ∧
    ∀ i, i ∈ T ↔ linear u (X i) = b}

theorem main :
    ∀ (P : Type*) [PartialOrder P] (n d : ℕ),
      (∃ X : Fin n → Point d, Function.Injective X ∧
        (∀ i, {X i} ∈ faces X) ∧ Nonempty (P ≃o ↥(faces X))) ↔
      (∃ X : Fin n → Point d, (∀ i, {i} ∈ patterns X) ∧
        Nonempty (P ≃o ↥(patterns X))) := by sorry

end OMA.S_mo_178994
