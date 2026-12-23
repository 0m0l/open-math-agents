import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Order.WellFounded

/-!
# Labelled quotients of ordered groups and Lee distance

Source: https://mathoverflow.net/questions/75325 (Tobias Schlemmer, including both edits)
Credit: @samuelkahessay

Write π for the quotient map with kernel N. The action by left translation
is free. For each pair of representatives retain the relative translations
in N which realize the relation, including translations within an orbit.
This works simultaneously for the order, its cover relation, and any other
N-invariant binary relation. Forgetting labels gives the projected relation.

For the transversal question take shortest lifts for an integer length
(e.g. word length). One can compare each lift with the identity in the
original partial order, including the incomparable case. The resulting
distance is independent of ties. For ℤ modulo m with absolute value, this
is precisely the shortest-lift definition of the Lee distance.
-/

namespace OMA.S_mo_75325

variable {G Q : Type} [Group G] [Group Q]

def labels (π : G →* Q) (s : Q → G) (R : G → G → Prop) (a b : Q) : Set G :=
  {k | π k = 1 ∧ R (s a) (k * s b)}

def lee (L : G → ℕ) (s : Q → G) (a b : Q) : ℕ := L (s (a⁻¹ * b))

theorem main :
    ∀ (G Q : Type) [Group G] [Group Q] (π : G →* Q), Function.Surjective π →
    ∀ L : G → ℕ, (∀ g, L g = 0 ↔ g = 1) → (∀ g, L g⁻¹ = L g) →
    (∀ g h, L (g * h) ≤ L g + L h) →
    ∃ s : Q → G, (∀ a, π (s a) = a) ∧ (∀ g, L (s (π g)) ≤ L g) ∧
      (∀ R : G → G → Prop, (∀ k, π k = 1 → ∀ x y, R (k * x) (k * y) ↔ R x y) →
        (∀ a b, (∃ x y, π x = a ∧ π y = b ∧ R x y) ↔ (labels π s R a b).Nonempty) ∧
        (∀ a b u v, π u = 1 → π v = 1 →
          (R (u * s a) (v * s b) ↔ u⁻¹ * v ∈ labels π s R a b))) ∧
      (∀ a b, lee L s a b = 0 ↔ a = b) ∧
      (∀ a b, lee L s a b = lee L s b a) ∧
      (∀ a b c, lee L s a c ≤ lee L s a b + lee L s b c) ∧
      (∀ t : Q → G, (∀ a, π (t a) = a) → (∀ g, L (t (π g)) ≤ L g) → lee L t = lee L s) := by
  sorry

end OMA.S_mo_75325
