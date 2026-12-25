import Mathlib

/-!
Source: https://mathoverflow.net/questions/458380
Credit: @Kay0k1

Split two-character period model with supplied nonzero eigenperiods. For a single diagonal action, compute invariant coordinates over the fixed scalars, conjugated Frobenius and coordinatewise filtration membership. No construction from torsion lifts or general period ring.
-/

namespace OMA.S_mo_458380

theorem main :
  ∀ (B : Type) [Field B] (g φ : B →+* B) (a b u v α β : B),
    u ≠ 0 → v ≠ 0 → a*g u = u → b*g v = v → φ u = α*u → φ v = β*v →
    ∀ (x y : B) (F : Set B),
    (a*g x = x ∧ b*g y = y ↔ g (x/u) = x/u ∧ g (y/v) = y/v) ∧
    (φ x / u = α * φ (x/u) ∧ φ y / v = β * φ (y/v)) ∧
    ((x ∈ F ∧ y ∈ F) ↔ (x/u ∈ {z | z*u ∈ F} ∧ y/v ∈ {z | z*v ∈ F})) := by
  sorry

end OMA.S_mo_458380
