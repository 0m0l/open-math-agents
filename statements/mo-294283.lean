import Mathlib

/-!
Source: https://mathoverflow.net/questions/294283
Credit: @Kay0k1

Explicit nonabelian BG nerve coordinates: homogeneous simplices modulo simultaneous left translation correspond bijectively to normalized tuples via a chosen vertex. No stack realization theorem.
-/

namespace OMA.S_mo_294283

theorem main :
  ∀ (G : Type) [Group G] (n : ℕ),
    let q := fun (x : Option (Fin n) → G) (i : Fin n) => (x none)⁻¹ * x (some i)
    Function.Surjective q ∧ ∀ x y, q x = q y ↔ ∃ g : G, ∀ i, y i = g * x i := by
  sorry

end OMA.S_mo_294283
