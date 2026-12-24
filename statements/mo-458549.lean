import Mathlib

/-!
Source: https://mathoverflow.net/questions/458549
Credit: @Kay0k1

Conditional mod-two counting rule for a double cover. If rigid lifted triangles form a free deck involution with each downstairs triangle exactly one orbit, then six lifts give three downstairs triangles and odd count. Does not establish analytic rigidity or the pictured orbit data.
-/

namespace OMA.S_mo_458549

theorem main :
  ∀ (U D : Type) [Fintype U] [Fintype D] (p : U → D) (τ : U → U),
    Function.Surjective p → (∀ u, τ u ≠ u) →
    (∀ u v, p v = p u ↔ v = u ∨ v = τ u) →
    Fintype.card U = 2 * Fintype.card D ∧ (Fintype.card U = 6 → Odd (Fintype.card D)) := by
  sorry

end OMA.S_mo_458549
