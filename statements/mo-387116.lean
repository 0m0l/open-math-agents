import Mathlib

namespace OMA.S_mo_387116

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (f g : Fin n → Rˣ),
      (∃ H : Fin n → (Polynomial R)ˣ,
        (∀ i, (H i : Polynomial R).eval 0 = (f i : R)) ∧
        (∀ i, (H i : Polynomial R).eval 1 = (g i : R))) ↔
      f = g := by
  sorry

end OMA.S_mo_387116
