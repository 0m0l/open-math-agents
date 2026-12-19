import Mathlib

/-! # Finding generalised Lyndon words
Source: https://mathoverflow.net/questions/40866 -/

namespace OMA.S_mo_40866

/-- The proposed orbit minimum need not exist, even for the one-generator,
no-relator group (the infinite cyclic group) and a two-letter alphabet
(one generator letter and its formal inverse). -/
theorem main :
    ∃ (ρ : Multiplicative ℤ →* Equiv.Perm (List (Fin 2))) (w : List (Fin 2)),
      ¬ ∃ u : List (Fin 2),
        (∃ g : Multiplicative ℤ, ρ g w = u) ∧
        ∀ v : List (Fin 2), (∃ g : Multiplicative ℤ, ρ g w = v) →
          v ≠ u → List.Lex (· < ·) u v := by
  sorry

end OMA.S_mo_40866
