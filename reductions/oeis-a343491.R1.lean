import OMAStatements.S_oeis_a343491
import Mathlib

open OMA.S_oeis_a343491

namespace OMA.R_oeis_a343491_R1

/-- Casos acotados verificables computacionalmente: todo `n < 17` admite una
representacion de `n!` como suma de tres numeros tetraedricos. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 17 → hasRepresentation n

/-- Caso general restante: todo `n ≥ 17` admite una representacion de `n!`
como suma de tres numeros tetraedricos. -/
def H2 : Prop :=
  ∀ n : ℕ, 17 ≤ n → hasRepresentation n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343491.main := by
  intro h1 h2
  have hall : ∀ n : ℕ, hasRepresentation n := by
    intro n
    by_cases hn : n < 17
    · exact h1 n hn
    · exact h2 n (by omega)
  have hempty : {n : ℕ | ¬ hasRepresentation n} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
    constructor
    · intro hn
      exact hn (hall n)
    · intro hf
      exact absurd hf (by simp)
  rw [hempty]
  exact Set.finite_empty

end OMA.R_oeis_a343491_R1
