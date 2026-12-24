import OMAStatements.S_mo_123863
import Mathlib

open OMA.S_mo_123863

namespace OMA.R_mo_123863_R1

/-- Casos acotados: la afirmacion de clase numero uno para todo `n` con `1 ≤ n ≤ 40`,
el rango que la fuente de MathOverflow verifico computacionalmente (bajo GRH). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 40 →
    IsPrincipalIdealRing (NumberField.RingOfIntegers (K n))

/-- Caso general restante: la afirmacion de clase numero uno para todo `n` con `40 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n →
    IsPrincipalIdealRing (NumberField.RingOfIntegers (K n))

/-- Si se tienen los casos acotados `H1` y el caso general `H2`, entonces el conjunto de
enteros `n ≥ 1` con anillo de enteros de `K n` principal es infinito. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_123863.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  refine ⟨max a 40 + 1, ⟨by omega, ?_⟩, by omega⟩
  show IsPrincipalIdealRing (NumberField.RingOfIntegers (K (max a 40 + 1)))
  by_cases hle : max a 40 + 1 ≤ 40
  · exact h1 (max a 40 + 1) (by omega) hle
  · exact h2 (max a 40 + 1) (by omega)

end OMA.R_mo_123863_R1
