import OMAStatements.S_oeis_a241299
import Mathlib

open OMA.S_oeis_a241299

namespace OMA.R_oeis_a241299_R1

/-! Caso de borde: para un digito `d` entre 1 y 9, la igualdad
`leadingDigit n = d` fuerza `n >= 1`, porque en `n = 0` la definicion
devuelve `0`.  Este es el unico punto donde el conjunto de densidad y su
version restringida a `n >= 1` podrian diferir. -/
def H1 : Prop :=
  ∀ (d n : Nat), d ∈ (Finset.Icc 1 9 : Finset Nat) → leadingDigit n = d → 1 ≤ n

/-- Caso general restante: la conjetura de Zipf para las densidades, escrita
sobre los enteros positivos. -/
def H2 : Prop :=
  ∀ d ∈ (Finset.Icc 1 9 : Finset Nat),
    HasDensity {n : Nat | 1 ≤ n ∧ leadingDigit n = d} (zipf d)

/-- `H1` elimina el unico punto de discrepancia (`n = 0`), de modo que la
conjetura completa se sigue del caso general `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241299.main := by
  intro h1 h2 d hd
  have hset : {n : Nat | leadingDigit n = d} =
      {n : Nat | 1 ≤ n ∧ leadingDigit n = d} := by
    ext n
    constructor
    · intro hn
      exact ⟨h1 d n hd hn, hn⟩
    · intro hn
      exact hn.2
  rw [hset]
  exact h2 d hd

end OMA.R_oeis_a241299_R1
