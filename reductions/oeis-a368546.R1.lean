import OMAStatements.S_oeis_a368546
import Mathlib

open OMA.S_oeis_a368546

namespace OMA.R_oeis_a368546_R1

/-- Casos acotados: unicidad de `(a, b)` para el miembro maximo `c` con `c ≤ 13`.
Es el tramo finito de la conjetura de unicidad de Markov, verificable por computo
exhaustivo sobre `a, b, a', b' ≤ 13`; las unicas ternas ordenadas son
`(1,1,1)`, `(1,1,2)`, `(1,2,5)` y `(1,5,13)`. -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a' ∧ b = b'

/-- Caso general restante: unicidad de `(a, b)` sujeta al mismo `c` cuando `13 < c`.
Es el corazon abierto de la conjetura de unicidad de Markov. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ, 13 < c → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a' ∧ b = b'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368546.main := by
  intro h1 h2 a b c a' b' hab hbc ha'b' hb'c hm hm'
  by_cases h : c ≤ 13
  · exact h1 a b c a' b' h hab hbc ha'b' hb'c hm hm'
  · exact h2 a b c a' b' (by omega) hab hbc ha'b' hb'c hm hm'

end OMA.R_oeis_a368546_R1
