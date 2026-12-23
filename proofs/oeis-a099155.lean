import OMAStatements.S_oeis_a099155
import Mathlib

open OMA.S_oeis_a099155

/-- A snake of length 98 in the 8-cube: vertex `i` is the XOR of the bit flips given by the first `i`
base-8 digits of the number below. -/
def A099155s (i : Fin 99) (b : Fin 8) : Bool :=
  ((List.range i).foldl (fun c k => c ^^^ 2 ^ (30435682094829748483728773421576816526564607455159567745608745400825878130915050675974636 / 8 ^ k % 8)) 0).testBit b

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a099155.main) := fun h => by
  have : 98 ≤ a 8 := le_csSup ⟨256, fun l ⟨p, hp, _⟩ => by
    have := Fintype.card_le_of_injective p hp; simp at this; omega⟩
    ⟨A099155s, by unfold IsSnake QAdj Function.Injective; decide +kernel⟩
  omega
