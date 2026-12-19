import OMAStatements.S_mo_452591

/-!
The 84-by-84 square from jvvk's MathOverflow answer has nine tiles, each
of width plus height 65. Divide all coordinates by 84.

Source: https://mathoverflow.net/a/515772
-/

open OMA.S_mo_452591

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_452591.main) := fun h =>
  h ⟨9, by decide, ![0, 15, 36, 36, 74, 15, 0, 31, 31] / 84, ![15, 36, 84, 74, 84, 74, 31, 74, 84] / 84,
    ![0, 0, 0, 17, 17, 44, 50, 50, 72] / 84, ![50, 44, 17, 44, 72, 50, 84, 72, 84] / 84,
    by unfold IsDissection; decide +kernel, by decide +kernel, by decide +kernel⟩
