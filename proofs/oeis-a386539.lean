import OMAStatements.S_oeis_a386539
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a386539

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386539.main) := by
  intro h
  let v : List Point := [(-3,-1),(-2,-2),(3,-2),(4,-1),(4,1),(2,3),(-1,3),(-3,1)]
  exact absurd (h 4 3 (by decide) (by decide) (1/2) (1/4) v (by
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel)
