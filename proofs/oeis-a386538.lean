import OMAStatements.S_oeis_a386538
import Mathlib.Tactic.NormNum

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386538.main) := by
  intro h
  exact absurd (h 7 (1/4) (1/8) [(-6, -3), (-3, -6), (3, -6), (5, -5), (7, -1), (7, 1),
    (6, 4), (4, 6), (1, 7), (-1, 7), (-3, 6), (-6, 3)]
    (fun _ hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel)
