import OMAStatements.S_oeis_a348263
import Mathlib
open OMA.S_oeis_a348263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348263.main) := by
  rintro ⟨o, -, h⟩
  have := o.le_sup (f := id) <| (h (2 ^ (o.sup id + 1))).2 ⟨GaloisField 2 (o.sup id + 1), inferInstance, inferInstance, GaloisField.card _ _ (by omega), ?_⟩
  · have := (o.sup id + 1).lt_two_pow_self; simp only [id] at *; omega
  rintro ⟨a, i, -, s, r, -, d, e⟩
  simp [Fin.sum_univ_three] at *
  absurd @i (0, 1) (2, 1)
  simp
  linear_combination r 0 + r 2 - d - e + CharTwo.add_self_eq_zero (a 1 1) - CharTwo.add_self_eq_zero (a 2 1)
