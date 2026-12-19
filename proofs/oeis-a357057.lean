import OMAStatements.S_oeis_a357057
import Mathlib

open OMA.S_oeis_a357057 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357057.main) := by
  rintro ⟨m, p, hmono, -, h⟩
  have h1 : term 1 = 3 := by decide +kernel
  have h3 : term 3 = 3 := by decide +kernel
  have e0 : term 1 = p 0 := by
    have := (h 0).1
    simpa [blockStart, primeStart] using this
  have e1 : term 3 = p 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := (h 1).1
      simpa [blockStart, primeStart] using this
    · have := (h 0).2.2 0 (by omega)
      simpa [blockStart, primeStart] using this
  have hlt : p 0 < p 1 := hmono (by norm_num)
  omega
