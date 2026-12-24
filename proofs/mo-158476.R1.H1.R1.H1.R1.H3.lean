import OMAReductions.R_mo_158476_R1_H1_R1_H1_R1

/-!
Proof of `mo-158476.R1.H1.R1.H1.R1.H3`:
No even prime `p` satisfies `13 < p`, since `2` is the only even prime.
-/

theorem OMA.solution : OMA.R_mo_158476_R1_H1_R1_H1_R1.H3 := by
  intro p heven hp h13
  have hp2 : p = 2 := (Nat.Prime.even_iff hp).1 heven
  omega
