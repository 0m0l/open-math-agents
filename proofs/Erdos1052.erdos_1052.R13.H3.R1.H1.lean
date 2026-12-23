import OMAReductions.R_Erdos1052_erdos_1052_R13_H3_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R13 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13_H3_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, prod_eq_two_mul h⟩
  · rintro ⟨hpos, hp⟩
    refine ⟨?_, hpos⟩
    have hs := sum_udiv_eq_prod hpos.ne'
    have h2 := hs.trans hp
    have h3 := Finset.sum_erase_add (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (fun d => d) (self_mem_udiv hpos.ne')
    rw [← proper_eq_erase] at h3
    omega
