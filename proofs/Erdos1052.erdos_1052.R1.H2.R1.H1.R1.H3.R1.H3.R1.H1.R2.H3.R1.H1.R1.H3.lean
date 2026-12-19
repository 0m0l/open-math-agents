import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H1_R1
import Mathlib


/-! The designated ternary supplier is 257, excluding a simple supplier below 113. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn S spec _ _ _ hw _ _ hq
  obtain ⟨w,hw,hw2,hws,hw3,hwlt⟩ := hw
  obtain ⟨q,_,_,_,_,hu,_,_,_,_,rfl⟩ := hq
  have hwp := Nat.prime_of_mem_primeFactors hw
  have hwv : n.factorization w = 1 := by
    have hlo := (hwp.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors hw)
    have hhi : ¬ 2 ≤ n.factorization w := fun h =>
      hws ((spec w).mpr ⟨hwp,hw2,(hwp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have heq := hu w hw (by omega) (by omega)
  omega
