import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R2.H1 := by
  intro p a u v x hp h hv
  have hcop : Nat.Coprime (p ^ a) v :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hv)
  have hdvd : p ^ a ∣ u := hcop.dvd_of_dvd_mul_right ⟨x, h⟩
  obtain ⟨t, rfl⟩ := hdvd
  refine ⟨t, rfl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
  rw [← mul_assoc]
  exact h
