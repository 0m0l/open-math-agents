import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R2
-- Credit: @lennyRug
-- H1 := ∀ n : ℕ, 0 < n → n = 2 ^ padicValNat 2 n * ordCompl[2] n ∧ Odd (ordCompl[2] n)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R2.H1 := by
  intro n hn
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  refine ⟨?_, ?_⟩
  · rw [← hf]
    exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  · have h := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    exact Nat.odd_iff.2 (by omega)
