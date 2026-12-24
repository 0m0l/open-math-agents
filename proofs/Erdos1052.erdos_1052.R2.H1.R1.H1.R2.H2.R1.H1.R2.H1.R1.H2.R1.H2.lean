import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H2
  intro n hn q hq
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hsplit : (1 + q ^ n.factorization q) *
      ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqmem
  have hcop : Nat.Coprime (1 + q ^ n.factorization q) (q ^ n.factorization q) :=
    Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have h2n : q ^ n.factorization q ∣ 2 * n := Dvd.dvd.mul_left hdvd 2
  refine ⟨?_, ?_⟩
  · apply hcop.symm.dvd_of_dvd_mul_left
    rw [hsplit, hprod]
    exact h2n
  · have key : q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) = 2 * n := by
      rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
    apply hcop.dvd_of_dvd_mul_left
    rw [key, ← hprod, ← hsplit]
    exact Dvd.intro _ rfl
