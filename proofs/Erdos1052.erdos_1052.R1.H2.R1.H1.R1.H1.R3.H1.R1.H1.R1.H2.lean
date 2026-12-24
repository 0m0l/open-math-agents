import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R1.H1.R1.H2
-- Credit: @para1lel

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private lemma term_divides {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp

private lemma not_self {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ¬ p ∣ 1 + p ^ n.factorization p := by
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp hp
  rw [← Nat.dvd_add_iff_left (dvd_pow_self p (pr.factorization_pos_of_dvd nz d).ne')]
  exact pr.not_dvd_one

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro n hn _ _ ha
  have hv := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (hv.trans_ne (by omega)),hn.2.ne'⟩
  refine ⟨?_,?_,?_⟩
  · rw [← hv]
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr (not_self h2)).symm
    -- Cancel the extra 2 from the divisor sum, then the full power of 2 in n.
    apply (cop.pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
    exact cop.dvd_of_dvd_mul_left (term_divides hn h2)
  · have eq := congrArg (fun x : ℕ => x.factorization 2) (prod_eq_two_mul hn)
    rw [Nat.factorization_prod (by intro p _; positivity),Finsupp.finsetSum_apply,
      ← sum_erase_add _ _ h2,Nat.factorization_eq_zero_of_not_dvd (not_self h2),add_zero,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_eq_same,hv,add_comm] at eq
    simpa only [Nat.factorization_def _ Nat.prime_two] using eq.symm
  · intro q hq r pr ne d
    have hqn := (mem_erase.mp hq).2
    have dr := (pr.dvd_mul.mp (d.trans (term_divides hn hqn))).resolve_left
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    refine ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,dr,hn.2.ne'⟩⟩,?_⟩
    rintro rfl
    exact not_self hqn d
