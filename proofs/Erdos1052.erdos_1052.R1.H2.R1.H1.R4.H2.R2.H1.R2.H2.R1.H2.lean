import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1
import Mathlib

/-! The 2-adic balance and odd-prime divisibility consequences of the unitary-divisor product formula. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1.H2 := by
  intro n hn _ _ _ _ h10
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hprod : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) : f p ∣ 2 * n :=
    hprod ▸ Finset.dvd_prod_of_mem f hp
  have htwoFactor : f 2 = 1 + 2 ^ padicValNat 2 n := by
    simp only [f, Nat.factorization_def n Nat.prime_two]
  have hodd : Odd (1 + 2 ^ padicValNat 2 n) := by
    rw [add_comm]
    exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))).add_one
  refine ⟨?_, ?_, ?_⟩
  · have hdvd := hfactor 2 htwo
    rw [htwoFactor] at hdvd
    have hn_split : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    apply (hodd.coprime_two_right.pow_right (padicValNat 2 n)).dvd_of_dvd_mul_left
    rw [hn_split]
    exact hodd.coprime_two_right.dvd_of_dvd_mul_left hdvd
  · have hsplit : f 2 * (∏ p ∈ n.primeFactors.erase 2, f p) = 2 * n :=
      (Finset.mul_prod_erase n.primeFactors f htwo).trans hprod
    have hf0 (p : ℕ) : f p ≠ 0 := by simp [f]
    have hval (s : Finset ℕ) :
        padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using
        (Nat.factorization_prod_apply (p := 2) (S := s) (g := f)
          (fun p _ => hf0 p))
    have hbalance := congrArg (padicValNat 2) hsplit
    rw [padicValNat.mul (hf0 2) (Finset.prod_ne_zero_iff.mpr fun p _ => hf0 p),
      htwoFactor, padicValNat.eq_zero_of_not_dvd
        (Nat.prime_two.coprime_iff_not_dvd.mp hodd.coprime_two_left),
      zero_add, hval, padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hn0,
      padicValNat_self] at hbalance
    simpa only [f, Nat.add_comm 1 (padicValNat 2 n)] using hbalance.symm
  · intro q hq r hr hr2 hrd
    have hqn := (Finset.mem_erase.mp hq).2
    have hrn : r ∣ n :=
      ((hr.dvd_mul.mp (hrd.trans (hfactor q hqn))).resolve_left
        (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)))
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩, ?_⟩
    intro heq
    subst r
    have hqprime := Nat.prime_of_mem_primeFactors hqn
    have hqpow : q ∣ q ^ n.factorization q :=
      Nat.dvd_ordProj_of_dvd hn0 hqprime (Nat.dvd_of_mem_primeFactors hqn)
    exact hqprime.not_dvd_one (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hrd hqpow)
