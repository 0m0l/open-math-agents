import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1

/-!
# Prime divisors of a unitary perfect number

The unitary divisor sum shows that `1 + 2 ^ padicValNat 2 n` divides the odd part of `n`.
Every odd prime divisor of `1 + q ^ n.factorization q` for a prime `q ∣ n` divides `n`
and differs from `q`.
-/

namespace OMA.UnitaryPerfectFactors

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

lemma seed_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n := by
  let power := 2 ^ padicValNat 2 n
  have hpower : power ∣ n := pow_padicValNat_dvd
  have htwo : 2 ∣ power := dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)
  have hcop : (1 + power).Coprime power := by simp
  have hseed : 1 + power ∣ 2 * n := by
    simpa only [power, add_comm (2 ^ padicValNat 2 n) 1] using seed_dvd_two_mul hn ha
  have hdvd : 1 + power ∣ n := (hcop.of_dvd_right htwo).dvd_of_dvd_mul_left hseed
  apply hcop.dvd_of_dvd_mul_right
  rwa [Nat.div_mul_cancel hpower]

lemma odd_prime_closed {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 1 + q ^ n.factorization q) : r ∈ n.primeFactors.erase 2 ∧ r ≠ q := by
  have hqmem := Finset.mem_of_mem_erase hq
  have hfactor : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqmem
  have hrn := (hr.dvd_mul.mp (hd.trans hfactor)).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩, ?_⟩
  rintro rfl
  obtain ⟨hqprime, hqn, hn0⟩ := Nat.mem_primeFactors.mp hqmem
  have hpower := Nat.dvd_ordProj_of_dvd hn0 hqprime hqn
  exact hqprime.not_dvd_one ((Nat.dvd_add_iff_left hpower).mpr hd)

end OMA.UnitaryPerfectFactors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1.H2 := by
  intro n hn _ _ _ _ ha _ hsum _
  refine ⟨OMA.UnitaryPerfectFactors.seed_dvd_odd_part hn (by omega), ?_, ?_⟩
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hsum
  · intro q hq r hr hr2 hd
    exact OMA.UnitaryPerfectFactors.odd_prime_closed hn hq hr hr2 hd
