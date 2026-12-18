import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1
import Mathlib

/-!
The unitary-divisor product formula implies that each $1 + p^{v_p(n)}$ divides $2n$.
The factor for $p=2$ is odd when $v_2(n)>0$, and each odd prime divisor of any
such factor divides $n$ and differs from its base prime.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H2 := by
  intro n hn S _ _ _ _ _ ha _ _ _ _ hsum _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha0 : padicValNat 2 n ≠ 0 := by omega
  have hpow : 2 ^ padicValNat 2 n ∣ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  have htwo : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 ha0
  have htwo_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo.trans hpow, hn0⟩
  have hfactor_dvd (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  refine ⟨?_, ?_, ?_⟩
  · have hdvd := hfactor_dvd 2 htwo_mem
    rw [Nat.factorization_def n Nat.prime_two] at hdvd
    have hsplit : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow]
    rw [hsplit] at hdvd
    have hodd : Odd (1 + 2 ^ padicValNat 2 n) := by
      obtain ⟨k, hk⟩ := htwo
      exact ⟨k, by omega⟩
    exact (hodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left hdvd
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hsum
  · intro q hq r hr hr2 hrdvd
    have hq_mem := Finset.mem_of_mem_erase hq
    have hrn : r ∣ n := by
      have hdvd := hrdvd.trans (hfactor_dvd q hq_mem)
      exact (hr.dvd_mul.mp hdvd).resolve_left fun h =>
        hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩, ?_⟩
    intro heq
    subst r
    have hqpos := hr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
    have hqdvd : q ∣ q ^ n.factorization q := dvd_pow_self q hqpos.ne'
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left hqdvd).mpr hrdvd)
