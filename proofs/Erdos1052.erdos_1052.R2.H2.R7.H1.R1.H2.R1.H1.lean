import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H2_R1.H1 := by
  intro S d u v hS E p hp hpv hpu
  obtain ⟨pp, pd⟩ := hS p hp
  have hQ : ¬ p ∣ ∏ q ∈ S.erase p, q := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff pp.prime _).mp h
    have hqm := Finset.mem_erase.mp hq
    have := (Nat.prime_dvd_prime_iff_eq pp (hS q hqm.2).1).mp hpq
    exact hqm.1 this.symm
  have hprod : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S (fun q => q) hp).symm
  have h2 : p * p ∣ u * v := mul_dvd_mul hpu hpv
  rw [E, hprod, ← mul_assoc, mul_comm d p, mul_assoc] at h2
  have h3 := Nat.dvd_of_mul_dvd_mul_left pp.pos h2
  rcases pp.dvd_mul.mp h3 with h | h
  · exact pd h
  · exact hQ h
