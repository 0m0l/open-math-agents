import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R5.H1.R1.H2.R2.H2.R1.H3: for q in R the right side is q * M with q not
-- dividing M (q is an odd prime, q does not divide b, q is not another element of R, q /= p). So q
-- divides x * (1 + p) exactly once: q | 1 + p exactly when q does not divide x.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H3 := by
  show ∀ (x b p : ℕ) (R : Finset ℕ), (∀ r ∈ R, r.Prime ∧ ¬ r ∣ b ∧ r ≠ 2) →
    x * (1 + p) = ((2 * b) * ∏ r ∈ R, r) * p →
    p.Prime → p ∉ R → ∀ q ∈ R, q ∣ 1 + p ↔ ¬ q ∣ x
  intro x b p R hR heq hp hpR q hq
  obtain ⟨hqp, hqb, hq2⟩ := hR q hq
  have hsplit : ((2 * b) * ∏ r ∈ R, r) * p = q * (2 * b * (∏ r ∈ R.erase q, r) * p) := by
    rw [← Finset.mul_prod_erase R (fun r => r) hq]; ring
  have hqM : ¬ q ∣ 2 * b * (∏ r ∈ R.erase q, r) * p := by
    intro h
    rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h)
        · exact hqb h
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finset_prod_iff hqp.prime (fun r => r)).mp h
        have h3 : q = r :=
          (Nat.prime_dvd_prime_iff_eq hqp (hR r (Finset.mem_of_mem_erase hr)).1).mp hqr
        exact (Finset.ne_of_mem_erase hr) h3.symm
    · have h3 : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp h
      exact hpR (by rw [← h3]; exact hq)
  rw [hsplit] at heq
  constructor
  · intro h1 hx
    have h4 : q * q ∣ q * (2 * b * (∏ r ∈ R.erase q, r) * p) := by
      rw [← heq]; exact mul_dvd_mul hx h1
    exact hqM ((mul_dvd_mul_iff_left hqp.ne_zero).mp h4)
  · intro hx
    have h4 : q ∣ x * (1 + p) := by rw [heq]; exact dvd_mul_right _ _
    rcases (Nat.Prime.dvd_mul hqp).mp h4 with h | h
    · exact absurd h hx
    · exact h
