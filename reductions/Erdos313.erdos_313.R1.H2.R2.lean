import OMAReductions.R_Erdos313_erdos_313_R1

namespace OMA.R_Erdos313_erdos_313_R1_H2_R2

/-- Local congruences combine because the moduli are distinct primes. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) →
    (∏ p ∈ P, p) ∣ (∑ p ∈ P, ∏ q ∈ P.erase p, q) + 1

/-- Find unbounded products satisfying the local congruences with reciprocal
sum at most 3/2. The slack allows a uniform bound independent of the product. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ P : Finset ℕ, N ≤ (∏ p ∈ P, p) ∧ (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    2 * (∑ p ∈ P, ∏ q ∈ P.erase p, q) ≤ 3 * (∏ p ∈ P, p)

theorem local_to_global : H1 := by
  intro P hp h
  refine Finset.prod_primes_dvd _ (fun p hm => Nat.prime_iff.mp (hp p hm)) ?_
  intro p hm
  rw [← Finset.sum_erase_add _ _ hm, add_assoc]
  refine dvd_add (Finset.dvd_sum ?_) (h p hm)
  intro q hq
  exact Finset.dvd_prod_of_mem (fun r : ℕ => r)
    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hm⟩)

theorem main : H1 → H2 → OMA.R_Erdos313_erdos_313_R1.H2 := by
  intro h₁ h₂ N
  obtain ⟨P, hN, hp, hc, hb⟩ := h₂ (N + 3)
  refine ⟨P, by omega, hp, ?_⟩
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (h₁ P hp hc) (by omega)

end OMA.R_Erdos313_erdos_313_R1_H2_R2
