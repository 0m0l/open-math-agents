import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2

/-- Three omitted Euler factors turn a relative deficit into a prime bound. -/
def H1 : Prop :=
  ∀ A B x p q D : ℕ, 0 < A → 0 < p → p ≤ q → p ≤ x+1 → 0 < x →
    (x+1)*A*(1+p)*(1+q) = x*B*p*q →
    B ≤ D*(B-A) → p ≤ 8*D

/-- Uniform relative deficit after deleting two distinct seed primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) → c ≠ 3^7*139^2 →
    ∃ D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ r ∈ b.primeFactors, (1+r^b.factorization r)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ r ∈ S, r.Prime ∧ ¬r ∣ b) →
      u*(∏ r ∈ S, (1+r)) = (2*b)*(∏ r ∈ S, r) →
      ∀ p ∈ S, ∀ q ∈ S, p < q → p ∣ 2^a+1 → q ∣ 2^a+1 →
        let T := (S.erase p).erase q
        let A := (∏ r ∈ c.primeFactors, (1+r^c.factorization r))*(∏ r ∈ T, (1+r))
        let B := 2*c*(∏ r ∈ T, r)
        B ≤ D*(B-A)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1.H1 := by
  intro bound gap c hc hpow hne
  obtain ⟨D, hD⟩ := gap c hc hpow hne
  refine ⟨8*D, ?_⟩
  intro a S
  dsimp only
  intro ha hs hsub hpr E p hp q hq hpq hpd hqd
  have hdef := hD a S ha hs hsub hpr E p hp q hq hpq hpd hqd
  apply bound _ _ (2^a) p q D _ (hpr p hp).1.pos hpq.le
    (Nat.le_of_dvd (by positivity) hpd) (by positivity) _ hdef
  · exact Nat.mul_pos (Finset.prod_pos fun _ _ => by positivity)
      (Finset.prod_pos fun _ _ => by positivity)
  · have hqm := Finset.mem_erase.mpr ⟨hpq.ne.symm, hq⟩
    rw [Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne',
      ← Finset.mul_prod_erase S (fun r : ℕ => 1+r) hp,
      ← Finset.mul_prod_erase S (fun r : ℕ => r) hp,
      ← Finset.mul_prod_erase (S.erase p) (fun r : ℕ => 1+r) hqm,
      ← Finset.mul_prod_erase (S.erase p) (fun r : ℕ => r) hqm] at E
    linear_combination E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R2
