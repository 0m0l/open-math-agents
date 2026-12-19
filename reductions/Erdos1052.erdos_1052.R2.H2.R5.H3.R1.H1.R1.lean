import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

/-- An even exponent prevents Mersenne primes from entering through the
power-of-two component. The remaining seed factors depend only on c. -/
def H1 : Prop :=
  ∀ a c : ℕ, 0 < a → Even a → Odd c → ∀ p : ℕ, p.Prime →
    ordCompl[2] (1 + p) = 1 →
    p ∣ (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) →
    p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))

/-- Count the Mersenne prime divisors supplied by the shifted factors
outside the fixed seed. The prime divisors can be read off their product. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      let D := ∏ q ∈ S, (1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * D = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      (D.primeFactors.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1.H1 := by
  intro seed shifts c hc powerful
  obtain ⟨B, hB⟩ := shifts c hc powerful
  let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hK : 0 < K := Finset.prod_pos fun q _ => by omega
  refine ⟨K.primeFactors.card + B, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI primes balance four
  let D := ∏ q ∈ S, (1 + q)
  let T := D.primeFactors.filter (fun p => ordCompl[2] (1 + p) = 1 ∧ ¬ p ∣ K)
  have hD : 0 < D := Finset.prod_pos fun q _ => by omega
  have hT : T.card ≤ B := hB a S ha hcard hI primes balance four
  have sub : S.filter (fun p => ordCompl[2] (1 + p) = 1) ⊆ K.primeFactors ∪ T := by
    intro p hp
    obtain ⟨hS, hM⟩ := Finset.mem_filter.mp hp
    have prime := (primes p hS).1
    by_cases hk : p ∣ K
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨prime, hk, hK.ne'⟩)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨prime, ?_, hD.ne'⟩, hM, hk⟩
    have hd : p ∣ (∏ q ∈ S, q) := Finset.dvd_prod_of_mem _ hS
    have rhs := hd.trans (dvd_mul_left (∏ q ∈ S, q) (2 * (2 ^ a * c)))
    rw [← balance] at rhs
    refine (prime.dvd_mul.mp rhs).resolve_left fun h => hk ?_
    apply seed a c (by omega) _ hc p prime hM h
    obtain ⟨k, rfl⟩ := four
    exact ⟨2 * k, by omega⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hT _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1
