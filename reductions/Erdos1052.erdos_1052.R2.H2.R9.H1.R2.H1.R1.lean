import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1

/-- For each fixed powerful core there is a uniform bound on the
number of simple primes occurring in this exponent class. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p → S.card≤B

/-- Bounded-length products of successor ratios cannot follow a
strictly increasing sequence of required ratios indefinitely.
On a subsequence of fixed length, Dickson's lemma gives two sorted
tuples in coordinatewise increasing order. -/
def H2 : Prop :=
  ∀ (C D B : ℕ), 0<C → 0<D →
    {a : ℕ | ∃ S : Finset ℕ, S.card≤B ∧ (∀ p ∈ S, 0<p) ∧
      (2^a+1)*D*(∏ p ∈ S, (1+p)) = (2^a*C)*∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2.H1 := by
  intro bound finite c oc powerful
  obtain ⟨B, hB⟩ := bound c oc powerful
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have pos : 0<D := Finset.prod_pos fun q _ => by positivity
  apply (finite (2*c) D B (Nat.mul_pos (by decide) oc.pos) pos).subset
  rintro a ⟨⟨even, special⟩, cls, ha, S, size, sub, primes, eq⟩
  refine ⟨S, hB a S even special cls ha size sub primes eq,
    fun p hp => (primes p hp).1.pos, ?_⟩
  have split := FixedCoreOddLayers.sigma_power_two_times (by omega : 0<a) oc oc.pos.ne'
  dsimp only at split eq
  rw [split] at eq
  simpa only [D, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using eq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1
