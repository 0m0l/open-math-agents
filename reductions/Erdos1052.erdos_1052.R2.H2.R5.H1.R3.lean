import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-! For an odd exponent, group the simple prime divisors of the binary seed
by their exact multiplicative order for minus two. The fixed-core divisor
budget bounds the number of groups. Only the number of simple primes outside
the seed still needs a uniform bound.
Uses @jakubkrcmar's odd cyclotomic divisor estimate (#69270), normalized in #98906. -/
-- Credit: @Rexarrior, @jakubkrcmar, @ubuwaits

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R3

/-- A bound on the number of simple primes outside the seed suffices. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∀ L : ℕ, ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
    u*(∏ q ∈ S, (1+q)) = (2*b)*∏ q ∈ S, q →
    Odd a → (S.filter (fun q => ¬q ∣ 2^a+1)).card ≤ L → a ≤ A

/-- Bound the number of simple primes outside the seed for the odd branch. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*∏ q ∈ S, q →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l^(j+1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      (S.filter (fun q => ¬q ∣ 2^a+1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H1 := by
  intro finiteExponents nonseed c hc powerful
  obtain ⟨L,bound⟩ := nonseed c hc powerful
  obtain ⟨A,cap⟩ := finiteExponents c hc L
  exact ⟨A, fun a S ha hs sub hp bal odd budget =>
    cap a S hp bal odd (bound a S ha hs sub hp bal odd budget)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R3
