import OMAStatements.S_oeis_a291051

namespace OMA.R_oeis_a291051_R1

open OMA.S_oeis_a291051

private theorem convertPsi (n : ℕ) (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p)
    (eq : ∏ p ∈ s, (p+1) = n * ∏ p ∈ s, (p-1)) :
    ∃ k : ℕ, 1 ≤ k ∧ psi k = n * Nat.totient k := by
  let k := ∏ p ∈ s, p
  have pos : 0 < k := Finset.prod_pos fun p h => (pr p h).pos
  have fact : k.primeFactors = s := Nat.primeFactors_prod pr
  have phi := Nat.totient_mul_prod_primeFactors k
  rw [fact,mul_comm k.totient] at phi
  have val := Nat.eq_of_mul_eq_mul_left pos phi
  refine ⟨k,pos,?_⟩
  unfold psi
  rw [fact,eq,val,Nat.div_self pos,mul_one]


/-- Finite range proved by explicit prime lists, without computing totients by enumeration. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ k : ℕ, 1 ≤ k ∧ psi k = n * Nat.totient k

/-- The remaining problem on finite sets of primes.
Each prime may be used at most once. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧
    ∏ p ∈ s, (p+1) = n * ∏ p ∈ s, (p-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291051.main := by
  intro small large n hn
  rcases le_or_gt n 100 with le | lt
  · exact small n hn le
  obtain ⟨s,pr,eq⟩ := large n lt
  exact convertPsi n s pr eq

end OMA.R_oeis_a291051_R1
