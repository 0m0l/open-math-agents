import OMAReductions.R_mo_476702_R1

namespace OMA.R_mo_476702_R1_H1_R1

/-- Even case of `mo-476702.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 < n → ∀ p : ℕ, p.Prime → p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    n < 2 * p → (∑ k ∈ Finset.Icc 1 n, k.factorial).factorization p = 1

/-- Odd case of `mo-476702.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 < n → ∀ p : ℕ, p.Prime → p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    n < 2 * p → (∑ k ∈ Finset.Icc 1 n, k.factorial).factorization p = 1

theorem main : H1 → H2 → OMA.R_mo_476702_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mo_476702_R1_H1_R1
