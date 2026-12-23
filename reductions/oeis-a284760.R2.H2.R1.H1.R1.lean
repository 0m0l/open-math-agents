import OMAReductions.R_oeis_a284760_R2_H2_R1

-- Credit: @ddanila

namespace OMA.R_oeis_a284760_R2_H2_R1_H1_R1

open Nat Finset

/-- Quartic vanishing implies the local tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n →
    n^4 ∣ (∑ i ∈ Ico 1 n, i^(n - 2)) →
    ¬ 3 ∣ n ∧
      (∀ p : ℕ, p.Prime → p ∣ n →
        5 ≤ p ∧ (p : ℤ)^3 ∣ ∑ i ∈ range p, (i : ℤ)^(n - 3)) ∧
      (∀ p a t : ℕ, p.Prime → n = p^(a + 1) * t → 0 < t → t.Coprime p →
        ((p : ℤ)^(a + 1))^3 ∣ ∑ i ∈ range (p^(a + 1)), (i : ℤ)^(n - 3))

/-- Rule out simultaneous local vanishing when n has no aligned proper divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p^(2*d.factorization p)).totient]) →
    ¬ (¬ 3 ∣ n ∧
        (∀ p : ℕ, p.Prime → p ∣ n →
          5 ≤ p ∧ (p : ℤ)^3 ∣ ∑ i ∈ range p, (i : ℤ)^(n - 3)) ∧
        (∀ p a t : ℕ, p.Prime → n = p^(a + 1) * t → 0 < t → t.Coprime p →
          ((p : ℤ)^(a + 1))^3 ∣ ∑ i ∈ range (p^(a + 1)), (i : ℤ)^(n - 3)))

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1.H1 := by
  intro hlocal hexclude n hn ho hnone hd
  by_cases hn' : 7 ≤ n
  · exact hexclude n hn' ho hnone (hlocal n hn' ho hd)
  · obtain ⟨j, hj⟩ := ho
    have hsmall : n = 3 ∨ n = 5 := by omega
    rcases hsmall with rfl | rfl
    · exact (by decide : ¬ 3^4 ∣ ∑ i ∈ Ico 1 3, i^(3 - 2)) hd
    · exact (by decide : ¬ 5^4 ∣ ∑ i ∈ Ico 1 5, i^(5 - 2)) hd

end OMA.R_oeis_a284760_R2_H2_R1_H1_R1
