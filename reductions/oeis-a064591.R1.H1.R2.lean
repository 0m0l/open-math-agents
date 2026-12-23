import OMAReductions.R_oeis_a064591_R1
import Mathlib

-- Reduction oeis-a064591.R1.H1.R2 of step oeis-a064591.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a064591_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.Perfect →
    ∃ p a s : ℕ,
      Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ Odd s ∧ Nat.Coprime p s ∧
      n = p ^ a * s ^ 2 ∧
      (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id = 2 * n

def H2 : Prop :=
  ∀ p s : ℕ, Nat.Prime p → p % 4 = 1 → Odd s → Nat.Coprime p s →
    (1 + p) * (Nat.divisors (s ^ 2)).sum id ≠ 2 * (p * s ^ 2)

def H3 : Prop :=
  ∀ p a s : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 5 ≤ a →
    Odd s → Nat.Coprime p s →
    (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id ≠
      2 * (p ^ a * s ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064591_R1.H1 := by
  intro heuler hone hlarge
  change ∀ n : ℕ, Odd n → ¬ n.Perfect
  intro n hnodd hnperfect
  rcases heuler n hnodd hnperfect with ⟨p, a, s, hp, hpmod, hamod, hs, hcop, hn, hsum⟩
  rw [hn] at hsum
  by_cases ha : a = 1
  · subst a
    have hgeom : (Finset.range (1 + 1)).sum (fun i => p ^ i) = 1 + p := by
      rw [Finset.sum_range_succ]
      have hfirst : (Finset.range 1).sum (fun i => p ^ i) = 1 := by
        change (Finset.range (0 + 1)).sum (fun i => p ^ i) = 1
        rw [Finset.sum_range_succ]
        simp
      rw [hfirst, pow_one]
    rw [hgeom, pow_one] at hsum
    exact hone p s hp hpmod hs hcop hsum
  · have habound : 5 ≤ a := by omega
    exact hlarge p a s hp hpmod hamod habound hs hcop hsum

end OMA.R_oeis_a064591_R1_H1_R2
