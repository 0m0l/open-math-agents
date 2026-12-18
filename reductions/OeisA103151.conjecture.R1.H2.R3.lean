import OMAReductions.R_OeisA103151_conjecture_R1
import Mathlib

-- Reduction OeisA103151.conjecture.R1.H2.R3 of step OeisA103151.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA103151_conjecture_R1_H2_R3

/-- Find a representation with both primes different from `3` when neither candidate using `3` works. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (6 * k - 1) → ¬ Nat.Prime (3 * k + 1) →
    ∃ u v : ℕ, 2 * u + v + 1 = k ∧
      Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

/-- Any representation by two odd primes gives a positive count. -/
def H2 : Prop := by
  let count : ℕ → ℕ := by
    first
    | exact _root_.OMA.R_OeisA103151_conjecture_R1.a
    | exact _root_.OeisA103151.a
    | exact _root_.OMA.OeisA103151.a
    | exact _root_.OMA.OeisA103151_conjecture.a
    | exact a
  exact ∀ n p q : ℕ, 4 ≤ n → 3 ≤ p → 3 ≤ q →
    Nat.Prime p → Nat.Prime q → 2 * n + 1 = 2 * p + q → 1 ≤ count n

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1.H2 := by
  intro hPrimes hCount
  unfold H1 at hPrimes
  unfold H2 at hCount
  unfold OMA.R_OeisA103151_conjecture_R1.H2
  intro n hn hmod
  let k := n / 3
  have hn_eq : n = 3 * k + 2 := by
    dsimp [k]
    omega
  have hk : 1 ≤ k := by omega
  by_cases hq : Nat.Prime (6 * k - 1)
  · exact hCount n 3 (6 * k - 1) hn (by decide) (by omega)
      (by decide) hq (by omega)
  by_cases hp : Nat.Prime (3 * k + 1)
  · exact hCount n (3 * k + 1) 3 hn (by omega) (by decide)
      hp (by decide) (by omega)
  · obtain ⟨u, v, huv, hpu, hqv⟩ := hPrimes k hk hq hp
    have hv : 1 ≤ v := by
      by_contra! h
      have hv_zero : v = 0 := by omega
      subst v
      norm_num at hqv
    exact hCount n (6 * u + 5) (6 * v + 1) hn (by omega) (by omega)
      hpu hqv (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R3
