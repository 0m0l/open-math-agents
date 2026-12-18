import Mathlib

/-!
# MathOverflow 412500: Divisor-sum gcd of an odd perfect number

https://mathoverflow.net/questions/412500 asks whether the lower bound in
Dandapat–Hunsucker–Pomerance's Theorem 2 implies the stated gcd inequality
for the Euler factor and square part of an odd perfect number.
-/

namespace OMA.S_mo_412500

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def linkedCount {v : ℕ} (prime exponent : Fin v → ℕ) : ℕ :=
  (Finset.univ.filter fun i =>
    ∃ j : Fin v, j ≠ i ∧
      1 < Nat.gcd
        (sigma (prime i ^ (2 * exponent i) * prime j ^ (2 * exponent j)))
        (prime i * prime j)).card

theorem main :
    ∀ (v p k : ℕ) (prime exponent : Fin v → ℕ),
      Nat.Prime p → p % 4 = 1 → k % 4 = 1 →
      Function.Injective prime →
      (∀ i, Nat.Prime (prime i) ∧ Odd (prime i) ∧ prime i ≠ p ∧ 0 < exponent i) →
      let squarePart := ∏ i : Fin v, prime i ^ (2 * exponent i)
      let m := p ^ k * squarePart
      sigma m = 2 * m →
      (v : ℝ) + 1 - Real.log ((v : ℝ) + 1) / Real.log 2 ≤
        (linkedCount prime exponent : ℝ) →
      1 < Nat.gcd (sigma (p ^ k)) (sigma squarePart) := by
  sorry

end OMA.S_mo_412500
