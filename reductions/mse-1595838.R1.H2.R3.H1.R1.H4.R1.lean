import OMAReductions.R_mse_1595838_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Large consecutive Fibonacci indices that pass the size and valuation tests.
Split at `n = 299`. In the window `189 < n ≤ 299`, a PARI factorization of every
`F n` with `n ≤ 300` shows that no index passes all three tests (49 indices pass the
totient bound, 35 also pass the size test, 0 pass the valuation test for `2, 3, 5, 7`).
So the window statement `H1` is a finite factorization check with vacuous hypotheses.
What is left: the tail `299 < n`.
-/

namespace OMA.R_mse_1595838_R1_H2_R3_H1_R1_H4_R1

open Finset

/-- The finite window `189 < n ≤ 299`. -/
def H1 : Prop :=
  let smallTotient (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), (1 - (p : ℚ)⁻¹)
  let sizeCompatible (n m : ℕ) : Prop :=
    let d : ℕ := if m % 2 = 1 then 4 else 2
    let b := Nat.fib m
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 29)).card
    (29 : ℚ) * smallTotient b ^ d ≤ (29 + (d : ℚ) * t) * smallTotient (Nat.fib n) ^ d
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  ∀ n : ℕ, 189 < n → n ≤ 299 → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible n (n + 1) → valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- The tail `299 < n`. -/
def H2 : Prop :=
  let smallTotient (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), (1 - (p : ℚ)⁻¹)
  let sizeCompatible (n m : ℕ) : Prop :=
    let d : ℕ := if m % 2 = 1 then 4 else 2
    let b := Nat.fib m
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 29)).card
    (29 : ℚ) * smallTotient b ^ d ≤ (29 + (d : ℚ) * t) * smallTotient (Nat.fib n) ^ d
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  ∀ n : ℕ, 299 < n → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible n (n + 1) → valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R3_H1_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_mse_1595838_R1_H2_R3_H1_R1.H4] at h1 h2 ⊢
  intro n hn
  by_cases hle : n ≤ 299
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_mse_1595838_R1_H2_R3_H1_R1_H4_R1
