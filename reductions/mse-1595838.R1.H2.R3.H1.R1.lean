import OMAReductions.R_mse_1595838_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Consecutive Fibonacci totients. The window `8 < n ≤ 189` is a finite kernel check.
For larger `n`, `φ(F n) < F n`, so an equality forces `φ(F (n + 1)) < F n`. An equality
of Fibonacci totients also forces two necessary conditions: a size bound from the small
prime factors (primes above 29 dividing `F m` are spaced by `4` or `2`), and equal
exponents of `2, 3, 5, 7` in both totients. What is left: large consecutive indices that
pass all three tests.
-/

namespace OMA.R_mse_1595838_R1_H2_R3_H1_R1

open Finset

/-- The finite window `8 < n ≤ 189`. -/
def H1 : Prop := ∀ n : ℕ, 8 < n → n ≤ 189 →
  (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- Equal totients pass the small-prime size test. -/
def H2 : Prop :=
  let smallTotient (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), (1 - (p : ℚ)⁻¹)
  let sizeCompatible (n m : ℕ) : Prop :=
    let d : ℕ := if m % 2 = 1 then 4 else 2
    let b := Nat.fib m
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 29)).card
    (29 : ℚ) * smallTotient b ^ d ≤ (29 + (d : ℚ) * t) * smallTotient (Nat.fib n) ^ d
  ∀ n m : ℕ, (Nat.fib n).totient = (Nat.fib m).totient → sizeCompatible n m

/-- Equal totients have equal exponents of `2, 3, 5, 7`. -/
def H3 : Prop :=
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  ∀ n m : ℕ, 0 < n → 0 < m →
    (Nat.fib n).totient = (Nat.fib m).totient → valuationCompatible n m

/-- Large consecutive indices that pass the size and valuation tests. -/
def H4 : Prop :=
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
  ∀ n : ℕ, 189 < n → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible n (n + 1) → valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1595838_R1_H2_R3.H1 := by
  intro h1 h2 h3 h4 n hn heq
  by_cases hle : n ≤ 189
  · exact h1 n hn hle heq
  have hlarge : 1 < Nat.fib n :=
    (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega))
  have hlt := Nat.totient_lt _ hlarge
  have hb : (Nat.fib (n + 1)).totient < Nat.fib n := by omega
  exact h4 n (by omega) hb (h2 n (n + 1) heq) (h3 n (n + 1) (by omega) (by omega) heq) heq

end OMA.R_mse_1595838_R1_H2_R3_H1_R1
