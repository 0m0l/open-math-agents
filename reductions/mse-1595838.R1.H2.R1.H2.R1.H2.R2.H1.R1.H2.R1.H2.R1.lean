import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the tail `381 < n` of consecutive Fibonacci totients `φ(F n) ≠ φ(F (n + 1))`
(with the size and valuation tests of the parent) at `n = 395`: `H1` is the finite
window `381 < n ≤ 395`, which needs only the factorizations of `F 382` through `F 396`
(all computed with PARI and checked by Lucas certificates in the kernel), and `H2` is the
remaining tail `395 < n`.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-- The finite window `381 < n ≤ 395`. -/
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
  ∀ n : ℕ, 381 < n → n ≤ 395 → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible n (n + 1) → valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- The tail `395 < n`. -/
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
  ∀ n : ℕ, 395 < n → (Nat.fib (n + 1)).totient < Nat.fib n →
    sizeCompatible n (n + 1) → valuationCompatible n (n + 1) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2] at h1 h2 ⊢
  intro n hn hb hs hv
  by_cases hle : n ≤ 395
  · exact h1 n hn hle hb hs hv
  · exact h2 n (by omega) hb hs hv

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
