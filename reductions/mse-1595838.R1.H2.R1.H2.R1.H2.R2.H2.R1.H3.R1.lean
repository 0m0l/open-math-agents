import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the tail `396 < n + k` at `n + k = 460`. `H1` is the finite window
`396 < n + k ≤ 460` with only the size hypothesis `φ(F (n + k)) < F n`: all of
`F 397` through `F 460` are factored, and that hypothesis forces `n` to lie within a few
indices of `n + k`. `H2` is the remaining tail `460 < n + k` with all hypotheses of the parent.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1

/-- The finite window `396 < n + k ≤ 460`. -/
def H1 : Prop := ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 396 < n + k → n + k ≤ 460 →
  (Nat.fib (n + k)).totient < Nat.fib n →
  (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The tail `460 < n + k`. -/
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
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 460 < n + k →
    2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
    (Nat.fib (n + k)).totient < Nat.fib n →
    sizeCompatible n (n + k) → valuationCompatible n (n + k) →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H2, OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1.H3] at h2 ⊢
  intro n k hn hk hkn hlo hgap hb hs hv
  by_cases hle : n + k ≤ 460
  · exact h1 n k hn hk hkn hlo hle hb
  · exact h2 n k hn hk hkn (by omega) hgap hb hs hv

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
