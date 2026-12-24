import OMAReductions.R_Dickson_generalized_twin_primes_R1

-- Reduction Dickson.generalized_twin_primes.R1.H2.R1 of step Dickson.generalized_twin_primes.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Product, Divisibility Residue-Count, and Odd-Parity Reduction of Generalized Twin Primes

For every positive gap `2 * m`, evaluates `∏ a ∈ {0, 2 * m}, (n + a) = n * (n + 2 * m)` and the
local residue count `({0, 2 * m}.image (· % p)).card = if p ∣ 2 * m then 1 else 2`, removes all
even summands from `Ioc N (2 * N)` (`N ≥ 2`), discretizes `δ` to `1 / (k + 1)`, and unfolds
`∃ᶠ N in atTop` into explicit cofinality above `max M 2`.
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_Dickson_generalized_twin_primes_R1_H2_R1

def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l k : ℕ, 0 < l ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (n + 2 * m)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2m : ℝ := ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) ∣ 2 * m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∀ M : ℕ, ∃ N : ℕ, max M 2 ≤ N ∧
      (S2m + 1 / ((k : ℝ) + 1)) * C N * log (N : ℝ) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) * w N n) →
  (∀ m : ℕ, 0 < m → ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let S : Finset ℕ := {0, 2 * m}
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2m : ℝ := ∏' p : Nat.Primes,
      (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∃ᶠ N : ℕ in atTop,
      (S2m + δ) * C N * log (N : ℝ) ≤
        ∑ n ∈ Ioc N (2 * N),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) * w N n)

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l k : ℕ, 0 < l ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ n * (n + 2 * m)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2m : ℝ := ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) ∣ 2 * m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∀ M : ℕ, ∃ N : ℕ, max M 2 ≤ N ∧
      (S2m + 1 / ((k : ℝ) + 1)) * C N * log (N : ℝ) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) * w N n

theorem main : H1 → H2 → OMA.R_Dickson_generalized_twin_primes_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Dickson_generalized_twin_primes_R1_H2_R1
