import Mathlib

open Asymptotics Filter
open scoped ENNReal

namespace OMA.S_mo_132973

private def goldbach : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

private noncomputable def primalityRadius (n : ℕ) : ℕ :=
  sInf {r : ℕ | r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime}

private noncomputable def maximumRadius (x : ℝ) : ℝ :=
  ↑((Finset.Icc 2 ⌊x⌋₊).sup primalityRadius)

private def negligibleRadius : Prop :=
  ∀ ε : ℝ, 0 < ε → maximumRadius =O[atTop] (fun x : ℝ => x ^ ε)

/-- Extended nonnegative reals include the possibility of an infinite limit inferior. -/
private noncomputable def lowerGap (k : ℕ) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ≥0∞))
    atTop

/-- MathOverflow 132973. Does Goldbach together with negligible fundamental
primality radii imply the O(k log k) bound on the limit inferior of k-step gaps? -/
theorem main : goldbach → negligibleRadius →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      lowerGap k ≤ ENNReal.ofReal (C * (k : ℝ) * Real.log k) := by
  sorry

end OMA.S_mo_132973
