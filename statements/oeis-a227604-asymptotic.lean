import Mathlib

/-!
# Asymptotic formula for monotone lattice paths from {7}^n to {0}^n with arbitrary positive decrements

Source: https://oeis.org/A227604
Credit: @IamSteveV
-/

namespace OMA.S_oeis_a227604_asymptotic

open Filter Topology

/-- One step: decrease a single coordinate by a positive amount, leaving the rest unchanged. -/
def Step {n : ℕ} (p q : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, q i < p i ∧ ∀ j : Fin n, j ≠ i → q j = p j

/-- A monotone lattice path from `(7,…,7)` to `(0,…,0)` in `ℕⁿ`: a nonempty list of states,
starting at `(7,…,7)`, ending at `(0,…,0)`, consecutive states related by `Step`, with every
state along the path coordinatewise nondecreasing. -/
def IsMonoPath {n : ℕ} (l : List (Fin n → ℕ)) : Prop :=
  l.head? = some (fun _ => 7) ∧ l.getLast? = some (fun _ => 0) ∧
    List.IsChain Step l ∧ ∀ p ∈ l, Monotone p

/-- A227604(n): the number of such monotone lattice paths in `ℕⁿ`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {l : List (Fin n → ℕ) // IsMonoPath l}

/-- Kotesovec's asymptotic conjecture:
`a(n) ~ 2⁴·5²·7^(7n+85/2) / (6³⁷·π³·n²⁴)` as `n → ∞`. -/
theorem main :
    Tendsto (fun n : ℕ =>
        (a n : ℝ) /
          ((2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
            ((6 : ℝ) ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24)))
      atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a227604_asymptotic
