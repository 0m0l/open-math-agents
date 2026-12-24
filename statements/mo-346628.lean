import Mathlib

/-!
# An explicit simultaneous occupancy bound for uniform balls into bins

Don C asks how many independent uniform throws suffice for at least `k` of
`m` bins to contain at least `r` balls with probability at least `1 - δ`.
An outcome of `N` throws is a function from `Fin N` to `Fin m`. The uniform
distribution on these functions gives precisely the independent uniform draws.
Source: https://mathoverflow.net/questions/346628/
-/

namespace OMA.S_mo_346628

open Finset

/-- Number of balls that an outcome places in a given bin. -/
def load {m N : ℕ} (a : Fin N → Fin m) (b : Fin m) : ℕ :=
  (univ.filter fun i => a i = b).card

/-- Number of bins that contain the requested number of balls. -/
def occupied {m N : ℕ} (r : ℕ) (a : Fin N → Fin m) : ℕ :=
  (univ.filter fun b => r ≤ load a b).card

/-- Probability of reaching the target after independent uniform throws. -/
noncomputable def successProbability (m k r N : ℕ) : ℝ :=
  ((univ.filter fun a : Fin N → Fin m => k ≤ occupied r a).card : ℝ) / (m : ℝ) ^ N

/-- A sufficient number of throws, including its integer rounding. -/
noncomputable def sufficientThrows (m k r : ℕ) (δ : ℝ) : ℕ :=
  ⌈2 * (m : ℝ) * Real.log (((m : ℝ) * 2 ^ (r - 1)) /
    ((↑(m - k + 1) : ℝ) * δ))⌉₊

/-- For every admissible choice of the parameters, the displayed bound suffices. -/
theorem main : ∀ (m k r : ℕ) (δ : ℝ), 0 < m → k ≤ m → 0 < δ → δ < 1 →
    ∀ N : ℕ, sufficientThrows m k r δ ≤ N → 1 - δ ≤ successProbability m k r N := by
  sorry

end OMA.S_mo_346628
