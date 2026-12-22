import Mathlib

/-!
# Subsets of deficiency at least two never separate the Hilbert cube
Source: https://mathoverflow.net/questions/135393

The Hilbert cube is `Q = [0,1]^ℕ` inside `ℕ → ℝ` with the product topology. The asker
singles out, as the simplest example of a subset of `Q` with path-connected complement, the
subsets of deficiency at least 2, i.e. sets on which at least two coordinate projections are
constant. The claim below: if the coordinates `i ≠ j` are constant on `S` (no assumption on `S`
being closed, or on its dimension), then `Q \ S` is path-connected.
-/

namespace OMA.S_mo_135393

theorem main : ∀ (S : Set (ℕ → ℝ)) (i j : ℕ), i ≠ j → (∃ a : ℝ, ∀ x ∈ S, x i = a) →
    (∃ b : ℝ, ∀ x ∈ S, x j = b) →
    IsPathConnected (Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1) \ S) := by
  sorry

end OMA.S_mo_135393
