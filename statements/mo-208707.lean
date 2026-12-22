import Mathlib

/-!
# Hamming weights of projections of random fixed-weight vectors

The source asks for the probability that some sampled vector meets the bound
with some real `d > 1`. In `main` both witnesses belong to the event. The
samples are independent uniform draws with replacement from the fixed-weight
vectors. Nonintegral counts of coordinates, ones and samples are rounded down.
The exponent written `n/cd` is read as `n/(c*d)`.

Source: https://mathoverflow.net/questions/208707
-/

namespace OMA.S_mo_208707

open Filter Topology Finset

noncomputable def weight (n : ℕ) (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) - (n : ℝ)^s)⌋₊

noncomputable def block (n : ℕ) (c : ℝ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) / c)⌋₊

noncomputable def draws (n : ℕ) (t : ℝ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ)^t)⌋₊

noncomputable def threshold (n : ℕ) (c d : ℝ) : ℝ := (2 : ℝ) ^ ((n : ℝ) / (c*d))

/-- Number of `W`-element supports in `L` coordinates having `j` ones among
the first `M` coordinates. The probability sum uses this only for `j ≤ W`. -/
def ways (L W M j : ℕ) : ℕ := M.choose j * (L-M).choose (W-j)

/-- Probability of a projected weight satisfying `P` in one uniform draw. -/
noncomputable def singleProb (L W M : ℕ) (P : ℕ → Prop) : ℝ := by
  classical
  exact (∑ j ∈ (range (W+1)).filter P, (ways L W M j : ℝ)) / L.choose W

/-- Probability of at least one success in `r` independent draws. -/
noncomputable def anyProb (L W M r : ℕ) (P : ℕ → Prop) : ℝ :=
  1 - (1 - singleProb L W M P)^r

theorem main : ∀ s t c : ℝ, 0 < s → s < 1 → 0 < t → t < 1 → 1 < c →
    Tendsto (fun n : ℕ ↦ anyProb (2^n) (weight n s) (block n c) (draws n t)
      (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_208707
