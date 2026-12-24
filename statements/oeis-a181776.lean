import Mathlib

/-!
# A181776: the second iterate of Carmichael's lambda function
Source: https://oeis.org/A181776
The displayed almost-all asymptotic, with the positive sign in the exponent as given.
-/

namespace OMA.S_oeis_a181776
open Filter

noncomputable def carmichael (n : ℕ) : ℕ :=
  if n = 0 then 0 else Monoid.exponent (ZMod n)ˣ

noncomputable def countBelow (s : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (· ∈ s)).card

theorem main : ∃ (s : Set ℕ) (ε : ℕ → ℝ),
    Tendsto (fun N : ℕ => (countBelow s N : ℝ) / N) atTop (nhds 1) ∧
    Tendsto ε atTop (nhds 0) ∧
    ∀ n ∈ s, (carmichael (carmichael n) : ℝ) = (n : ℝ) *
      Real.exp ((1 + ε n) * (Real.log (Real.log n)) ^ 2 * Real.log (Real.log (Real.log n))) := by
  sorry

end OMA.S_oeis_a181776
