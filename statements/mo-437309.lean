import Mathlib

/-!
# A bias for runs in Legendre symbols? (MathOverflow 437309)

Source: https://mathoverflow.net/questions/437309
Credit: Sudharsan Rajendiran

For an odd prime `p` let `R(p)` be the longest run (largest set of consecutive integers in
`{1, …, p-1}` that are all quadratic residues or all quadratic non-residues modulo `p`) of the
sequence of Legendre symbols `(1/p), (2/p), …, ((p-1)/p)`. Modelling this sequence by `p - 1`
fair coin tosses, the asker argues that `R(p)` should be about `log(p-1)/log 2`, so that
`(log 2 / n) ∑_{p ≤ n} R(p) → 1` as `n → ∞` (sum over odd primes `p ≤ n`), and asks whether the
observed slight deficit (the average is below `1` for the first few thousand `n`) is an artefact.
There is no answer on the thread. We state the limit the asker's heuristic predicts, i.e. that
the deficit is an artefact.

Conventions: for `1 ≤ a ≤ p - 1`, `(a/p) = 1` iff `a` is a square in `ZMod p`, so a run is a block
of consecutive `a` on which `IsSquare (a : ZMod p)` has constant truth value. The longest run is
the supremum of the lengths `L` of such blocks `{s, …, s + L - 1} ⊆ {1, …, p - 1}`.
-/

namespace OMA.S_mo_437309

open Filter

/-- `R(p)`: the length of the longest run of consecutive equal Legendre symbols in the sequence
`(1/p), …, ((p-1)/p)`. -/
noncomputable def longestRun (p : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ s : ℕ, 1 ≤ s ∧ s + L ≤ p ∧
    ∀ i < L, ∀ j < L, (IsSquare ((s + i : ℕ) : ZMod p) ↔ IsSquare ((s + j : ℕ) : ZMod p))}

open Classical in
/-- `(log 2 / n) ∑_{p ≤ n, p odd prime} R(p)`. -/
noncomputable def avgRun (n : ℕ) : ℝ :=
  Real.log 2 / n *
    ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2), (longestRun p : ℝ)

/-- The asker's heuristic prediction: `(log 2 / n) ∑_{odd primes p ≤ n} R(p) → 1`. -/
theorem main : Tendsto avgRun atTop (nhds 1) := by sorry

end OMA.S_mo_437309
