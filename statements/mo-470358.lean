import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Shifted convolution in arithmetic progressions

Source: https://mathoverflow.net/questions/470358 (Dr. Pi)
Credit: @cphysics2001

The source asks for an asymptotic without prescribing an error term. We use the
linear scale of the classical unrestricted sum: for each fixed progression the
sum is `c * X + o(X)`. The coefficient may vanish, as the source's discussion
observes. Integer endpoints suffice since the sum is constant between them.
-/

namespace OMA.S_mo_470358

open Filter Topology

/-- The number of ordered, signed integer pairs representing `n` as a sum of squares. -/
noncomputable def representations (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}

/-- The shifted convolution in residue class `a` modulo `q`, up to and including `X`. -/
noncomputable def correlation (q a X : ℕ) : ℕ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n % q = a),
    representations n * representations (n + 1)

theorem main : ∀ q : ℕ, 0 < q → ∀ a : Fin q, ∃ c : ℝ,
    Tendsto (fun X : ℕ => (correlation q a.val X : ℝ) / (X : ℝ)) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_470358
