import Mathlib

/-!
# An extra jump in an ordered series of Heaviside steps

Source: https://mathoverflow.net/questions/392447

The question asks for other cases with `C ≠ 1` or similar pathologies.
We answer the latter by giving a right-continuous real function `f` with finite
left limits and a sequence of distinct points `x k` that lists exactly its
nonzero jumps, with sizes `a k`. The ordered series of Heaviside steps with
these prescribed jumps converges at every real `t` to
`f t + log 2` for positive `t` and `f t` otherwise. Thus the sum has an extra jump of size
`log 2` at zero, where `f` is continuous.
-/

open Filter Topology

namespace OMA.S_mo_392447

noncomputable def heaviside (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else 0

noncomputable def partialSum (x a : ℕ → ℝ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, a k * heaviside (t - x k)

/-- The function has the indicated left limit, and its right limit is its value. -/
def HasJump (f : ℝ → ℝ) (t j : ℝ) : Prop :=
  Tendsto f (𝓝[<] t) (𝓝 (f t - j)) ∧ Tendsto f (𝓝[>] t) (𝓝 (f t))

theorem main :
    ∃ (x a : ℕ → ℝ) (f : ℝ → ℝ),
      Function.Injective x ∧
      (∀ k, 0 < x k ∧ a k ≠ 0 ∧ HasJump f (x k) (a k)) ∧
      (∀ t ∉ Set.range x, ContinuousAt f t) ∧
      ∀ t, Tendsto (partialSum x a t) atTop (𝓝 (f t + if 0 < t then Real.log 2 else 0)) := by
  sorry

end OMA.S_mo_392447
