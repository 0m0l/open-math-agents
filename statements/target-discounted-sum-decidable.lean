import Mathlib

/-!
# Is the target discounted-sum problem decidable?

Source: https://arxiv.org/abs/2511.22979
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_target_discounted_sum_decidable

/-- The TDS instance `(λ, a, b, t)` with `0 < λ < 1` has a solution: an infinite word `w ∈ {a, b}^ω`
(`true` for `a`, `false` for `b`) with `Σ_{i ≥ 0} w(i) λ^i = t`. -/
def TDS (x : ℚ × ℚ × ℚ × ℚ) : Prop :=
  0 < x.1 ∧ x.1 < 1 ∧ ∃ w : ℕ → Bool,
    HasSum (fun i : ℕ => ((if w i then x.2.1 else x.2.2.1 : ℚ) : ℝ) * (x.1 : ℝ) ^ i) (x.2.2.2 : ℝ)

/-- TDS is decidable: some algorithm decides, given rationals `λ ∈ (0, 1)`, `a`, `b`, `t`, whether such a
word exists (inputs with `λ ∉ (0, 1)` are rejected, which is decidable). -/
theorem main : ComputablePred TDS := by
  sorry

end OMA.S_target_discounted_sum_decidable
