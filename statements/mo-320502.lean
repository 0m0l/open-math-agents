import Mathlib

/-!
# MO 320502: Pisot conjugates

Source: https://mathoverflow.net/questions/320502
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Informally: if a Pisot number in `(1, 2)` has very large degree, are all its other conjugates
very close to `1` in modulus? Formally: let `β_n ∈ (1, 2)` be a convergent sequence of Pisot
numbers, `d_n` the degree of `β_n` and `γ^(n)_1, …, γ^(n)_(d_n - 1)` the Galois conjugates of
`β_n` different from `β_n` (so `|γ^(n)_k| < 1`). Put `μ_n = min_k |γ^(n)_k|`. Is it true that
`μ_n → 1`? We state the affirmative answer.

Conventions:
* A Pisot number is a real algebraic integer `β > 1` all of whose conjugates other than `β`
  itself have modulus `< 1`. The conjugates are the complex roots of the minimal polynomial
  `minpoly ℤ β`, taken as `(minpoly ℤ β).aroots ℂ`; the degree is its `natDegree`.
* The question is about Pisot numbers of large degree (the informal version), so we assume
  `d_n → ∞`. (Without it a constant sequence would be a trivial counterexample; for a convergent
  sequence of pairwise distinct Pisot numbers in `(1, 2)` this holds automatically, since there
  are only finitely many of each degree.)
* `μ_n → 1` is stated without the minimum: for every `ε > 0`, for all large `n`, every conjugate
  `γ ≠ β_n` of `β_n` satisfies `|γ| > 1 - ε` (the upper bound `|γ| < 1` is part of being Pisot).
-/

namespace OMA.S_mo_320502

open Filter Topology Polynomial

/-- `β` is a Pisot number: a real algebraic integer `> 1` whose other conjugates lie in the
open unit disc. -/
def IsPisot (β : ℝ) : Prop :=
  1 < β ∧ IsIntegral ℤ β ∧
    ∀ z ∈ (minpoly ℤ β).aroots ℂ, z ≠ (β : ℂ) → ‖z‖ < 1

/-- For a convergent sequence of Pisot numbers in `(1, 2)` whose degrees tend to infinity, the
smallest modulus of the other conjugates tends to `1`. -/
theorem main : ∀ β : ℕ → ℝ, (∀ n, IsPisot (β n)) → (∀ n, β n ∈ Set.Ioo 1 2) →
    (∃ L : ℝ, Tendsto β atTop (𝓝 L)) →
    Tendsto (fun n => (minpoly ℤ (β n)).natDegree) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ z ∈ (minpoly ℤ (β n)).aroots ℂ, z ≠ (β n : ℂ) → 1 - ε < ‖z‖ := by
  sorry

end OMA.S_mo_320502
