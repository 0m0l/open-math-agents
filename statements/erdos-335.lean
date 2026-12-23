import Mathlib

/-!
# Erdős Problem 335: an instance of `d(A + B) = d(A) + d(B)`

Source: https://www.erdosproblems.com/335 ([ErGr80, p. 51])
Credit: @yhay81

Erdős Problem 335: let `d(A)` denote the density of `A ⊆ ℕ`; characterise those `A`, `B` with
positive density such that `d(A + B) = d(A) + d(B)`. The page describes one way this can
happen: `A` and `B` are the `n` whose fractional parts `{nθ}` lie in sets `X_A`, `X_B ⊆ ℝ/ℤ`
with `μ(X_A + X_B) = μ(X_A) + μ(X_B)`. This file states one explicit instance: for
`A = {n : n ≡ 0, 1 (mod 5)}` and `B = {n : n ≡ 0, 2 (mod 5)}`, both have density `2/5` and the
sumset `A + B = {a + b : a ∈ A, b ∈ B}` has density `4/5 = d(A) + d(B)`.

Conventions: `S ⊆ ℕ` has density `c` when `|S ∩ [0, n)| / n → c` as `n → ∞`
(`Set.ncard`, natural numbers from `0`); the sumset is `Set.image2 (· + ·) A B`.

Not stated here: the characterisation asked for (the page reports only a partial result).
-/

namespace OMA.S_erdos_335

open Filter Topology

/-- `S` has (natural) density `c`. -/
def HasDensity (S : Set ℕ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 c)

/-- `A = {n : n ≡ 0, 1 (mod 5)}`. -/
def A : Set ℕ := {n | n % 5 = 0 ∨ n % 5 = 1}

/-- `B = {n : n ≡ 0, 2 (mod 5)}`. -/
def B : Set ℕ := {n | n % 5 = 0 ∨ n % 5 = 2}

theorem main :
    HasDensity A (2 / 5) ∧ HasDensity B (2 / 5) ∧
      HasDensity (Set.image2 (· + ·) A B) (2 / 5 + 2 / 5) := by
  sorry

end OMA.S_erdos_335
