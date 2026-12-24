import Mathlib

/-!
# Polynomial density without influential coalitions

Source: https://arxiv.org/abs/1409.3033
Credit: @SkylerIreland

For a Boolean function `f : {0,1}^n → {0,1}` and `S ⊆ [n]` write `Ω(S) = {0,1}^S`, let `μ` and
`μ_{[n]∖S}` be the uniform measures on `{0,1}^n` and `Ω([n] ∖ S)`, and let `E f = μ{x : f(x) = 1}`
and `I⁺_S(f) = μ_{[n]∖S}({u : ∃ v ∈ Ω(S), f(u, v) = 1}) - E f`.

Is it true that for every `α > 0` and every `0 < δ < 1/2` there exist `β > 0` and `N₀` such that
for every `n ≥ N₀` there is a Boolean function `f : {0,1}^n → {0,1}` with `n^(-β) < E f < 1/2`
and `I⁺_S(f) < α` for every `S ⊆ [n]` of cardinality at most `(1/2 - δ) n`?

Points of `{0,1}^n` are maps `Fin n → Bool`. The `μ_{[n]∖S}`-measure of a set of `u` that is read
off the coordinates outside `S` equals the proportion of points `x` of `{0,1}^n` whose
restriction to `[n] ∖ S` lies in it; that is how `I⁺` is computed below.
-/

namespace OMA.S_polynomial_density_without_influential_coalitions_p_0104

/-- `E f = μ{x : f x = 1}` for the uniform measure on `{0,1}^n`. -/
noncomputable def E {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → Bool => f x = true).card : ℝ) / 2 ^ n

/-- `I⁺_S(f) = μ_{[n]∖S}{u : ∃ v ∈ Ω(S), f(u, v) = 1} - E f`. -/
noncomputable def Iplus {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun x : Fin n → Bool =>
      ∃ y : Fin n → Bool, (∀ i, i ∉ S → y i = x i) ∧ f y = true).card : ℝ) / 2 ^ n - E f

theorem main : ∀ α δ : ℝ, 0 < α → 0 < δ → δ < 1 / 2 → ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n → ∃ f : (Fin n → Bool) → Bool,
      (n : ℝ) ^ (-β) < E f ∧ E f < 1 / 2 ∧
        ∀ S : Finset (Fin n), (S.card : ℝ) ≤ (1 / 2 - δ) * n → Iplus S f < α := by
  sorry

end OMA.S_polynomial_density_without_influential_coalitions_p_0104
