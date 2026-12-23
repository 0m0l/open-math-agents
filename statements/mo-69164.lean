import Mathlib

/-!
# Bounded solutions of the PDE `<g, Laplacian g> = <g, g>` are trivial
Source: https://mathoverflow.net/questions/69164
The asker considers a vector field `g = (g_1, ..., g_n)` with `<g, Δg> = <g, g>`, where `Δ` is the
componentwise Laplacian, and asks (C): what are the solutions when every `g_i` takes values in `[0,1]`?
Here the domain is real Euclidean space `ℝ^d` (any `d`, so also `ℂ^m` viewed as `ℝ^(2m)`), the
Laplacian of a function is the sum of its second derivatives along the coordinate axes, and `g_i` are
`C²`. Claim: the only solution with all `g_i` valued in `[0,1]` is `g = 0`.
-/

namespace OMA.S_mo_69164

/-- The Laplacian: sum over the coordinate directions of the second derivative along that axis. -/
noncomputable def lap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, iteratedDeriv 2 (fun t : ℝ => f (x + t • EuclideanSpace.single j (1 : ℝ))) 0

theorem main : ∀ (n d : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, ContDiff ℝ 2 (g i)) →
    (∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x, ∑ i, g i x * lap (g i) x = ∑ i, g i x ^ 2) →
    ∀ i x, g i x = 0 := by
  sorry

end OMA.S_mo_69164
