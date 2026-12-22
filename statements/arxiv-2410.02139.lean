import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Conjugation by `σ = !![0, 1; t, 0]` normalizes the unipotent radical of the Iwahori subgroup

Source: https://arxiv.org/abs/2410.02139, Definition of the group `A` and the Remark right after
it (equation `conjunction_by_sigma`), Section 1 "Functional case" (Alexander Popkovich,
"Towards a categorical analogue of Gelfand-Kazhdan Theorem").

The paper works over `𝒦 = ℂ((t))` with `𝒪 = ℂ[[t]]`, where
`I⁰ = { !![1 + t a, b; t c, 1 + t d] : a, b, c, d ∈ 𝒪 }` and `σ = !![0, 1; t, 0]`. It notes that
`σ² = e` in `PGL₂(𝒦)`, and that
`σ !![1 + t a, b; t c, 1 + t d] σ⁻¹ = !![1 + t d, c; t b, 1 + t a]`, so `σ` normalizes `I⁰`.

Stated here for any field `K` (in place of `𝒦`), any subring `O` of `K` (in place of `𝒪`) and
any nonzero `t ∈ O`, with matrices `Matrix (Fin 2) (Fin 2) K`: `σ * σ = t • 1` (a scalar matrix,
hence `σ² = e` in `PGL₂(K)`), the displayed conjugation identity for all `a b c d ∈ K`, and that
conjugation by `σ` maps the set `I⁰` into itself.

Credit: @yhay81

Not stated here: the abstract's conjecture (a categorical analogue of the Gelfand-Kazhdan
theorem) and the construction of the group `A = I⁰ ⋊ ℤ/2ℤ` inside `PGL₂(𝒦)`.
-/

namespace OMA.S_arxiv_2410_02139

/-- The matrix `σ = !![0, 1; t, 0]`. -/
def sigma {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K := !![0, 1; t, 0]

/-- The set `I⁰ = { !![1 + t a, b; t c, 1 + t d] : a, b, c, d ∈ O }`. -/
def I0 {K : Type*} [Field K] (O : Subring K) (t : K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | ∃ a ∈ O, ∃ b ∈ O, ∃ c ∈ O, ∃ d ∈ O, M = !![1 + t * a, b; t * c, 1 + t * d]}

theorem main : ∀ (K : Type) [Field K] (O : Subring K) (t : K), t ∈ O → t ≠ 0 →
    sigma t * sigma t = t • (1 : Matrix (Fin 2) (Fin 2) K) ∧
    (∀ a b c d : K, sigma t * !![1 + t * a, b; t * c, 1 + t * d] * (sigma t)⁻¹ =
      !![1 + t * d, c; t * b, 1 + t * a]) ∧
    ∀ M ∈ I0 O t, sigma t * M * (sigma t)⁻¹ ∈ I0 O t := by
  sorry

end OMA.S_arxiv_2410_02139
