import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Mul

/-!
# `m Λ₁ = ∑_{k=1}^{m−1} k α_{m−k}` in type `A_{m−1}`

Source: https://arxiv.org/abs/1904.10491, Example in the Appendix, subsection "Cluster folding",
subsubsection "Extra Casimir elements of `𝒫_{G,S}`" (Alexander B. Goncharov and Linhui Shen,
"Quantum geometry of moduli spaces of local systems and representation theory"): for `G` of type
`A_{m−1}` with first fundamental weight `Λ₁`, `m Λ₁ = ∑_{k=1}^{m−1} k α_{m−k}`, the `α_j` being
the simple positive roots.

Conventions (the standard realization of the weights of `sl_m`): vectors are `Fin m → ℚ`; `e i`
is the `i`-th standard basis vector, `1 ≤ i ≤ m` (coordinate `i − 1`); the simple roots are
`α j = e j − e (j + 1)` for `1 ≤ j ≤ m − 1`; the first fundamental weight is
`Λ₁ = e 1 − (1/m)(e 1 + ⋯ + e m)`, the vector of the sum-zero hyperplane with
`⟨Λ₁, α j⟩ = δ_{1j}` (stated below as well, so the weight is pinned down).

Stated here: for `m ≥ 2`, (1) `∑ Λ₁ = 0` and `Λ₁ ⬝ᵥ α j = δ_{1j}` for `1 ≤ j ≤ m − 1`;
(2) `m • Λ₁ = ∑_{k ∈ [1, m−1]} k • α (m − k)`.

Credit: @yhay81

Not stated here: the consequence for the regular functions `Λ₁(ρ̃_t)` displayed after the
identity in the same example, and the abstract's results.
-/

namespace OMA.S_arxiv_1904_10491

/-- The standard basis vector `e i` (`1 ≤ i ≤ m`, coordinate `i − 1`); zero for other `i`. -/
def e {m : ℕ} (i : ℕ) : Fin m → ℚ := fun t => if t.val + 1 = i then 1 else 0

/-- The simple root `α j = e j − e (j + 1)`. -/
def alpha {m : ℕ} (j : ℕ) : Fin m → ℚ := e j - e (j + 1)

/-- The first fundamental weight `Λ₁ = e 1 − (1/m) ∑ e i`. -/
def Lambda1 (m : ℕ) : Fin m → ℚ := fun t => e 1 t - 1 / (m : ℚ)

theorem main : ∀ m : ℕ, 2 ≤ m →
    (∑ t, Lambda1 m t = 0 ∧
      ∀ j ∈ Finset.Icc 1 (m - 1), Lambda1 m ⬝ᵥ alpha j = if j = 1 then 1 else 0) ∧
    (m : ℚ) • Lambda1 m = ∑ k ∈ Finset.Icc 1 (m - 1), (k : ℚ) • alpha (m := m) (m - k) := by
  sorry

end OMA.S_arxiv_1904_10491
