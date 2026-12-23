import Mathlib

/-!
# Continuity of the Green function in the measure

Source: https://mathoverflow.net/questions/335807
Credit: @petepp2

Let `G` be a group and `S ⊆ G` a finite set generating `G` as a semigroup. For a finite measure
`μ : G → ℝ≥0` with support exactly `S`, let `G(μ) = ∑_{n ≥ 0} μ^{*n}(e)` (the Green function at the
identity), and let `P(S)^+` be the set of such `μ` with `G(μ) < ∞`, with the topology of pointwise
convergence. Is `μ ↦ G(μ)` continuous on `P(S)^+`?

Measures with support `S` are positive functions `S → ℝ`, and pointwise convergence is the product
topology on `S → ℝ`. The convolution power `μ^{*n}(e)` is the sum over words `s₁ ⋯ s_n = e` of
`μ(s₁) ⋯ μ(s_n)`. We state the positive answer: `G` is continuous on the set where it is finite.
-/

namespace OMA.S_mo_335807

open scoped Classical in
/-- `μ^{*n}(e)` for a measure with support `S`, given by weights `w : S → ℝ`. -/
noncomputable def convPowAtOne {G : Type} [Group G] {S : Finset G} (w : S → ℝ) (n : ℕ) : ℝ :=
  ∑ f : Fin n → S, if (List.ofFn fun i => ((f i : S) : G)).prod = 1 then ∏ i, w (f i) else 0

/-- The Green function `G(μ)`, valued in `[0, ∞]`. -/
noncomputable def green {G : Type} [Group G] {S : Finset G} (w : S → ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (convPowAtOne w n)

/-- MathOverflow 335807: the Green function is continuous on the positive weights where it is
finite. -/
theorem main : ∀ (G : Type) [Group G] (S : Finset G),
    Submonoid.closure (S : Set G) = ⊤ →
    ContinuousOn (fun w : S → ℝ => (green w).toReal) {w | (∀ s, 0 < w s) ∧ green w ≠ ⊤} := by
  sorry

end OMA.S_mo_335807
