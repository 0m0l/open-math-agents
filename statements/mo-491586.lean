import Mathlib

/-!
# A Silver-type lemma

Source: https://mathoverflow.net/questions/491586 (Seba Thei, 2025-04-24; CC BY-SA).
Credit: @Toolbloxindex

Let $\mu$ be a singular cardinal of uncountable cofinality and let $\delta<\mu$ be a regular cardinal. Suppose that $$\{\gamma<\mu\mid\delta<\gamma\; \wedge\; \text{cof}(\mathcal{P}_{<\delta}(\gamma),\subseteq)\leq\gamma^+\}$$ is stationary. Then $\text{cof}(\mathcal{P}_{<\delta}(\mu),\subseteq)\leq\mu^+$.

Conventions: The parameters μ, δ and γ are Mathlib cardinals in one arbitrary universe.
Singular and regular cardinals use Mathlib's infinite-cardinal conventions. Uncountable
cofinality means that the ordinal cofinality of the initial ordinal of μ exceeds ℵ₀.
For a cardinal θ, subsets of θ are sets of elements of `θ.ord.ToType`. The subsets of
cardinality less than ν form a poset under inclusion, and `Order.cof` takes the least
cardinality of a cofinal subset of this poset. A superscript plus denotes the cardinal
successor `Order.succ`. Stationarity is Mathlib's `IsStationary` on the ordinals below
`μ.ord` with their inherited order. Each candidate γ is represented there by `γ.ord`.

Not stated here: nothing.
-/

namespace OMA.S_mo_491586

universe u

/-- The subsets of the initial ordinal of θ of cardinality strictly less than ν, ordered
by inclusion. -/
abbrev SmallSubsets (ν θ : Cardinal.{u}) : Type u :=
  {a : Set θ.ord.ToType // Cardinal.mk a < ν}

theorem main :
    ∀ (μ : Cardinal.{u}) (_ : μ.IsSingular) (_ : Cardinal.aleph0 < μ.ord.cof)
      (δ : Cardinal.{u}) (_ : δ < μ) (_ : δ.IsRegular),
      (IsStationary {α : Set.Iio μ.ord |
        ∃ γ : Cardinal.{u},
          γ.ord = α.val ∧ δ < γ ∧ Order.cof (SmallSubsets δ γ) ≤ Order.succ γ} →
        Order.cof (SmallSubsets δ μ) ≤ Order.succ μ) := by
  sorry

end OMA.S_mo_491586
