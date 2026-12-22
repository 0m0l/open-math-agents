import Mathlib

/-!
# MathOverflow 346534: When the square root of integral operator becomes also integral operator (with continuous kernel)?

Source: https://mathoverflow.net/questions/346534
Credit: @YevhenDiachenko0

The question (Q1): `X` a compact metric space, `μ` a strictly positive Borel measure on `X`,
`T` a self-adjoint, compact, positive operator on `L²(X, μ)` given by a continuous kernel
`K : X × X → ℝ`, `T f(x) = ∫ K(x,y) f(y) dμ(y)`. Is the positive square root `T^{1/2}` also an
integral operator with some continuous kernel `K'`?

Conventions. `L²(X, μ)` is the real space `Lp ℝ 2 μ`; `μ` is a finite Borel measure that is
positive on nonempty open sets; `T.IsPositive` is Mathlib's notion (self-adjoint with
`⟪T f, f⟫ ≥ 0`). The square root is described by its defining property: `S` is positive and
`S ∘ S = T` (such `S` is unique). An operator `A` is the integral operator with kernel `k` when
`A f = (x ↦ ∫ k(x,y) f(y) dμ(y))` almost everywhere, for every `f`.
-/

namespace OMA.S_mo_346534

open MeasureTheory

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
      (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (K : X → X → ℝ),
      T.IsPositive → IsCompactOperator T → Continuous (fun p : X × X => K p.1 p.2) →
      (∀ f : Lp ℝ 2 μ, (T f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ) →
      ∀ S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, S.IsPositive → S ∘L S = T →
        ∃ K' : X → X → ℝ, Continuous (fun p : X × X => K' p.1 p.2) ∧
          ∀ f : Lp ℝ 2 μ, (S f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K' x y * f y ∂μ := by
  sorry

end OMA.S_mo_346534
