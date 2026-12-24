import Mathlib

/-!
# The everywhere-in-the-second-space Return Times assertion

Source: https://mathoverflow.net/questions/246798

Let the two spaces be probability spaces and let the two operators be positive
Dunford–Schwartz operators. For every real (p > 1) and (X in L^p) on
the first space, the question asks for a measurable set of first-space points
of probability one, independent of the second system and of (Y). For every
(Y in L^{p/(p-1)}) on the second space and every pair in the product of that
set with the entire second space, the averages of ((T_1^k X)(x)(T_2^k Y)(y))
over (0 le k < n) are required to converge.

This is the literal pointwise requirement in the question. Pointwise values
are specified by representatives of the (L^p) iterates. In particular, the
formulation covers the actual iterates of a given measurable function under
a measure-preserving transformation, as in the question's Koopman formula.
-/

namespace OMA.S_mo_246798

open Filter MeasureTheory
open scoped ENNReal

/-- Positivity and the (L^r) contraction bounds, including (r=infty),
on the common (L^1) domain of a probability space. -/
structure PositiveDS {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  op : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ
  positive : ∀ f : Lp ℂ 1 μ,
    (∀ᵐ x ∂μ, (f x).im = 0 ∧ 0 ≤ (f x).re) →
    ∀ᵐ x ∂μ, (op f x).im = 0 ∧ 0 ≤ (op f x).re
  contractive : ∀ (r : ℝ≥0∞) (_ : 1 ≤ r) (f : Lp ℂ 1 μ),
    eLpNorm (op f : Ω → ℂ) r μ ≤ eLpNorm (f : Ω → ℂ) r μ

/-- The zeroth representative is the given pointwise function. For each
iterate, equality with the operator iterate holds almost everywhere. -/
def OrbitRep {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : PositiveDS μ) (X : Ω → ℂ) (F : ℕ → Ω → ℂ) : Prop :=
  ∃ hX : MemLp X 1 μ, F 0 = X ∧
    ∀ k : ℕ, F k =ᵐ[μ] ((T.op : Lp ℂ 1 μ → Lp ℂ 1 μ)^[k] (hX.toLp X) : Ω → ℂ)

theorem main :
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
      (T₁ : PositiveDS μ₁) (p : ℝ) (_ : 1 < p) (X : Ω₁ → ℂ)
      (_ : MemLp X (ENNReal.ofReal p) μ₁) (F : ℕ → Ω₁ → ℂ) (_ : OrbitRep T₁ X F),
    ∃ S : Set Ω₁, MeasurableSet S ∧ μ₁ S = 1 ∧
      ∀ (Ω₂ : Type) [MeasurableSpace Ω₂] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
        (T₂ : PositiveDS μ₂) (Y : Ω₂ → ℂ)
        (_ : MemLp Y (ENNReal.ofReal (p / (p - 1))) μ₂)
        (G : ℕ → Ω₂ → ℂ) (_ : OrbitRep T₂ Y G)
        (x : Ω₁) (_ : x ∈ S) (y : Ω₂),
      ∃ c : ℂ, Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.range n, F k x * G k y) / (n : ℂ)) atTop (nhds c) := by
  sorry

end OMA.S_mo_246798
