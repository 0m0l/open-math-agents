import Mathlib

/-!
# Probability bound involving random, convex sets

For an arbitrary sub-sigma-algebra `F` and an `F`-measurable random vector `Z`,
MathOverflow question 304640 asks for a deterministic family of Borel sets whose
essential supremum of conditional probability discrepancies bounds the discrepancy
for the random halfspace with normal `Z`, for each real threshold almost surely.
It asks explicitly whether the family of all deterministic closed halfspaces works.
The answer is yes, so this family also witnesses the requested existence.
Source: https://mathoverflow.net/questions/304640

Here `diff` is the absolute difference of the conditional expectations of the
two event indicators, equivalent to the conditional probability discrepancy.
It is viewed in the extended nonnegative reals, which preserve the order on these
nonnegative values. `D z s` is this discrepancy for the deterministic halfspace
with normal `z` and threshold `s`. The first two conjuncts say that `B`, the
pointwise supremum over rational normals and thresholds, is the essential supremum
over all deterministic closed halfspaces: it is an almost-sure upper bound for
each real pair `(z, s)` and is almost surely below every such upper bound. The
last conjunct is the requested inequality for the random halfspace for each `t`.

The argument is ours. It uses regular conditional laws and rational halfspace
approximations that eventually agree at every point, including boundary points.
No posted answer was found.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace MeasureTheory

namespace OMA.S_mo_304640

theorem main : ∀ {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : MeasurableSpace Ω) (hF : F ≤ m₀) (d : ℕ)
    (X Y Z : Ω → EuclideanSpace ℝ (Fin d))
    (hX : @Measurable Ω (EuclideanSpace ℝ (Fin d)) m₀ inferInstance X)
    (hY : @Measurable Ω (EuclideanSpace ℝ (Fin d)) m₀ inferInstance Y)
    (hZ : @Measurable Ω (EuclideanSpace ℝ (Fin d)) F inferInstance Z),
    let diff (a b : Set Ω) (ω : Ω) : ℝ≥0∞ :=
      ENNReal.ofReal
        |(μ[a.indicator (fun _ => (1 : ℝ)) | F]) ω -
          (μ[b.indicator (fun _ => (1 : ℝ)) | F]) ω|
    let D (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :=
      diff {ω | ⟪X ω, z⟫_ℝ ≤ s} {ω | ⟪Y ω, z⟫_ℝ ≤ s}
    let B (ω : Ω) :=
      ⨆ q : (Fin d → ℚ) × ℚ,
        D (WithLp.toLp 2 (fun i => (q.1 i : ℝ))) (q.2 : ℝ) ω
    (∀ z s, D z s ≤ᵐ[μ] B) ∧
      (∀ g : Ω → ℝ≥0∞, (∀ z s, D z s ≤ᵐ[μ] g) → B ≤ᵐ[μ] g) ∧
      (∀ t : ℝ, diff {ω | ⟪X ω, Z ω⟫_ℝ ≤ t}
        {ω | ⟪Y ω, Z ω⟫_ℝ ≤ t} ≤ᵐ[μ] B) := by
  sorry

end OMA.S_mo_304640
