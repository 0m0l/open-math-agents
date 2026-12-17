import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Symmetry of planar convex bodies of constant width and minimal area

Source: https://mathoverflow.net/questions/136061
Credit: @Midvoy

In the finite Fourier approximation of Bayen and Henrion, the width and
the upper bound on the degree are fixed in each minimization. The question
asks whether every minimizer has a cosine-only support function in suitable
coordinates, so the origin and the direction of angle zero may be chosen.
-/

namespace OMA.S_mo_136061

open MeasureTheory

/-- The support value in direction `θ`, using `o` as the origin. -/
noncomputable def supportAt (K : Set (ℝ × ℝ)) (o : ℝ × ℝ) (θ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ =>
    (p.1 - o.1) * Real.cos θ + (p.2 - o.2) * Real.sin θ) '' K)

/-- The planar convex bodies in the minimization at width `w` and degree bound `N`. -/
def Admissible (w : ℝ) (N : ℕ) (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  (∀ θ : ℝ, supportAt K 0 θ + supportAt K 0 (θ + Real.pi) = w) ∧
  ∃ a b : ℕ → ℝ, ∀ θ : ℝ, supportAt K 0 θ =
    ∑ j ∈ Finset.range (N + 1),
      (a j * Real.cos ((j : ℝ) * θ) + b j * Real.sin ((j : ℝ) * θ))

theorem main : ∀ (w : ℝ) (N : ℕ) (K : Set (ℝ × ℝ)),
    0 < w → Admissible w N K →
    (∀ L : Set (ℝ × ℝ), Admissible w N L → volume K ≤ volume L) →
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ) := by
  sorry

end OMA.S_mo_136061
