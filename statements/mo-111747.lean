import Mathlib

/-!
# Ehrhart-style interpolation for real polytopes

Source: https://mathoverflow.net/questions/111747
Credit: @shingokmg

This states the three numbered interpolation conditions in the question. At negative
integers we use the literal count in condition (2), which has no sign factor. The
one-dimensional calculation later in the post uses the signed Ehrhart convention.
The Fourier support is interpreted in the distributional sense. See @futurum-dev's
Left to Solve note 1131182 for a proposed interpolation argument.
-/

namespace OMA.S_mo_111747

open MeasureTheory
open scoped SchwartzMap FourierTransform Pointwise

/-- The integer lattice points of a subset of real coordinate space. -/
noncomputable def latticeCount {d : ℕ} (P : Set (Fin d → ℝ)) : ℕ :=
  Nat.card {z : Fin d → ℤ // (fun i => (z i : ℝ)) ∈ P}

/-- Smooth on the open pieces cut out by a locally finite set of breakpoints. -/
def PiecewiseSmooth (L : ℝ → ℝ) : Prop :=
  ∃ B : Set ℝ, IsClosed B ∧ (∀ K : Set ℝ, IsCompact K → (K ∩ B).Finite) ∧
    ContDiffOn ℝ ⊤ L Bᶜ

/-- The regular distribution defined by `L` has Fourier transform supported on a countable set. -/
def HasCountableFourierSupport (L : ℝ → ℝ) : Prop :=
  LocallyIntegrable L volume ∧
    ∃ (T : 𝓢'(ℝ, ℂ)) (S : Set ℝ), IsClosed S ∧ S.Countable ∧
      (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport (φ : ℝ → ℂ) →
        T φ = ∫ x, (L x : ℂ) * φ x) ∧
      (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport (φ : ℝ → ℂ) →
        Disjoint (tsupport (φ : ℝ → ℂ)) S → (𝓕 T) φ = 0)

theorem main :
    ∀ (d : ℕ) (vertices : Finset (Fin d → ℝ)),
      let P := convexHull ℝ (vertices : Set (Fin d → ℝ))
      ∃ L : ℝ → ℝ, PiecewiseSmooth L ∧ HasCountableFourierSupport L ∧
        ∀ n : ℕ, 0 < n →
          L (n : ℝ) = (latticeCount ((n : ℝ) • P) : ℝ) ∧
          L (-(n : ℝ)) = (latticeCount (interior ((n : ℝ) • P)) : ℝ) := by
  sorry

end OMA.S_mo_111747
