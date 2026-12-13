import Mathlib

/-!
# Variation of the harmonic projection under a changing metric

Source: https://mathoverflow.net/questions/321948

Question 2 asks whether the derivative of the harmonic projection maps the
orthogonal complement of the harmonic forms into itself. This counterexample
uses degree zero on the closed circle `ℝ / (2πℤ)`, where smooth functions are
represented by their `2π`-periodic lifts. Hodge projection preserves form
degree, so a counterexample in degree zero disproves the graded assertion.

For the metric `g = w² dx²` with `w > 0`, the Riemannian density is `w dx`.
On functions, the Laplace–Beltrami operator has coordinate expression
`w⁻¹ (f' / w)'` up to sign. Thus `Harmonic` gives its kernel and `pairing`
gives the metric-dependent `L²` pairing. A harmonic function whose residual
from the input is orthogonal to this kernel is the orthogonal projection.
The input is fixed across the metrics. The exact affine increment of its
projection identifies the derivative in the smooth-function topology.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_321948

noncomputable def period : ℝ := 2 * Real.pi

def SmoothCircle (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f period

/-- The zero set of the Laplace–Beltrami operator for `g = w² dx²`. -/
def Harmonic (w f : ℝ → ℝ) : Prop :=
  SmoothCircle f ∧ ∀ x, deriv (fun y => deriv f y / w y) x = 0

def MetricFamily (w : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry w) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (w t) period ∧ ∀ x, 0 < w t x

noncomputable def pairing (w u h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..period, u x * h x * w x

def HarmonicOrthogonal (w u : ℝ → ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Harmonic w h → pairing w u h = 0

/-- The orthogonal projection condition at the fixed input `u`. -/
def ProjectsHarmonically (w u p : ℝ → ℝ) : Prop :=
  Harmonic w p ∧ HarmonicOrthogonal w (fun x => u x - p x)

theorem main :
    ∃ (w : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t₀ : ℝ),
      MetricFamily w ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ SmoothCircle u ∧ SmoothCircle v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ProjectsHarmonically (w t) u (p t)) ∧
      (∀ t x, p t x - p t₀ x = (t - t₀) * v x) ∧
      (∀ x, HasDerivAt (fun t => p t x) (v x) t₀) ∧
      HarmonicOrthogonal (w t₀) u ∧ ¬ HarmonicOrthogonal (w t₀) v := by
  sorry

end OMA.S_mo_321948
