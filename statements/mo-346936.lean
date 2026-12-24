import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gluing boundary-value relations of differential equations

Source: https://mathoverflow.net/questions/346936 (cheshircat).
Credit: @samuelkahessay

The mathematical question is whether sending an equation on a cobordism to
the relation between the C¹ restrictions of its solutions respects gluing,
and whether one can insist on classical smoothness across the cut. The
source leaves the class of equations and solutions open. We take real scalar
fields, continuous across the seam, with C¹ boundary traces. A local equation
specifies which germs of smooth solutions are allowed at each point. This
includes PDEs of any order and imposes no ellipticity assumption.

Realize the two cobordisms as closed pieces of the glued space, with their
common boundary parametrized by the middle object. The seam has measure
zero, as for the volume measure on a smooth cobordism. For the a.e. reading,
we keep C¹ traces on the cut and allow loss of smoothness there. The first
claim expresses composition of relations in precisely this setting. It
also applies to more general closed decompositions of charted spaces.

For the question about dispensing with the relaxation, the second claim
exhibits failure of composition even on cylinders over any nonempty smooth
boundary manifold, with the same smooth equation on both sides. The
classical equation used is ∂ₜ²u + u = 0. The interface records only the
value, as in the question, so normal derivatives need not match.
-/

namespace OMA.S_mo_346936

open MeasureTheory Filter Set
open scoped Topology Manifold ContDiff Real

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Trace (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X] :=
  {f : X → ℝ // ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) 1 f}

abbrev Law (P : Type) [TopologicalSpace P] :=
  (p : P) → Set (Germ (𝓝 p) ℝ)

def Satisfies {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {n : ℕ} {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ (Model (n + 1)) H)
    [ChartedSpace H P] (μ : Measure P)
    (D : Set P) (L : Law P) (u : P → ℝ) : Prop :=
  ∀ᵐ p ∂μ, p ∈ D → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u p ∧
    (u : Germ (𝓝 p) ℝ) ∈ L p

def TraceComposition (n : ℕ) : Prop :=
  ∀ (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ (Model (n + 1)) H)
    (P : Type) [TopologicalSpace P] [MeasurableSpace P] [ChartedSpace H P]
    (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace (Model n) X] [ChartedSpace (Model n) Y] [ChartedSpace (Model n) Z]
    (μ : Measure P) (D E : Set P) (L R : Law P) (s : X → P) (m : Y → P) (t : Z → P),
    IsClosed D → IsClosed E → D ∪ E = univ → μ (D ∩ E) = 0 →
    range s ⊆ D → range m = D ∩ E → range t ⊆ E →
    ∀ (f : Trace n X) (g : Trace n Z),
    (∃ w : P → ℝ, ContinuousOn w (D ∪ E) ∧
        Satisfies I μ D L w ∧ Satisfies I μ E R w ∧
        ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) 1 (w ∘ m) ∧ w ∘ s = f.val ∧ w ∘ t = g.val) ↔
    (∃ b : Trace n Y,
      (∃ u : P → ℝ, ContinuousOn u D ∧ Satisfies I μ D L u ∧
        u ∘ s = f.val ∧ u ∘ m = b.val) ∧
      (∃ v : P → ℝ, ContinuousOn v E ∧ Satisfies I μ E R v ∧
        v ∘ m = b.val ∧ v ∘ t = g.val))

/-- Classical cylinder solutions, written with their time derivative v.
We require continuity of both fields up to the two ends. -/
def Oscillator (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (a b : ℝ) (f g : Trace n M) : Prop :=
  ∃ u v : ℝ → M → ℝ,
    ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ) ∧
    (∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) 1 (u t)) ∧
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (v t x) t ∧
      HasDerivAt (fun r => v r x) (-u t x) t) ∧
    u a = f.val ∧ u b = g.val

def ClassicalObstruction (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] [Nonempty M],
    ∃ f b g : Trace n M, Oscillator n 0 (π / 2) f b ∧ Oscillator n (π / 2) π b g ∧
      ¬ Oscillator n 0 π f g

theorem main : ∀ n : ℕ, TraceComposition n ∧ ClassicalObstruction n := by
  sorry

end OMA.S_mo_346936
