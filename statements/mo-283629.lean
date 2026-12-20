import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
Precise version of the test for using a fixed flat differential expression.
Choose the atlas and the input and output bundle frames. In each frame use
the same model operator L. The condition on the atlas is equivariance on
smooth germs for the actual chart and frame changes (the structure group
may have to be reduced). Frames are recorded by their fiber identifications.
The transition formula below also works for nonlinear operators of any
order. Locality is the sole property of differentiation it needs. Smooth
changes of input charts and frames take smooth germs to smooth germs, and
a flat operator sending smooth sections to smooth sections continues to do
so in each frame by the realization formula.

We also compute the test explicitly for scalar directional derivatives:
the model direction must be transported by the Jacobian. In particular
a nonzero constant direction fails already under reflection. Thus one
must specify the allowed coordinates or extra structures. This test is
for the unchanged local formula, not for existence of a modified operator
with extra connection or curvature terms.
-/
namespace OMA.S_mo_283629
open Filter Topology
open scoped ContDiff

variable {M E V W ι : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {F H : M → Type}

def readIn (e : OpenPartialHomeomorph M E) (a : ∀ x, F x ≃ V)
    (s : ∀ x, F x) (u : E) : V := a (e.symm u) (s (e.symm u))

def writeIn (e : OpenPartialHomeomorph M E) (a : ∀ x, F x ≃ V)
    (f : E → V) (x : M) : F x := (a x).symm (f (e x))

def modelChange (e e' : OpenPartialHomeomorph M E) (a a' : ∀ x, F x ≃ V)
    (f : E → V) (u : E) : V :=
  a (e.symm u) ((a' (e.symm u)).symm (f (e' (e.symm u))))

def realizes (e : ι → OpenPartialHomeomorph M E)
    (a : ι → ∀ x, F x ≃ V) (b : ι → ∀ x, H x ≃ W)
    (L : (E → V) → E → W) : Prop :=
  ∃ D : (∀ x, F x) → ∀ x, H x,
    ∀ s i x, x ∈ (e i).source →
      ContDiffAt ℝ ∞ (readIn (e i) (a i) s) (e i x) →
        b i x (D s x) = L (readIn (e i) (a i) s) (e i x)

def covariant (e : ι → OpenPartialHomeomorph M E)
    (a : ι → ∀ x, F x ≃ V) (b : ι → ∀ x, H x ≃ W)
    (L : (E → V) → E → W) : Prop :=
  ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    ∀ f : E → V, ContDiffAt ℝ ∞ f (e j x) →
      L (modelChange (e i) (e j) (a i) (a j) f) (e i x) =
        b i x ((b j x).symm (L f (e j x)))

theorem main :
    (∀ (M E V W ι : Type) [TopologicalSpace M]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (F H : M → Type)
      (e : ι → OpenPartialHomeomorph M E)
      (a : ι → ∀ x, F x ≃ V) (b : ι → ∀ x, H x ≃ W)
      (L : (E → V) → E → W),
      (∀ x, ∃ i, x ∈ (e i).source) →
      (∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
        ∀ f : E → V, ContDiffAt ℝ ∞ f (e j x) →
          ContDiffAt ℝ ∞ (modelChange (e i) (e j) (a i) (a j) f) (e i x)) →
      (∀ u : E, ∀ f g : E → V, f =ᶠ[𝓝 u] g → L f u = L g u) →
      (realizes e a b L ↔ covariant e a b L)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (φ : E → E) (x v w : E), DifferentiableAt ℝ φ x →
      ((∀ f : E → ℝ, ContDiffAt ℝ ∞ f (φ x) →
          fderiv ℝ (f ∘ φ) x v = fderiv ℝ f (φ x) w) ↔
        fderiv ℝ φ x v = w)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E),
      (∀ f : E → ℝ, ContDiffAt ℝ ∞ f 0 →
        fderiv ℝ (f ∘ Neg.neg) 0 v = fderiv ℝ f 0 v) → v = 0) := by
  sorry
end OMA.S_mo_283629
