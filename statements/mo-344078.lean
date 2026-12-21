import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact families in Met(M) itself

Source: Richard Kim, https://mathoverflow.net/questions/344078 (CC BY-SA 4.0).
Credit: @NotAnonymous33

Fix a background metric h. Take ALL metrics with the same Levi-Civita
connection as h and a h ≤ g ≤ b h for fixed 0 < a < b. This family is
compact even in the original smooth topology. It contains every c h
between the bounds. For instance on a flat torus it permits arbitrary
constant positive matrices with spectrum in [a,b].

We prove this in the following general tensor model. E is the real
Hausdorff topological vector space of smooth symmetric two-tensors,
with its C-infinity topology, X the points of M and V a fixed model
fiber, using any frame at each point. A x g is evaluation of g in that
frame. We require only the usual separation by diagonal evaluations
(polarization) and continuity of each scalar evaluation. R relates
tangent vectors carried into one another by h-parallel transport.
Preserving the diagonal along R is exactly parallelness by polarization.
For positive tensors this is equivalent to having the same Levi-Civita
connection by metric compatibility and torsion freeness. Choose one
point p i on each connected component. There are finitely many by
compactness, and transport along a path reaches the chosen fiber.
This is the only geometric finiteness input.

The theorem also gives the exact compactness criterion among these
parallel tensors (ambient closedness and separate boundedness on
each vector), and a general obstruction to compactness at the end.
In positive dimension a nonempty diffeomorphism-invariant family has
a full unbounded range of values on any fixed nonzero vector: use
the time-t flow of a cutoff radial vector field centered at its
base point, whose derivative there is exp(t) times the identity.
Thus intrinsic conditions alone, such as the curvature conditions
in the question, cannot give nonempty compact sets in this topology.
The latter obstruction was pointed out in the question's comments.
-/

namespace OMA.S_mo_344078

open Set
noncomputable section
variable {X V E : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]

abbrev TensorFamily (X V E : Type) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] :=
  X → E →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def valAt (A : TensorFamily X V E) (w : X × V) (g : E) := A w.1 g w.2 w.2

def parallel (A : TensorFamily X V E) (R : X × V → X × V → Prop) (g : E) :=
  ∀ u v, R u v → valAt A u g = valAt A v g

def positive (A : TensorFamily X V E) (g : E) :=
  ∀ (x : X) (v : V), v ≠ 0 → 0 < A x g v v

def band (A : TensorFamily X V E) (R : X × V → X × V → Prop) (h : E) (a b : ℝ) :=
  {g | parallel A R g ∧ ∀ w, valAt A w g ∈ Icc (a * valAt A w h) (b * valAt A w h)}

theorem main :
    ∀ {X V E : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E],
    ∀ (A : TensorFamily X V E) (R : X × V → X × V → Prop),
      (∀ w, Continuous (valAt A w)) →
      (∀ g g', (∀ w, valAt A w g = valAt A w g') → g = g') →
      ∀ (m : ℕ) (p : Fin m → X), (∀ w, ∃ i v, R w (p i,v)) →
      (∀ S : Set E, (∀ g ∈ S, parallel A R g) →
        (IsCompact S ↔ IsClosed S ∧ ∀ w, ∃ C : ℝ, ∀ g ∈ S, |valAt A w g| ≤ C)) ∧
      (∀ (h : E) (a b : ℝ), parallel A R h → positive A h → 0 < a → a < b →
        IsCompact (band A R h a b) ∧
        (∀ g ∈ band A R h a b, positive A g) ∧
        (∀ c ∈ Icc a b, c • h ∈ band A R h a b)) ∧
      (∀ S : Set E, ∀ w, (∀ t : ℝ, 0 < t → ∃ g ∈ S, t ≤ valAt A w g) → ¬ IsCompact S) := by
  sorry

end
end OMA.S_mo_344078
