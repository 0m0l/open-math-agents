import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A topological property of flat morphisms

Source: https://mathoverflow.net/questions/265252 (asv)
Credit: @tangodelta217

We use the complex analytic description of smooth projective varieties,
with the usual irreducible convention (connected in the smooth case).
Points below are complex points with their classical topology. Charts run
from open subsets of model vector spaces to the manifolds. The holomorphic
embeddings are given in local homogeneous coordinates, so no choice of
global lifts or triviality of a hyperplane bundle is required.

Chow's theorem applied to the images and to graphs identifies these
objects and holomorphic maps with projective varieties and morphisms.
Between smooth varieties, flatness is equivalent to analytic openness
because both amount to local fiber dimension dim X - dim Y at every
point. See J. Adamus, Topics in Complex Analytic Geometry, Thm. 2.18
(Remmert), and Stacks Project, Tag 00R4 (miracle flatness). Faithful
flatness adds surjectivity. Smoothness over U is the submersion condition there. Since
U is nonempty Zariski open, this includes smoothness of the generic fiber.
-/

noncomputable section

namespace OMA.S_mo_265252

open Filter Set AlgebraicTopology
open scoped Topology ContDiff

variable {X Y E F A B C D : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Holomorphic atlas and a projective embedding in P(ℂ^C).
One coordinate of each local lift is identically one after refining the
charts. In this affine patch the differential is injective. The last
condition glues the lifts and separates distinct points. Compactness
makes the resulting injective immersion an embedding. -/
def ProjectiveAtlas (p : A → OpenPartialHomeomorph E X) (s : A → E → C → ℂ) : Prop :=
  (∀ x, ∃ i, x ∈ (p i).target) ∧
  (∀ i j u, u ∈ (p i).source → p i u ∈ (p j).target →
    DifferentiableAt ℂ (fun z => (p j).symm (p i z)) u) ∧
  (∀ i, ∃ b, ∀ u ∈ (p i).source,
    s i u b = 1 ∧
    (∀ k, DifferentiableAt ℂ (fun z => s i z k) u) ∧
    (∀ v, (∀ k, fderiv ℂ (fun z => s i z k) u v = 0) → v = 0)) ∧
  (∀ i j u v, u ∈ (p i).source → v ∈ (p j).source →
    (p i u = p j v ↔ ∀ k l, s i u k * s j v l = s j v k * s i u l))

/-- A union of basic Zariski opens in the chosen embedding. -/
def ZariskiOpen (q : B → OpenPartialHomeomorph F Y) (s : B → F → D → ℂ)
    (U : Set Y) : Prop :=
  ∃ T : Set (MvPolynomial D ℂ),
    (∀ P ∈ T, ∃ d : ℕ, P.IsHomogeneous d) ∧
    ∀ j v, v ∈ (q j).source →
      (q j v ∈ U ↔ ∃ P ∈ T, MvPolynomial.eval (s j v) P ≠ 0)

/-- At every point give a local expression, holomorphic at that point,
with surjective differential whenever the image belongs to U. -/
def SmoothOver (p : A → OpenPartialHomeomorph E X) (q : B → OpenPartialHomeomorph F Y)
    (f : X → Y) (U : Set Y) : Prop :=
  ∀ x, ∃ (i : A) (j : B) (u : E) (h : E → F),
    u ∈ (p i).source ∧ p i u = x ∧
    (∀ᶠ z in 𝓝 u, h z ∈ (q j).source ∧ q j (h z) = f (p i z)) ∧
    DifferentiableAt ℂ h u ∧ (f x ∈ U → Function.Surjective (fderiv ℂ h u))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real Riemannian tensor of a Kähler metric. The cyclic sum is the
exterior derivative of the associated two-form on constant chart vectors.
The last condition is the change of coordinates law. -/
def Kahler (p : A → OpenPartialHomeomorph E X) (g : A → E → E → E → ℝ) : Prop :=
  (∀ i z, z ∈ (p i).source →
    (∀ u v, ContDiffAt ℝ ∞ (fun w => g i w u v) z) ∧
    (∀ u v, g i z u v = g i z v u) ∧
    (∀ u v w, g i z (u + v) w = g i z u w + g i z v w) ∧
    (∀ (a : ℝ) u v, g i z (a • u) v = a * g i z u v) ∧
    (∀ v, v ≠ 0 → 0 < g i z v v) ∧
    (∀ u v, g i z (Complex.I • u) (Complex.I • v) = g i z u v) ∧
    (∀ u v w,
      fderiv ℝ (fun t => g i t (Complex.I • v) w) z u +
      fderiv ℝ (fun t => g i t (Complex.I • w) u) z v +
      fderiv ℝ (fun t => g i t (Complex.I • u) v) z w = 0)) ∧
  (∀ i j z, z ∈ (p i).source → p i z ∈ (p j).target →
    let h := fun t => (p j).symm (p i t)
    ∀ u v, g j (h z) (fderiv ℂ h z u) (fderiv ℂ h z v) = g i z u v)

/-- Intrinsic open metric ball via the speed characterization of distance.
On a compact Riemannian manifold a minimizing geodesic can be parametrized
on [0,1] with speed equal to distance. Conversely any such curve with speed
bounded by r has length at most r. Chart choices may vary along the curve. -/
def metricBall (p : A → OpenPartialHomeomorph E X) (g : A → E → E → E → ℝ)
    (x : X) (ε : ℝ) : Set X :=
  {y | ∃ (r : ℝ) (γ : ℝ → X), 0 < r ∧ r < ε ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ (i : A) (c : ℝ → E) (v : E),
      (∀ᶠ a in 𝓝 t, c a ∈ (p i).source ∧ p i (c a) = γ a) ∧
      ContDiffAt ℝ 1 c t ∧ HasDerivAt c v t ∧ g i (c t) v v ≤ r ^ 2}

/-- Ordinary rational Betti numbers, with the path component formula
for degree zero (singular H₀ is free on the path components). -/
def betti (S : Type) [TopologicalSpace S] : ℕ → Cardinal
  | 0 => Cardinal.mk (ZerothHomotopy S)
  | n + 1 => Module.rank ℚ (((singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) (n + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of S))

def slice (f : X → Y) (V : Set X) (z : X) : Set X :=
  {w | f w = f z ∧ w ∈ V}

/-- One sequence must work for all radii in the interval and all z in
the ball mapping into U. There is no second restriction on f z near f x. -/
def LocallyConstantBetti (p : A → OpenPartialHomeomorph E X) (g : A → E → E → E → ℝ)
    (f : X → Y) (U : Set Y) (x : X) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ β : ℕ → Cardinal.{0},
    ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ metricBall p g x ε, f z ∈ U →
      betti ↥(slice f (metricBall p g x ε) z) = β

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
      (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (A B C D : Type) [Finite C] [Finite D]
      (p : A → OpenPartialHomeomorph E X) (s : A → E → C → ℂ)
      (q : B → OpenPartialHomeomorph F Y) (t : B → F → D → ℂ)
      (f : X → Y) (U : Set Y) (g : A → E → E → E → ℝ),
      ProjectiveAtlas p s → ProjectiveAtlas q t →
      Function.Surjective f → IsOpenMap f → U.Nonempty → ZariskiOpen q t U →
      SmoothOver p q f U → Kahler p g → ∀ x, LocallyConstantBetti p g f U x := by
  sorry

end OMA.S_mo_265252
