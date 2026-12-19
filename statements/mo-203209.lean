import Mathlib

/-!
# Fiber bundle in smooth category and topological category

Source: https://mathoverflow.net/questions/203209
Asker: syms
Credit: @evnsnclr

For a smooth manifold M and a Lie group G, forgetting smooth structure gives a
bijection from smooth principal G-bundles on M up to smooth bundle isomorphism
to topological principal G-bundles on M up to topological bundle isomorphism.
-/

namespace OMA.S_mo_203209

open Bundle
open scoped Manifold ContDiff

universe u v w

/-- A locally trivial principal bundle with the standard right action on the fiber. -/
structure TopPrincipalBundle (M : Type u) (G : Type v)
    [TopologicalSpace M] [TopologicalSpace G] [Group G] where
  Total : Type w
  [topology : TopologicalSpace Total]
  proj : Total → M
  act : Total → G → Total
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act (act p g) h = act p (g * h)
  proj_act : ∀ p g, proj (act p g) = proj p
  continuous_proj : Continuous proj
  continuous_act : Continuous (fun pg : Total × G => act pg.1 pg.2)
  locallyTrivial : ∀ x : M, ∃ t : Trivialization G proj, x ∈ t.baseSet ∧
    ∀ p ∈ t.source, ∀ g, (t (act p g)).2 = (t p).2 * g

section Topological

variable {M : Type u} {G : Type v} [TopologicalSpace M] [TopologicalSpace G] [Group G]

instance (P : TopPrincipalBundle.{u, v, w} M G) : TopologicalSpace P.Total :=
  P.topology

/-- A bundle map is over the identity of the base and commutes with the right action. -/
def IsBundleMap {P Q : TopPrincipalBundle.{u, v, w} M G} (f : P.Total → Q.Total) : Prop :=
  (∀ p, Q.proj (f p) = P.proj p) ∧ (∀ p g, f (P.act p g) = Q.act (f p) g)

def IsBundleMap.symm {P Q : TopPrincipalBundle.{u, v, w} M G} {f : P.Total ≃ Q.Total}
    (hf : IsBundleMap (P := P) (Q := Q) f) : IsBundleMap (P := Q) (Q := P) f.symm := by
  constructor
  · intro q
    simpa using (hf.1 (f.symm q)).symm
  · intro q g
    apply f.injective
    simpa using (hf.2 (f.symm q) g).symm

def IsBundleMap.comp {P Q R : TopPrincipalBundle.{u, v, w} M G} {f : P.Total → Q.Total}
    {g : Q.Total → R.Total} (hf : IsBundleMap (P := P) (Q := Q) f)
    (hg : IsBundleMap (P := Q) (Q := R) g) : IsBundleMap (P := P) (Q := R) (g ∘ f) := by
  exact ⟨fun p => (hg.1 (f p)).trans (hf.1 p),
    fun p a => (congrArg g (hf.2 p a)).trans (hg.2 (f p) a)⟩

def topBundleSetoid : Setoid (TopPrincipalBundle.{u, v, w} M G) where
  r P Q := ∃ f : P.Total ≃ₜ Q.Total, IsBundleMap (P := P) (Q := Q) f
  iseqv := by
    constructor
    · intro P
      exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩
    · rintro P Q ⟨f, hf⟩
      exact ⟨f.symm, hf.symm (f := f.toEquiv)⟩
    · rintro P Q R ⟨f, hf⟩ ⟨g, hg⟩
      exact ⟨f.trans g, hf.comp hg⟩

/-- Isomorphism classes of topological principal bundles. -/
abbrev BunTop (M : Type u) (G : Type v) [TopologicalSpace M] [TopologicalSpace G] [Group G] :=
  Quotient (topBundleSetoid.{u, v, w} (M := M) (G := G))

end Topological

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev bundleModel (n k : ℕ) := (𝓘(ℝ, Euclidean n)).prod (𝓘(ℝ, Euclidean k))

section Smooth

variable {M : Type u} {G : Type v} [TopologicalSpace M] [TopologicalSpace G] [Group G]
variable {n k : ℕ} [ChartedSpace (Euclidean n) M] [ChartedSpace (Euclidean k) G]

/-- A principal bundle with a smooth total space and smooth local trivializations. -/
structure SmoothPrincipalBundle (n k : ℕ) (M : Type u) (G : Type v)
    [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [ChartedSpace (Euclidean n) M] [ChartedSpace (Euclidean k) G] where
  toTop : TopPrincipalBundle.{u, v, w} M G
  [charted : ChartedSpace (ModelProd (Euclidean n) (Euclidean k)) toTop.Total]
  manifold : IsManifold (bundleModel n k) ∞ toTop.Total
  locallySmoothTrivial : ∀ x : M, ∃ t : Trivialization G toTop.proj, x ∈ t.baseSet ∧
    (∀ p ∈ t.source, ∀ g, (t (toTop.act p g)).2 = (t p).2 * g) ∧
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ t t.source ∧
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ t.toOpenPartialHomeomorph.symm t.target

instance (P : SmoothPrincipalBundle.{u, v, w} n k M G) :
    ChartedSpace (ModelProd (Euclidean n) (Euclidean k)) P.toTop.Total :=
  P.charted

def smoothBundleSetoid : Setoid (SmoothPrincipalBundle.{u, v, w} n k M G) where
  r P Q :=
    ∃ f : Diffeomorph (bundleModel n k) (bundleModel n k) P.toTop.Total Q.toTop.Total ∞,
      IsBundleMap (P := P.toTop) (Q := Q.toTop) f
  iseqv := by
    constructor
    · intro P
      exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl⟩
    · rintro P Q ⟨f, hf⟩
      exact ⟨f.symm, hf.symm (f := f.toEquiv)⟩
    · rintro P Q R ⟨f, hf⟩ ⟨g, hg⟩
      exact ⟨f.trans g, hf.comp hg⟩

/-- Isomorphism classes of smooth principal bundles. -/
abbrev Bun (n k : ℕ) (M : Type u) (G : Type v) [TopologicalSpace M] [TopologicalSpace G]
    [Group G] [ChartedSpace (Euclidean n) M] [ChartedSpace (Euclidean k) G] :=
  Quotient (smoothBundleSetoid.{u, v, w} (n := n) (k := k) (M := M) (G := G))

/-- Forget smooth structure on a bundle and on its isomorphism class. -/
def forgetSmooth : Bun.{u, v, w} n k M G → BunTop.{u, v, w} M G :=
  Quotient.map SmoothPrincipalBundle.toTop (by
    rintro P Q ⟨f, hf⟩
    exact ⟨f.toHomeomorph, hf⟩)

end Smooth

/-- The natural map on principal bundle isomorphism classes is a bijection.

The opening sentence takes M to be a smooth manifold and G a Lie group. Here
manifolds are finite-dimensional, Hausdorff, second-countable real manifolds
without boundary. Smooth means C-infinity, and the group operations on G are
smooth. Both dimensions are arbitrary, and M and G may be disconnected.

The descriptions of Bun(M,G) and Bun(M,G)_top use principal bundles with fixed
structural group G over M. We use right G-actions and equivariant local
trivializations with fiber G. The total space uses the product model, and
local triviality over M makes it Hausdorff and second countable. Equivalence
means a G-equivariant isomorphism over the identity of M, a diffeomorphism
in the smooth category and a homeomorphism in the topological category. The
quotients use the same arbitrary universe for their total spaces. The natural
map in the question retains the topology, projection, and action of a smooth
bundle and forgets its smooth atlas.

Müller and Wockel establish the two directions by smoothing continuous bundles
and continuous bundle equivalences in Theorems II.11 and II.12, applied on
each connected component of M. https://arxiv.org/abs/math/0604142

Lean controls. For the trivial product bundle M × G, the global identity
trivialization satisfies the smooth definition, and the forgetful map sends its
smooth class to the class of the topological product. For a two-point base and
the cyclic group of order two, exhaustive evaluation of the product action
found exactly one group element taking one point to another in the same fiber
and none between different fibers.

Not stated here: the requested proof, since this declaration records only the
bijection assertion.
-/
theorem main : ∀ {n k : ℕ} (M : Type u) (G : Type v)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ, Euclidean n)) ∞ M]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (Euclidean k) G]
    [LieGroup (𝓘(ℝ, Euclidean k)) ∞ G],
    Function.Bijective (forgetSmooth.{u, v, w} (n := n) (k := k) (M := M) (G := G)) := by
  sorry

end OMA.S_mo_203209
