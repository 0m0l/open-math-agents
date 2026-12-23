import Mathlib

/-!
# Parametric versus simplicial pseudomanifolds

Source: https://mathoverflow.net/questions/509353
Credit: @samuelkahessay

Use the definition of Gallier, Xu and Siqueira, Parametric pseudo-manifolds,
Differential Geometry and its Applications 30 (2012), 702–736. A single
open parameter domain with its identity transition is allowed. Thus any
smooth plane curve on the whole line gives such data for n = 1, d = 2.
The image has the subspace topology. We address all three questions.

* Already for n = 1 the proposed bound would require an empty singular
  set. The image of a polynomial immersion can fail to admit even an
  injective continuous real coordinate near a point.
* Give a criterion with no charts on the image assumed. Take the disjoint
  union of the parameter domains as X and the maps on the patches together
  as θ. Suppose θ is quotient onto its image and the image is compact
  (in particular this holds if the glued source manifold is compact).
  For any finite simplicial pseudomanifold, the criterion is necessary
  and sufficient. It tests barycentric weights on the parameter patches:
  they must fill precisely the prescribed simplices and agree exactly
  across pairs with equal image, including coincidences outside overlaps.
* The source specifies no morphisms. Test the natural interpretation of
  a functor assigning a triangulation with simplicial maps realizing the
  given symmetries. Even for the ordinary circle, rotations come from
  translations of the single parameter domain, yet no finite nonempty
  vertex set can be preserved by them all. This rules out that natural
  triangulation, without excluding functors with extra structure or
  different requirements on morphisms.
-/

namespace OMA.S_mo_509353

open Set Topology
open scoped ContDiff

noncomputable section
universe u v

def node (t : ℝ) : ℝ × ℝ := (t^2 - 1, t * (t^2 - 1))

/-- A real coordinate on the image near the origin. Values of the
function outside the indicated subspace are immaterial. -/
def LocalCoordinate (f : ℝ → ℝ × ℝ) : Prop :=
  ∃ (U : Set (ℝ × ℝ)) (c : (ℝ × ℝ) → ℝ), IsOpen U ∧ (0,0) ∈ U ∧
    ContinuousOn c (U ∩ range f) ∧ InjOn c (U ∩ range f)

variable {V : Type u} [Fintype V]

/-- A face of the prescribed top dimension. -/
def TopFace (K : AbstractSimplicialComplex V) (n : ℕ) (s : Finset V) : Prop :=
  s ∈ K.faces ∧ s.card = n+1

/-- Two n-faces sharing a ridge. -/
def Adj (K : AbstractSimplicialComplex V) (n : ℕ) (s t : Finset V) : Prop :=
  TopFace K n s ∧ TopFace K n t ∧ ∃ r : Finset V, r.card = n ∧ r ⊆ s ∧ r ⊆ t

/-- Purity, two facets per ridge (the boundaryless convention) and
strong connectivity via ridges. -/
def Pseudomanifold (K : AbstractSimplicialComplex V) (n : ℕ) : Prop :=
  0 < n ∧ (∃ s, TopFace K n s) ∧
  (∀ r ∈ K.faces, ∃ s, TopFace K n s ∧ r ⊆ s) ∧
  (∀ r ∈ K.faces, r.card = n → ∃ s t, s ≠ t ∧
    ∀ z, (TopFace K n z ∧ r ⊆ z) ↔ z = s ∨ z = t) ∧
  ∀ s t, TopFace K n s → TopFace K n t → Relation.ReflTransGen (Adj K n) s t

/-- Standard finite realization in barycentric coordinates. -/
def space (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  {b | b ∈ stdSimplex ℝ V ∧ ∃ s ∈ K.faces, ∀ v, v ∉ s → b v = 0}

variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Coordinates on the patches. No inverse or continuity on the image
is required in this test. -/
def Weights (θ : X → Y) (K : AbstractSimplicialComplex V) : Prop :=
  ∃ b : X → V → ℝ, (∀ v, Continuous (fun x => b x v)) ∧
    (∀ x y, b x = b y ↔ θ x = θ y) ∧ range b = space K

theorem main :
    (ContDiff ℝ ∞ node ∧ (∀ t, deriv node t ≠ 0) ∧
      node (-1) = (0,0) ∧ node 1 = (0,0) ∧ ¬ LocalCoordinate node) ∧
    (∀ (X Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (θ : X → Y),
      IsQuotientMap (rangeFactorization θ) → IsCompact (range θ) →
      ∀ (n : ℕ) (V : Type u) [Fintype V] (K : AbstractSimplicialComplex V),
        Pseudomanifold K n → (Nonempty (range θ ≃ₜ space K) ↔ Weights θ K)) ∧
    (ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t : ℂ)) ∧ Function.Surjective Circle.exp ∧
      (∀ t s : ℝ, Circle.exp (s+t) = Circle.exp s * Circle.exp t) ∧
      ¬ ∃ A : Set Circle, A.Finite ∧ A.Nonempty ∧
        ∀ (s : ℝ) z, z ∈ A → Circle.exp s * z ∈ A) := by
  sorry

end
end OMA.S_mo_509353

