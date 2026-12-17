import Mathlib

/-!
# Extending an embedding with trivial normal bundle

Source: https://mathoverflow.net/questions/392011 (leobgg, 2021-05-05; CC BY-SA).
Credit: @Toolbloxindex

Let $M^{m}$ and $N^{n}$ be $C^{\infty}$ compact manifold with boundary (eventually $\emptyset$) and let $j:M \to N$ be an embedding such that the normal bundle of the embedding $\nu(j)$ is trivial. Let $i$:$M \to \mathbb{R}^{r+m}$ be an other embedding with a sufficiently large $r$ then there exist an embedding $\iota: N \to \mathbb{R}^{r+n}$ such that $\iota \vert_{M} = i$.

Conventions: The dimensions and the stable-range parameter are natural numbers, and Euclidean
spaces are `EuclideanSpace ℝ (Fin d)`. The compact manifolds are Hausdorff and second countable,
with `ChartedSpace` and `IsManifold` of order `∞`. Positive dimensions use Mathlib's Euclidean
half-space model, which also allows charts in its interior, and dimension zero uses the Euclidean
point. A smooth embedding is a `ContMDiff` topological embedding with injective `mfderiv` at every
point. Triviality of the quotient normal bundle is expressed by a smooth frame along `j` in the
`TangentBundle` of `N` whose span complements the derivative image. The threshold for `r` is
chosen after `M`, `N`, and `j` and applies to every `r` at or above it and every qualifying `i`.
Restriction is evaluated as `ι (j x)` for each `x : M`, and the target of `i` is included in the
first coordinates of the larger Euclidean space by padding with zeros.

Not stated here: the request for a proof reference, the application to a boundary `(B,f)` structure,
the comments on Whitney embedding, density, and isotopy extension, and the variants involving
omission of the triviality hypothesis or a pullback identification of normal bundles.
-/

open scoped Manifold ContDiff Bundle
open Bundle Manifold

noncomputable section

namespace OMA.S_mo_392011

universe u v

/-- The real Euclidean space of dimension `d`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The local model for a manifold of dimension `d` with possibly empty boundary. -/
def BoundaryModelSpace : ℕ → Type
  | 0 => Euclidean 0
  | d + 1 => EuclideanHalfSpace (d + 1)

/-- The topology of the Euclidean point or the usual subtype topology of the half-space. -/
instance (d : ℕ) : TopologicalSpace (BoundaryModelSpace d) :=
  match d with
  | 0 => inferInstanceAs (TopologicalSpace (Euclidean 0))
  | d + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (d + 1)))

/-- The half-space model in positive dimension and the Euclidean point in dimension zero. -/
def boundaryModel (d : ℕ) : ModelWithCorners ℝ (Euclidean d) (BoundaryModelSpace d) :=
  match d with
  | 0 => modelWithCornersSelf ℝ (Euclidean 0)
  | d + 1 => modelWithCornersEuclideanHalfSpace (d + 1)

/-- A smooth topological embedding whose manifold derivative is injective at every point. -/
def SmoothEmbedding {m n : ℕ} {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ (Euclidean m) H) (J : ModelWithCorners ℝ (Euclidean n) G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ Topology.IsEmbedding f ∧ (∀ x, Function.Injective (mfderiv I J f x))

/-- The quotient normal bundle is smoothly trivial when there is a smooth frame along `j`
spanning a complement to the derivative image at each point. -/
def HasTrivialNormalBundle {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    [TopologicalSpace N] [ChartedSpace (BoundaryModelSpace n) N]
    [IsManifold (boundaryModel n) ∞ N] (j : M → N) : Prop :=
  ∃ (k : ℕ) (v : Fin k → (x : M) → TangentSpace (boundaryModel n) (j x)),
    (∀ a, ContMDiff (boundaryModel m)
      ((boundaryModel n).prod (modelWithCornersSelf ℝ (Euclidean n))) ∞
      (fun x => (⟨j x, v a x⟩ : TangentBundle (boundaryModel n) N))) ∧
    (∀ x,
      LinearIndependent ℝ (fun a => v a x) ∧
      IsCompl (LinearMap.range (mfderiv (boundaryModel m) (boundaryModel n) j x).toLinearMap)
        (Submodule.span ℝ (Set.range (fun a => v a x))))

/-- The vector `w` is `v` included in the first coordinates, with zero final coordinates. -/
def IsZeroExtension {a b : ℕ} (v : Euclidean a) (w : Euclidean b) : Prop :=
  ∃ h : a ≤ b,
    (∀ q : Fin a, w (Fin.castLE h q) = v q) ∧
    (∀ q : Fin b, a ≤ q.val → w q = 0)

theorem main :
    ∀ (m n : ℕ) (M : Type u) (N : Type v)
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
      [ChartedSpace (BoundaryModelSpace n) N] [IsManifold (boundaryModel n) ∞ N]
      (j : M → N),
    (SmoothEmbedding (boundaryModel m) (boundaryModel n) j →
      HasTrivialNormalBundle (m := m) (n := n) j →
      ∃ r₀ : ℕ, ∀ r : ℕ, (r₀ ≤ r →
        ∀ i : M → Euclidean (r + m),
          (SmoothEmbedding (boundaryModel m) (modelWithCornersSelf ℝ (Euclidean (r + m))) i →
            ∃ ι : N → Euclidean (r + n),
              SmoothEmbedding (boundaryModel n) (modelWithCornersSelf ℝ (Euclidean (r + n))) ι ∧
                (∀ x : M, IsZeroExtension (i x) (ι (j x)))))) := by sorry

end OMA.S_mo_392011
