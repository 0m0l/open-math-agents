import Mathlib

/-!
# A particular embedding of a Lie group in Euclidean space

Source: https://mathoverflow.net/questions/293236
Credit: @bufoproover

Let `G` be a finite-dimensional real Lie group with identity `e`. Its smooth
manifold is Hausdorff, second countable, and without boundary. Is there an
algebra structure on some `ℝⁿ` and a smooth embedding `f : G → ℝⁿ` with
`f(e) = 0` such that `Df_e` embeds `T_e G` as a Lie subalgebra for the
commutator bracket `[a,b] = ab - ba`? Can this embedding also be isometric
when `G` is equipped with an invariant metric and `ℝⁿ` with its standard
metric? Can the same `f` have `Df_g` embed `T_g G` as a Lie subalgebra of
that same commutator Lie algebra for every `g ∈ G`?

All these properties are required simultaneously. The metric on `G` is a
prescribed smooth left-invariant Riemannian metric. Isometric means that the
inner product on each tangent space is the pullback of the standard Euclidean
inner product by the differential. A smooth embedding is a smooth immersion
that is a topological embedding. The algebra product is associative and
real-bilinear on the usual vector space `ℝⁿ`, with no unit required. The
dimension `n` ranges over the natural numbers, and coordinates are indexed by
`Fin n`. The bracket at `e` is the bracket of the corresponding left-invariant
vector fields evaluated at `e`. The bracket at `g` is transported from `e` by
the differential of left translation by `g`. A Lie algebra embedding is an
injective linear map preserving brackets.
-/

namespace OMA.S_mo_293236

open scoped ContDiff Manifold

noncomputable def tangentBracket {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    (g : G) (u v : TangentSpace (𝓡 d) g) : TangentSpace (𝓡 d) g :=
  let back := mfderiv (𝓡 d) (𝓡 d) (fun x : G => g⁻¹ * x) g
  let u₀ : GroupLieAlgebra (𝓡 d) G := back u
  let v₀ : GroupLieAlgebra (𝓡 d) G := back v
  let b₀ : GroupLieAlgebra (𝓡 d) G :=
    VectorField.mlieBracket (𝓡 d)
      (mulInvariantVectorField (I := 𝓡 d) u₀)
      (mulInvariantVectorField (I := 𝓡 d) v₀) (1 : G)
  mulInvariantVectorField (I := 𝓡 d) b₀ g

theorem main :
    ∀ {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [T2Space G]
      [SecondCountableTopology G] [LieGroup (𝓡 d) ∞ G]
      (q : Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : G => TangentSpace (𝓡 d) x)),
      (∀ (a x : G) (u v : TangentSpace (𝓡 d) x),
        let L := mfderiv (𝓡 d) (𝓡 d) (fun y : G => a * y) x
        q.inner (a * x) (L u) (L v) = q.inner x u v) →
      ∃ (n : ℕ)
        (mul : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        (f : G → EuclideanSpace ℝ (Fin n)),
        (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
        Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ f ∧
        f 1 = 0 ∧
        ∀ g : G,
          let D : TangentSpace (𝓡 d) g → EuclideanSpace ℝ (Fin n) :=
            fun u => mfderiv (𝓡 d) (𝓡 n) f g u
          (∀ u v, inner ℝ (D u) (D v) = q.inner g u v) ∧
          Function.Injective D ∧
          (∀ u v, D (tangentBracket (d := d) g u v) =
            mul (D u) (D v) - mul (D v) (D u)) := by
  sorry

end OMA.S_mo_293236
