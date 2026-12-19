import Mathlib

/-!
# Is a Difference of Fiber Bundles a Fiber Bundle?

Source: https://mathoverflow.net/questions/304217 (S. carmeli, 4 July 2018)
Credit: @sobrien032

Question (MathOverflow 304217, S. carmeli, 4 July 2018):
"Let $M,N$ be smooth manifolds, and let $f:M\to N$ be a smooth fiber-bundle,
namely locally $f$ is isomorphic to a projection from a direct product into one of the factors,
in the smooth sense.
Let $Z \subseteq M$ be a closed sub-manifold such that $f|_Z$ is a fiber bundle as well.
Is it always true that $f|_{M\backslash Z}$ is also a fiber bundle map?"

`main` states the affirmative answer.

Conventions and definitions:
* Smooth manifolds are finite-dimensional, Hausdorff, second-countable, boundaryless real `C^∞`
  manifolds, modelled on `EuclideanSpace ℝ (Fin d)` with `𝓡 d := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))`
  and `IsManifold (𝓡 d) ∞ M` (where `∞ : WithTop ℕ∞` denotes `C^∞`, not `⊤` which is real-analytic).
* `IsSmoothFiberBundle f` translates the question's explicit definition directly: `f : M → N` is
  continuous, and every `x : N` admits an open neighborhood `U : TopologicalSpace.Opens N`, a
  smooth manifold `F` (finite-dimensional, Hausdorff, second-countable, boundaryless), and a `C^∞`
  diffeomorphism between the open submanifold `f ⁻¹' U ⊆ M` and `U × F` commuting with the
  projection to `U`. This requires `f` to be a smooth fiber bundle over the entire base `N` (as
  clarified by Tom Goodwillie and S. carmeli in the comments, ruling out examples such as
  `{xy = 1} ⊆ ℝ × ℝ → ℝ` where `f|_Z` is only a fiber bundle over an open subset of `N`), while
  allowing the fiber manifold `F` to vary over disconnected components of `N`.
* A closed embedded smooth submanifold `Z ⊆ M` is formalized as a closed subset `Z : Set M`
  equipped with the subspace topology and a finite-dimensional `C^∞` manifold structure such that
  the inclusion `Subtype.val : Z → M` is a `C^∞` smooth embedding
  (`Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 m) ∞ Subtype.val`), i.e. a topological embedding and a `C^∞`
  immersion (locally `u ↦ (u, 0)` in smooth charts).
* Since `Z` is closed in `M`, its complement `Zᶜ` is an open subset of `M`, giving the open
  submanifold `⟨Zᶜ, hZ.isOpen_compl⟩ : TopologicalSpace.Opens M` with its inherited smooth manifold
  structure. The restrictions `f|_Z` and `f|_{M \ Z}` are `fun z : Z ↦ f z.1` and
  `fun p : (⟨Zᶜ, hZ.isOpen_compl⟩ : TopologicalSpace.Opens M) ↦ f p.1`.
* Only the mathematical question itself is stated; the asker's informal remarks about proper maps
  and isotopy extension are not part of the claim.
-/

namespace OMA.S_mo_304217

open scoped ContDiff Manifold

/-- A continuous map `f : M → N` between smooth manifolds is a smooth fiber bundle over `N` if
every point `x : N` has an open neighborhood `U` and a smooth manifold `F` (finite-dimensional,
Hausdorff, second-countable, boundaryless) together with a smooth diffeomorphism between the open
submanifold `f ⁻¹' U ⊆ M` and `U × F` commuting with the projection to `U`. -/
def IsSmoothFiberBundle (m n : ℕ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    (f : M → N) : Prop :=
  ∃ hf : Continuous f,
    ∀ x : N, ∃ (U : TopologicalSpace.Opens N) (_ : x ∈ U)
      (d : ℕ) (F : Type) (_ : TopologicalSpace F) (_ : T2Space F)
      (_ : SecondCountableTopology F)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) F) (_ : IsManifold (𝓡 d) ∞ F)
      (φ : (⟨f ⁻¹' U, U.2.preimage hf⟩ : TopologicalSpace.Opens M) ≃ₘ⟮𝓡 m, (𝓡 n).prod (𝓡 d)⟯
        (U × F)),
      ∀ p, (φ p).1.1 = f p.1

/-- If `f : M → N` is a smooth fiber bundle and `Z ⊆ M` is a closed embedded smooth submanifold
such that `f|_Z : Z → N` is also a smooth fiber bundle, then `f|_{M \ Z} : M \ Z → N` is a smooth
fiber bundle. -/
theorem main :
    ∀ (m n k : ℕ)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      (f : M → N),
      IsSmoothFiberBundle m n f →
      ∀ (Z : Set M) (hZ : IsClosed Z)
        [ChartedSpace (EuclideanSpace ℝ (Fin k)) Z] [IsManifold (𝓡 k) ∞ Z],
        Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 m) ∞ (Subtype.val : Z → M) →
        IsSmoothFiberBundle k n (fun z : Z ↦ f z.1) →
        IsSmoothFiberBundle m n
          (fun p : (⟨Zᶜ, hZ.isOpen_compl⟩ : TopologicalSpace.Opens M) ↦ f p.1) := by
  sorry

end OMA.S_mo_304217
