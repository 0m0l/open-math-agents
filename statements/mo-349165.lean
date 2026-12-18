import Mathlib

/-!
# A vector bundle analogy of the Nash embedding theorem

Source: https://mathoverflow.net/questions/349165 (Ali Taghavi, 26 December 2019)
Credit: @sobrien032

Question. Let $E$ be a Riemannian vector bundle over a manifold. Can $E$ be considered as a
subbundle of trivial bundle $M\times \mathbb{R}^n$ for some $n$ such that the metric of each fiber
is the restriction of Euclidean metric of $\mathbb{R}^n$?

`main` states the affirmative answer.

* A manifold is a finite-dimensional Hausdorff second-countable smooth real manifold, with
  the standard convention of no boundary. Neither compactness nor connectedness is assumed.
* `V` is a smooth real vector bundle with finite-dimensional model fiber `F` (a fixed rank).
  Each fiber has an inner product, and `IsContMDiffRiemannianBundle` requires the inner
  products to vary smoothly. Here `∞` means smooth.
* A subbundle realization is given by a smooth bundle map over the identity of `M` whose
  fiber maps `A x` are real linear and preserve the inner product. The displayed smooth map
  is its second component, in the product target. Inner product preservation implies fiberwise
  injectivity. In a local frame the images of the frame vectors form a smooth frame for the
  image, so the image is a smooth subbundle and the bundle map identifies `V` with it.
* `EuclideanSpace ℝ (Fin n)` is standard Euclidean space with one finite dimension `n` for the
  entire base, including when the base is noncompact. The dimension may depend on the bundle.
  No part of the question is omitted.
-/

namespace OMA.S_mo_349165

open Bundle
open scoped ContDiff Manifold

/-- Every smooth real Riemannian vector bundle embeds fiberwise isometrically into a finite
dimensional trivial Euclidean bundle over the same base. -/
theorem main :
    ∀ (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
      [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
      [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, D)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, D) ∞ F V],
      ∃ (n : ℕ) (A : ∀ x : M, V x →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
        ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, F)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun p : TotalSpace F V => A p.proj p.2) ∧
        ∀ (x : M) (v w : V x), inner ℝ (A x v) (A x w) = inner ℝ v w := by
  sorry

end OMA.S_mo_349165
