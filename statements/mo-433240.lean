import Mathlib

/-!
# Smoothness of $C^1$ pseudo-Riemannian isometries

Source: https://mathoverflow.net/questions/433240 (mitsutani, 2022-10-26; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether a $C^1$ self-isometry of a smooth pseudo-Riemannian metric on a
closed manifold is smooth. “For a $C^\infty$ pseudo-Riemmanian metric $g$ on a closed manifold $M$, is there any reason to expect that a $C^1$ isometry, i.e., a $C^1$ diffeomorphism $f:M \to M$ such that $g_{f(p)}(Df(v), Df(w)) = g_p(v, w)$ for all $p \in M$ and $v, w \in T_p M$, should have higher regularity, for example $C^\infty$?”

Conventions: The dimension ranges over the natural numbers. The manifold is real, Hausdorff,
second countable and compact, with smooth charts modeled on the whole Euclidean space of that
dimension, so it has no boundary. A metric is a smooth section of the bundle of real bilinear
forms on the Mathlib tangent spaces. Each form is symmetric and nondegenerate. The signature
may be arbitrary and is locally constant. Mathlib's order-one `Diffeomorph` requires both the
map and its inverse to be $C^1$. The isometry equation uses the manifold derivative `mfderiv`.
Smoothness is `ContMDiff` of order `∞` for the underlying map.

Not stated here: The background regularity results for differentiable Riemannian isometries
and for $C^2$ pseudo-Finsler isometries.
-/

namespace OMA.S_mo_433240

open scoped Manifold ContDiff

universe u

/-- A smooth field of symmetric nondegenerate real bilinear forms on the tangent spaces. -/
structure SmoothPseudoRiemannianMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  form : ContMDiffSection (𝓡 n)
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
    (fun p : M => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
  symmetric : ∀ (p : M) (v w : TangentSpace (𝓡 n) p), form p v w = form p w v
  nondegenerate : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
    ((∀ w : TangentSpace (𝓡 n) p, form p v w = 0) → v = 0)

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothPseudoRiemannianMetric n M) (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1),
      ((∀ (p : M) (v w : TangentSpace (𝓡 n) p),
        g.form (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) =
          g.form p v w) →
        ContMDiff (𝓡 n) (𝓡 n) ∞ f) := by sorry

end OMA.S_mo_433240
