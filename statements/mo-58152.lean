import Mathlib

/-!
# Exotic smoothness and parallelizability

Source: https://mathoverflow.net/questions/58152 (Hamed, 2011-03-11; CC BY-SA).
Credit: @Toolbloxindex

Suppose that a manifold has some exotic structures,and is parallelizable with respect to one of them ,is that manifold also parallelizable with respect to other smooth structures?

Conventions: A manifold is a Hausdorff, second-countable, finite-dimensional real smooth
manifold without boundary. Its dimension is a natural number `n`, including zero, and
its smoothing is given by `ChartedSpace` over `EuclideanSpace ℝ (Fin n)` and
`IsManifold (𝓡 n) ∞`. Smoothings of the same topological manifold are represented by
homeomorphic manifolds of dimension `n`. The chosen smoothing has an exotic alternative
if one of those manifolds is not smoothly diffeomorphic to it. Parallelizability means
that `Fin n` indexes a family of smooth sections of the tangent bundle whose values
form a real vector-space basis at every point.

Not stated here: nothing.
-/

open scoped Manifold ContDiff

universe u

namespace OMA.S_mo_58152

/-- A smooth global frame of the real tangent bundle. -/
def SmoothlyParallelizable (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ frame : Fin n → ContMDiffSection (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞
      (TangentSpace (𝓡 n) : M → Type),
    ∀ x : M, ∃ basis : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
      ∀ i : Fin n, frame i x = basis i

/-- The underlying topological manifold has a smoothing inequivalent to the given one. -/
def HasExoticSmoothing (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : SecondCountableTopology N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold (𝓡 n) ∞ N),
    Nonempty (M ≃ₜ N) ∧ (¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) M N ∞))

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M],
      (HasExoticSmoothing n M →
        (SmoothlyParallelizable n M →
          ∀ (N : Type u) [TopologicalSpace N] [T2Space N]
              [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
              [IsManifold (𝓡 n) ∞ N],
            (Nonempty (M ≃ₜ N) → SmoothlyParallelizable n N))) := by sorry

end OMA.S_mo_58152
