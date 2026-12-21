import Mathlib

/-!
# What can be said about compact embedded exact Lagrangians in the generalized pair of pants?

Source: https://mathoverflow.net/questions/167935
Credit: @qadmium

The post ends with a yes-or-no question: are there compact embedded exact Lagrangians in the
generalized pair of pants which are not tori? The statement asserts that one exists in some
dimension `n > 0`.

The pair of pants is the hypersurface `1 + ∑ zᵢ = 0` in `(ℂ*)^(n+1)`. The equations `zᵢ wᵢ = 1`
make it a closed affine variety in `ℂ^(2n+2)` with coordinates `(z, w)`. Its Liouville form is the
restriction of `½ ∑ (x dy - y dx)` (Cho, arXiv:2201.10669, §2.1.1). A half-dimensional submanifold
is an exact Lagrangian when this form has a primitive on it (Ganatra–Siegel, arXiv:2012.04627,
§1.1). `L` is connected and has no boundary, so a disjoint union of tori is not an answer. A torus
is a manifold diffeomorphic to the product of `n` circles.
-/

namespace OMA.S_mo_167935

open scoped Manifold ContDiff

abbrev Ambient (n : ℕ) := Fin (n + 1) ⊕ Fin (n + 1) → ℂ

def pairOfPants (n : ℕ) : Set (Ambient n) :=
  {u | (∀ i, u (.inl i) * u (.inr i) = 1) ∧ 1 + ∑ i, u (.inl i) = 0}

noncomputable def liouville {n : ℕ} (u v : Ambient n) : ℝ :=
  (∑ j, ((u j).re * (v j).im - (u j).im * (v j).re)) / 2

theorem main :
    ∃ (n : ℕ) (_ : 0 < n) (L : Type) (_ : TopologicalSpace L)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) L) (_ : IsManifold (𝓡 n) ∞ L)
      (_ : T2Space L) (_ : CompactSpace L) (_ : ConnectedSpace L)
      (F : L → Ambient n) (h : L → ℝ),
      Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F ∧
      (∀ x, F x ∈ pairOfPants n) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x (v : TangentSpace (𝓡 n) x),
        liouville (F x) (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) F x v) =
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h x v) ∧
      IsEmpty (Diffeomorph (𝓡 n) (.pi fun _ : Fin n => 𝓡 1) L (Fin n → Circle) ∞) := by
  sorry

end OMA.S_mo_167935
