import Mathlib

/-!
# The normalizer a maximal compact subgroup of a semi-simple Lie group

Source: https://mathoverflow.net/questions/119228
Asked by Hugo Chapdelaine
Credit: @evnsnclr

Q1 asks whether every maximal compact subgroup of a semisimple real Lie group
with finitely many connected components equals its normalizer.

In the opening sentence, a real Lie group is modeled as a Hausdorff, second
countable, smooth manifold without boundary modeled on a finite-dimensional
real Euclidean space, with smooth multiplication and inversion. Semisimplicity
refers to its real Lie algebra at the identity. The infinite-center example in
https://mathoverflow.net/questions/119228#comment306262_119228 uses this reading
of the opening sentence. The condition on π₀(G) is finiteness of the type of
connected components, and maximal compact means maximal by inclusion among
compact subgroups.

Not stated here: Q2 asks how to generalize the particular proof for SLₙ(ℝ).
The preference about Iwasawa decomposition concerns the method of proof.

Controls used exact rational arithmetic in SL₂(ℝ). Conjugating the quarter-turn
matrix by the rotation with cosine 3/5 and sine 4/5 gives a matrix with Gram
matrix I₂. Conjugating by diag(2, 1/2) gives Gram matrix diag(1/16, 16).
Taking the product of the comment's universal cover with SO₃(ℝ) gives a
counterexample with a nontrivial maximal compact subgroup. Every compact
subgroup projects trivially to the cover, so the SO₃(ℝ) factor is maximal
compact and its normalizer is the whole product.
-/

namespace OMA.S_mo_119228

open scoped Manifold ContDiff

/-- Semisimplicity of the Lie algebra at the identity of a smooth real Lie group. -/
def HasSemisimpleLieAlgebra (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G] : Prop :=
  letI : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G)

theorem main :
    ∀ {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
      [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G],
      HasSemisimpleLieAlgebra n G → Finite (ConnectedComponents G) →
      ∀ K : Subgroup G, IsCompact (K : Set G) →
        (∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) →
        Subgroup.normalizer (K : Set G) = K := by
  sorry

end OMA.S_mo_119228
