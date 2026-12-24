import OMAStatements.S_mo_167935

-- Credit: @bigdegenenergy

namespace OMA.R_mo_167935_R1

open scoped Manifold ContDiff
open OMA.S_mo_167935 (Ambient pairOfPants liouville)

/-- Fixed moduli obstruct a positive-dimensional smooth embedding, even without exactness. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (L : Type) [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) L] [IsManifold (𝓡 n) ∞ L]
    [Nonempty L] (F : L → Ambient n),
    Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F →
    (∀ x, F x ∈ pairOfPants n) →
    ¬ (∀ i (x y : L), ‖F x (.inl i)‖ = ‖F y (.inl i)‖)

/-- The remaining existence question, restricted to embeddings with a varying modulus. -/
def H2 : Prop :=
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
    IsEmpty (Diffeomorph (𝓡 n) (.pi fun _ : Fin n => 𝓡 1) L (Fin n → Circle) ∞) ∧
    (∃ (i : Fin (n + 1)) (x y : L), ‖F x (.inl i)‖ ≠ ‖F y (.inl i)‖)

/-- The obstruction excludes the fixed-modulus side of the split for every candidate. -/
lemma varying_modulus (obstruction : H1) (n : ℕ) (hn : 0 < n) (L : Type)
    [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
    [IsManifold (𝓡 n) ∞ L] [Nonempty L] (F : L → Ambient n)
    (hF : Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, Ambient n) ∞ F)
    (hp : ∀ x, F x ∈ pairOfPants n) :
    ∃ (i : Fin (n + 1)) (x y : L), ‖F x (.inl i)‖ ≠ ‖F y (.inl i)‖ := by
  classical
  by_contra! h
  exact obstruction n hn L F hF hp h

-- The surviving branch has all the required witness data; forget the modulus certificate.
theorem main : H1 → H2 → type_of% @OMA.S_mo_167935.main := by
  intro _ remaining
  rcases remaining with ⟨n, hn, L, t, c, m, t2, compact, conn, F, h,
    emb, pants, smooth, exactness, nontorus, _⟩
  exact ⟨n, hn, L, t, c, m, t2, compact, conn, F, h,
    emb, pants, smooth, exactness, nontorus⟩

end OMA.R_mo_167935_R1
