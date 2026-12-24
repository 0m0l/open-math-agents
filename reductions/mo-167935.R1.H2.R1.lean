import OMAReductions.R_mo_167935_R1

namespace OMA.R_mo_167935_R1_H2_R1

open scoped Manifold ContDiff
open OMA.S_mo_167935 (Ambient pairOfPants liouville)

/-- One-dimensional case (`n = 1`): curves in the classical pair of pants. -/
def H1 : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) L) (_ : IsManifold (𝓡 1) ∞ L)
    (_ : T2Space L) (_ : CompactSpace L) (_ : ConnectedSpace L)
    (F : L → Ambient 1) (h : L → ℝ),
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Ambient 1) ∞ F ∧
    (∀ x, F x ∈ pairOfPants 1) ∧
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h ∧
    (∀ x (v : TangentSpace (𝓡 1) x),
      liouville (F x) (mfderiv (𝓡 1) 𝓘(ℝ, Ambient 1) F x v) =
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) h x v) ∧
    IsEmpty (Diffeomorph (𝓡 1) (.pi fun _ : Fin 1 => 𝓡 1) L (Fin 1 → Circle) ∞) ∧
    (∃ (i : Fin 2) (x y : L), ‖F x (.inl i)‖ ≠ ‖F y (.inl i)‖)

/-- Higher-dimensional case (`n ≥ 2`). -/
def H2 : Prop :=
  ∃ (n : ℕ) (_ : 2 ≤ n) (L : Type) (_ : TopologicalSpace L)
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

theorem main : H1 → H2 → OMA.R_mo_167935_R1.H2 := by
  intro _ h2
  rcases h2 with ⟨n, hn, L, t, c, m, t2, compact, conn, F, h,
    emb, pants, smooth, exactness, nontorus, hvar⟩
  exact ⟨n, by omega, L, t, c, m, t2, compact, conn, F, h,
    emb, pants, smooth, exactness, nontorus, hvar⟩

end OMA.R_mo_167935_R1_H2_R1
