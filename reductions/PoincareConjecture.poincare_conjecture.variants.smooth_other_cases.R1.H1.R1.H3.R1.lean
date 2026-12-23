import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H3`

Eliminates arbitrary manifold carriers and homeomorphisms by proving any two pairwise
non-diffeomorphic smooth atlases on the standard topological `n`-sphere yield an exotic sphere,
splitting the sporadic Kervaire-invariant stems into the 3-primary dimensions `n ∈ {13, 29}` and
the 2-primary dimension `n = 125`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H3_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

private lemma not_diffeo_of_common {n : ℕ} {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (cA : ChartedSpace (EuclideanSpace ℝ (Fin n)) A)
    (cB : ChartedSpace (EuclideanSpace ℝ (Fin n)) B)
    (cC : ChartedSpace (EuclideanSpace ℝ (Fin n)) C)
    (hnd : letI := cA; letI := cB; IsEmpty (A ≃ₘ⟮𝓡 n, 𝓡 n⟯ B))
    (d0 : letI := cA; letI := cC; A ≃ₘ⟮𝓡 n, 𝓡 n⟯ C)
    (d1 : letI := cB; letI := cC; B ≃ₘ⟮𝓡 n, 𝓡 n⟯ C) : False := by
  let _ := cA; let _ := cB; let _ := cC
  exact hnd.false (d0.trans d1.symm)

/-- Any two pairwise non-diffeomorphic smooth structures on the topological `n`-sphere yield
an exotic smooth `n`-sphere. -/
private theorem exotic_of_two_non_diffeo (n : ℕ)
    (h : let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
        (_ : letI := c₀; IsManifold (𝓡 n) ∞ S)
        (_ : letI := c₁; IsManifold (𝓡 n) ∞ S),
        IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c₀ S _ c₁ ∞)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let std : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
  obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h
  by_cases h0 : IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c₀ S _ std ∞)
  · exact ⟨S, inferInstance, c₀, s₀, Homeomorph.refl _, h0⟩
  · rw [not_isEmpty_iff] at h0
    obtain ⟨d0⟩ := h0
    refine ⟨S, inferInstance, c₁, s₁, Homeomorph.refl _, ⟨fun d1 => ?_⟩⟩
    exact @not_diffeo_of_common n S S S inferInstance inferInstance inferInstance c₀ c₁ std hnd d0 d1

/-- Odd-primary sporadic Kervaire-invariant dimensions (`n = 13` and `n = 29`, where
3-primary cokernel-of-J classes realize non-diffeomorphic smooth structures on `𝕊ⁿ`). -/
def H1 : Prop :=
  ∀ n : ℕ, n = 13 ∨ n = 29 →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
      (_ : letI := c₀; IsManifold (𝓡 n) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 n) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c₀ S _ c₁ ∞)

/-- Dimension `125` (where 2-primary Adams spectral sequence differentials realize
non-diffeomorphic smooth structures on `𝕊¹²⁵`). -/
def H2 : Prop :=
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 126)) 1
  ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin 125)) S)
    (_ : letI := c₀; IsManifold (𝓡 125) ∞ S)
    (_ : letI := c₁; IsManifold (𝓡 125) ∞ S),
    IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 125) (𝓡 125) S _ c₀ S _ c₁ ∞)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1.H3 := by
  intro h1 h2 n hn
  rcases hn with rfl | rfl | rfl
  · exact exotic_of_two_non_diffeo 13 (h1 13 (Or.inl rfl))
  · exact exotic_of_two_non_diffeo 29 (h1 29 (Or.inr rfl))
  · exact exotic_of_two_non_diffeo 125 h2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H3_R1
