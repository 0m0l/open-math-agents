import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H4.R1.H1`

Proves unconditionally that any two pairwise non-diffeomorphic smooth structures on the standard
topological `n`-sphere refute `SmoothConjectureFor.{0} n`, splitting the three congruence classes
modulo `192` into the explicit Adams periodic families `192k + 72`, `192k + 144`, and `192k + 168`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H1_R1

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

/-- Any two pairwise non-diffeomorphic smooth structures on the topological `n`-sphere
directly refute `SmoothConjectureFor.{0} n`. -/
private theorem two_non_diffeo_refutes_smooth (n : ℕ)
    (h : let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
        (_ : letI := c₀; IsManifold (𝓡 n) ∞ S)
        (_ : letI := c₁; IsManifold (𝓡 n) ∞ S),
        IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c₀ S _ c₁ ∞)) :
    ¬ SmoothConjectureFor.{0} n := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let std : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
  obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h
  intro hall
  obtain ⟨d0⟩ := @hall S inferInstance inferInstance c₀ s₀ (Homeomorph.refl _).toHomotopyEquiv
  obtain ⟨d1⟩ := @hall S inferInstance inferInstance c₁ s₁ (Homeomorph.refl _).toHomotopyEquiv
  exact @not_diffeo_of_common n S S S inferInstance inferInstance inferInstance c₀ c₁ std hnd d0 d1

/-- First 192-periodic Adams family (`n = 192k + 72`). -/
def H1 : Prop :=
  ∀ k : ℕ,
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (192 * k + 72 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (192 * k + 72))) S)
      (_ : letI := c₀; IsManifold (𝓡 (192 * k + 72)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (192 * k + 72)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (192 * k + 72)) (𝓡 (192 * k + 72))
        S _ c₀ S _ c₁ ∞)

/-- Second 192-periodic Adams family (`n = 192k + 144`). -/
def H2 : Prop :=
  ∀ k : ℕ,
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (192 * k + 144 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (192 * k + 144))) S)
      (_ : letI := c₀; IsManifold (𝓡 (192 * k + 144)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (192 * k + 144)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (192 * k + 144)) (𝓡 (192 * k + 144))
        S _ c₀ S _ c₁ ∞)

/-- Third 192-periodic Adams family (`n = 192k + 168`). -/
def H3 : Prop :=
  ∀ k : ℕ,
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (192 * k + 168 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (192 * k + 168))) S)
      (_ : letI := c₀; IsManifold (𝓡 (192 * k + 168)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (192 * k + 168)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (192 * k + 168)) (𝓡 (192 * k + 168))
        S _ c₀ S _ c₁ ∞)

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1.H1 := by
  intro h1 h2 h3 n hmod
  rcases hmod with h72 | h144 | h168
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 192 * k + 72 := ⟨n / 192, by omega⟩
    exact two_non_diffeo_refutes_smooth (192 * k + 72) (h1 k)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 192 * k + 144 := ⟨n / 192, by omega⟩
    exact two_non_diffeo_refutes_smooth (192 * k + 144) (h2 k)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 192 * k + 168 := ⟨n / 192, by omega⟩
    exact two_non_diffeo_refutes_smooth (192 * k + 168) (h3 k)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H1_R1
