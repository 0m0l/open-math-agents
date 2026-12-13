import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H2.R1.H2.R1.H2.R1.H1`

Proves unconditionally that any two pairwise non-diffeomorphic smooth structures on the standard
topological `n`-sphere refute `SmoothConjectureFor.{0} n`, splitting `170 < n ≤ 186` (`n ≠ 176`)
by mod-4 congruence class into `n = 4k` (`k ∈ {43, 45, 46}`, `k ≠ 44`) and `n = 4k + 2`
(`43 ≤ k ≤ 46`, where `n ≠ 176` is eliminated).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

/-- Dimensions `n = 4k` with `43 ≤ k ≤ 46` and `k ≠ 44` (`n ∈ {172, 180, 184}`). -/
def H1 : Prop :=
  ∀ k : ℕ, 43 ≤ k → k ≤ 46 → k ≠ 44 →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) S)
      (_ : letI := c₀; IsManifold (𝓡 (4 * k)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (4 * k)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (4 * k)) (𝓡 (4 * k)) S _ c₀ S _ c₁ ∞)

/-- Dimensions `n = 4k + 2` with `43 ≤ k ≤ 46` (`n ∈ {174, 178, 182, 186}`); the exclusion
`n ≠ 176` is unconditionally eliminated. -/
def H2 : Prop :=
  ∀ k : ℕ, 43 ≤ k → k ≤ 46 →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k + 2 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k + 2))) S)
      (_ : letI := c₀; IsManifold (𝓡 (4 * k + 2)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (4 * k + 2)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (4 * k + 2)) (𝓡 (4 * k + 2))
        S _ c₀ S _ c₁ ∞)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn170 hn186 hmod h176
  by_cases h4 : n % 4 = 0
  · obtain ⟨k, hk1, hk2, hk44, rfl⟩ : ∃ k : ℕ, 43 ≤ k ∧ k ≤ 46 ∧ k ≠ 44 ∧ n = 4 * k :=
      ⟨n / 4, by omega, by omega, by omega, by omega⟩
    exact two_non_diffeo_refutes_smooth (4 * k) (h1 k hk1 hk2 hk44)
  · obtain ⟨k, hk1, hk2, rfl⟩ : ∃ k : ℕ, 43 ≤ k ∧ k ≤ 46 ∧ n = 4 * k + 2 :=
      ⟨n / 4, by omega, by omega, by omega⟩
    exact two_non_diffeo_refutes_smooth (4 * k + 2) (h2 k hk1 hk2)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H2_R1_H2_R1_H1_R1
