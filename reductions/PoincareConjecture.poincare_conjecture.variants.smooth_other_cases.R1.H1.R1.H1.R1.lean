import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1
import Mathlib.NumberTheory.Bernoulli

/-!
# Kervaire–Milnor `bP_{4k}` Unoriented Order Reduction for Exotic `(4k - 1)`-Spheres

Splits `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1`
(existence of an exotic `(4k - 1)`-sphere for every `k ≥ 2`) into:

* `H1` (number-theoretic order lower bound): for every `k ≥ 2`, the even-index Bernoulli
  number `bernoulli (2 * k)` is nonzero, so the unoriented Kervaire–Milnor class count
  `|bP_{4k}| / 2 + 1 = 2^(2k - 2) * (2^(2k - 1) - 1) * num(|4 B_{2k} / k|) / 2 + 1` is at
  least `15` (and in particular at least `2`).
* `H2` (unoriented Kervaire–Milnor `bP_{4k}` realization): for every `k ≥ 2`, there exist
  `|bP_{4k}| / 2 + 1` pairwise non-diffeomorphic smooth manifolds homeomorphic to `S^{4k - 1}`.

`main` writes `n = 4 * k - 1` (`k ≥ 2`), extracts two distinct smooth manifolds `M 0`, `M 1`
from `H2` using `H1`, and observes by symmetry and transitivity of `Diffeomorph` that at least
one of them cannot be diffeomorphic to the standard sphere.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- Kervaire–Milnor unoriented order lower bound: `|bP_{4k}| / 2 + 1 ≥ 15` for all `k ≥ 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    15 ≤ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs / 2 + 1

/-- Unoriented Kervaire–Milnor `bP_{4k}` realization: for every `k ≥ 2`, there are
`|bP_{4k}| / 2 + 1` pairwise non-diffeomorphic smooth structures on the topological
`(4k - 1)`-sphere. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let N := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs / 2 + 1
    ∃ (M : Fin N → Type) (_ : ∀ i, TopologicalSpace (M i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) (M i))
      (_ : ∀ i, IsManifold (𝓡 (4 * k - 1)) ∞ (M i))
      (_ : ∀ i, M i ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1),
      ∀ i j : Fin N, i ≠ j →
        IsEmpty (M i ≃ₘ⟮𝓡 (4 * k - 1), 𝓡 (4 * k - 1)⟯ M j)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1.H1 := by
  intro h1 h2 n hn hmod
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 2 ≤ k ∧ n = 4 * k - 1 := ⟨(n + 1) / 4, by omega, by omega⟩
  set N := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
    (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs / 2 + 1
  have hN : 15 ≤ N := h1 k hk
  obtain ⟨M, t, c, s, e, hnd⟩ := h2 k hk
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  let _ : TopologicalSpace (M i0) := t i0
  let _ : TopologicalSpace (M i1) := t i1
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) (M i0) := c i0
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * k - 1))) (M i1) := c i1
  have : IsManifold (𝓡 (4 * k - 1)) ∞ (M i0) := s i0
  have : IsManifold (𝓡 (4 * k - 1)) ∞ (M i1) := s i1
  by_cases h0 : IsEmpty (M i0 ≃ₘ⟮𝓡 (4 * k - 1), 𝓡 (4 * k - 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 * k - 1 + 1))) 1)
  · exact ⟨M i0, t i0, c i0, s i0, e i0, h0⟩
  · rw [not_isEmpty_iff] at h0
    obtain ⟨d0⟩ := h0
    refine ⟨M i1, t i1, c i1, s i1, e i1, ⟨fun d1 => ?_⟩⟩
    exact (hnd i0 i1 hne).false (d0.trans d1.symm)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1
