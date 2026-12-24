import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2.R1.H2`

Eliminates arbitrary manifold carriers and homeomorphisms by realizing non-diffeomorphic smooth
atlases directly on the standard topological sphere, proves `k = 3` is impossible in the odd-`k`
Browder regime and reduces `p ∣ 2m + 2` to `p ∣ m + 1` for odd prime `p`, splitting into even-`k`
(`n = 8m + 1`, odd-prime hypothesis eliminated) and odd-`k` (`n = 8m + 5`, `m ≥ 2`).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1_H2_R1

open PoincareConjecture
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

/-- When `k = 2m + 1` has an odd prime divisor `p ∣ k + 1 = 2(m + 1)`, we must have `2 ≤ m`
and `p ∣ m + 1` (ruling out `k = 1, 3` where `k + 1 ∈ {2, 4}`). -/
private theorem odd_k_prime_reduction (k m p : ℕ) (hk : 2 ≤ k) (hkm : k = 2 * m + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ k + 1) :
    2 ≤ m ∧ p ∣ m + 1 := by
  have h2m : k + 1 = 2 * (m + 1) := by omega
  rw [h2m] at hdiv
  have hpm : p ∣ m + 1 := by
    rcases hp.dvd_mul.mp hdiv with hp_dvd_2 | hpm
    · exfalso
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
      have hge : 2 ≤ p := hp.two_le
      omega
    · exact hpm
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq : m = 1 := by omega
    rw [hm_eq] at hpm
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpm
    have hge : 2 ≤ p := hp.two_le
    omega
  exact ⟨hm2, hpm⟩

/-- Even-`k` Browder regime (`n = 8m + 1`, `m ≥ 1`): `k + 1 = 2m + 1 ≥ 3` is automatically
odd so the odd-prime-divisor hypothesis is completely eliminated, and both smooth structures
are realized directly on the standard topological `(8m + 1)`-sphere. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (8 * m + 1 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (8 * m + 1))) S)
      (_ : letI := c₀; IsManifold (𝓡 (8 * m + 1)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (8 * m + 1)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (8 * m + 1)) (𝓡 (8 * m + 1))
        S _ c₀ S _ c₁ ∞)

/-- Odd-`k` Browder regime (`n = 8m + 5`, `m ≥ 2` with an odd prime dividing `m + 1`):
`k = 3` (`m = 1`) is unconditionally excluded and both smooth structures are realized
directly on the standard topological `(8m + 5)`-sphere. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m + 1) →
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (8 * m + 5 + 1))) 1
    ∃ (c₀ c₁ : ChartedSpace (EuclideanSpace ℝ (Fin (8 * m + 5))) S)
      (_ : letI := c₀; IsManifold (𝓡 (8 * m + 5)) ∞ S)
      (_ : letI := c₁; IsManifold (𝓡 (8 * m + 5)) ∞ S),
      IsEmpty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 (8 * m + 5)) (𝓡 (8 * m + 5))
        S _ c₀ S _ c₁ ∞)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hodd
  by_cases heven : k % 2 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ k = 2 * m := ⟨k / 2, by omega, by omega⟩
    obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h1 m hm
    have h8 : 4 * (2 * m) + 1 = 8 * m + 1 := by omega
    rw [h8]
    exact ⟨_, _, inferInstance, inferInstance, c₀, c₁, s₀, s₁,
      ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, hnd⟩
  · obtain ⟨m, hkm⟩ : ∃ m : ℕ, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    obtain ⟨p, hp, hp2, hdiv⟩ := hodd
    obtain ⟨hm2, hpm⟩ := odd_k_prime_reduction k m p hk hkm hp hp2 hdiv
    subst hkm
    obtain ⟨c₀, c₁, s₀, s₁, hnd⟩ := h2 m hm2 ⟨p, hp, hp2, hpm⟩
    have h8 : 4 * (2 * m + 1) + 1 = 8 * m + 5 := by omega
    rw [h8]
    exact ⟨_, _, inferInstance, inferInstance, c₀, c₁, s₀, s₁,
      ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, hnd⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1_H2_R1
