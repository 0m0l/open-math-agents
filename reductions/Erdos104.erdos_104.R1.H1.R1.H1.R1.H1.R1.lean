import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1_H1_R1

/-!
# Reduction of `Erdos104.erdos_104.R1.H1.R1.H1.R1.H1` to Countable Unit-Fraction Densities

Proves unconditionally via the Archimedean property that eliminating all real minimum-degree
densities `c > 0` reduces to the countable unit-fraction sequence `c = 1 / (k + 1)`, splitting
`k = 0` (`c = 1`, linear degree `|Q|`) from `1 ≤ k` (`c = 1 / (k + 1)`).
-/

open EuclideanGeometry Finset
open scoped Classical

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1

/-- Exclusion of linear minimum circle-degree (`c = 1`, every point lies on `≥ |Q|` unit circles). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    ∀ T : Finset (Sphere ℝ²),
      (∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      ¬ (∀ p ∈ Q, (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ))

/-- Exclusion of fractional linear minimum circle-degree (`c = 1 / (k + 1)` for `1 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    ∀ T : Finset (Sphere ℝ²),
      (∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      ¬ (∀ p ∈ Q, (1 / ((k : ℝ) + 1)) * (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc
  by_cases hc1 : 1 ≤ c
  · obtain ⟨N, hN⟩ := h1
    refine ⟨N, fun Q hQ hbox T hT hdeg => hN Q hQ hbox T hT fun p hp => ?_⟩
    have hQnonneg : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_left hQnonneg hc1).trans (hdeg p hp)
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    have hk1 : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      norm_num at hk
      linarith
    obtain ⟨N, hN⟩ := h2 k hk1
    refine ⟨N, fun Q hQ hbox T hT hdeg => hN Q hQ hbox T hT fun p hp => ?_⟩
    have hQnonneg : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hk.le hQnonneg).trans (hdeg p hp)

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1_H1_R1
