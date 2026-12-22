import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1

/-!
# Two prime ranges for carry retention

Compare the number of smooth windows with the number that pass the carry
tests below the cutoff for C = 2. Then compare that surviving set with
the windows that also pass the carry tests in the higher range for C ≥ 2.
The counting bounds compose without an independence assumption.
-/

-- Credit: @mrcoven94

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1_H2_R1

open Finset Classical

/-- Carry tests below the cutoff for C = 2 retain a fixed fraction of smooth windows. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ H : ℕ, ∀ m ≥ H,
      let S := (range (4 ^ m)).filter fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      let lower := fun t : ℕ =>
        ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / 2) →
          p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → ∃ j : ℕ,
            1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)
      S.card ≤ L * (S.filter lower).card

/-- Among windows that pass the lower range, the higher range retains a fixed fraction. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let S := (range (4 ^ m)).filter fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      let lower := fun t : ℕ =>
        ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / 2) →
          p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → ∃ j : ℕ,
            1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)
      let upper := fun t : ℕ =>
        ∀ p : ℕ, p.Prime → B < p → 2 ^ (m - m / 2) ≤ p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → ∃ j : ℕ,
            1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)
      (S.filter lower).card ≤ L * ((S.filter lower).filter upper).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1.H2 := by
  intro hLower hUpper k
  obtain ⟨L₁, B₁, hL₁, hk₁, lowerBound⟩ := hLower k
  obtain ⟨L₂, B₂, hL₂, _, upperBound⟩ := hUpper k
  refine ⟨L₁ * L₂, max B₁ B₂, Nat.mul_pos hL₁ hL₂, hk₁.trans (le_max_left _ _), ?_⟩
  intro B hB hB₂ hkB M hM hSmooth C hC
  obtain ⟨H₁, h₁⟩ := lowerBound B ((le_max_left _ _).trans hB) hB₂ hkB M hM hSmooth
  obtain ⟨H₂, h₂⟩ := upperBound B ((le_max_right _ _).trans hB) hB₂ hkB M hM hSmooth C hC
  refine ⟨max H₁ H₂, fun m hm => ?_⟩
  have first := h₁ m ((le_max_left _ _).trans hm)
  have second := h₂ m ((le_max_right _ _).trans hm)
  dsimp only at first second
  have count := first.trans (Nat.mul_le_mul_left L₁ second)
  rw [← Nat.mul_assoc] at count
  refine ⟨_, ?_, ?_, ?_, count⟩
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
  · intro t ht p hp hBp hpm hsq i hi hd
    obtain ⟨htLower, htUpper⟩ := mem_filter.mp ht
    by_cases hpLower : p < 2 ^ (m - m / 2)
    · exact (mem_filter.mp htLower).2 p hp hBp hpLower hsq i hi hd
    · exact htUpper p hp hBp (Nat.le_of_not_gt hpLower) hpm hsq i hi hd

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R1_H2_R1
