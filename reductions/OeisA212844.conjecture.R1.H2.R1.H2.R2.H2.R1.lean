import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1_H2_R2

/-!
# Reduction of OeisA212844.conjecture.R1.H2.R1.H2.R2.H2

Splits the step at `s = 1` (that is `v = 3`), where the finite table of the
retired `R2.H2` step already closes every instance, from the remaining
`s ≠ 1` cases.
-/

-- Reduction OeisA212844.conjecture.R1.H2.R1.H2.R2.H2.R1 of step OeisA212844.conjecture.R1.H2.R1.H2.R2.H2
-- Credit: @RainRat

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1

/-- The finite v = 3 table: every smooth-difference instance with v = 3 has an
explicit witness. This is the statement of the retired R2.H2 step. -/
def H1 : Prop :=
  ∀ h v : ℕ, v = 3 → Odd h → 13 ≤ h → 0 < v → 300 < 2 ^ v * h → h < 2 ^ (2 ^ v + 2 - v) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ v + 2 - v) - h → p ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2 ^ v * h

/-- The target step in the remaining cases s ≠ 1. -/
def H2 : Prop :=
  ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s → s ≠ 1 →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro htable hrest h s ho h13 h19 h21 hs v N hk hlt hsm hNc hmax
  by_cases hs1 : s = 1
  · have hv : v = 3 := by
      have h2 : s + 2 = 3 := by omega
      exact h2
    rw [hv] at hk hlt hsm ⊢
    exact htable h 3 rfl ho h13 (by norm_num) hk hlt hsm
  · exact hrest h s ho h13 h19 h21 hs hs1 hk hlt hsm hNc hmax

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2_H2_R1
