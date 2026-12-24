import OMAReductions.R_oeis_a308247_R1

-- Reduction oeis-a308247.R1.H2.R1 of step oeis-a308247.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 by the five later terms. H1 is the `(20, 681179)` pair, the `a(8)` case.
H2 is the other four pairs. Together they give every pair in the list, which is H2.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1

/-- The `a(8)` pair: every positive `d < 681179` not divisible by a prime below `20`
is a difference of two `19`-smooth numbers, with the larger operand at most `4096 * 681179`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 681179 →
    (∀ p < 20, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 20, ∃ y ∈ Nat.smoothNumbers 20, x = y + d ∧ x ≤ 4096 * 681179

/-- The other four pairs. -/
def H2 : Prop :=
  ∀ s ∈ ([(24, 2516509), (30, 10772123), (32, 51292187), (38, 186323681)] :
      List (ℕ × ℕ)), ∀ d, 0 < d → d < s.2 →
    (∀ p < s.1, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers s.1, ∃ y ∈ Nat.smoothNumbers s.1, x = y + d ∧ x ≤ 4096 * s.2

theorem main : H1 → H2 → OMA.R_oeis_a308247_R1.H2 := by
  intro h1 h2 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · intro d hd hlt hrough
    exact h1 d hd hlt hrough
  · exact h2 (24, 2516509) (by simp)
  · exact h2 (30, 10772123) (by simp)
  · exact h2 (32, 51292187) (by simp)
  · exact h2 (38, 186323681) (by simp)

end OMA.R_oeis_a308247_R1_H2_R1
