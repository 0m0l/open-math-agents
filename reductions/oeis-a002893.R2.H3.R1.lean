import OMAReductions.R_oeis_a002893_R2

-- Reduction oeis-a002893.R2.H3.R1 of step oeis-a002893.R2.H3
-- Credit: @TheBeems

namespace OMA.R_oeis_a002893_R2_H3_R1

/-- The binary-successor degrees, where the monic reciprocal can only factor
if it has an integer root. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Irreducible (OMA.S_oeis_a002893.g (2 ^ m + 1))

/-- The remaining odd degrees after the two exclusions. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) →
    Irreducible (OMA.S_oeis_a002893.g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R2.H3 := by
  intro binarySuccessor remaining n hn hnLarge hnNotPrimePower
  by_cases h : ∃ m : ℕ, 1 ≤ m ∧ n = 2 ^ m + 1
  · obtain ⟨m, hm, heq⟩ := h
    rw [heq]
    exact binarySuccessor m hm
  · exact remaining n hn hnLarge hnNotPrimePower (fun m hm heq => h ⟨m, hm, heq⟩)

end OMA.R_oeis_a002893_R2_H3_R1
