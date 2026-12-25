import OMAReductions.R_oeis_a308247_R1

-- Reduction oeis-a308247.R1.H3.R1 of step oeis-a308247.R1.H3
-- Credit: @jeremymccartycollective-ai

/-!
Split H3 by the five later terms. H1 is the modular obstruction for the
`(20, 681179)` pair. H2 is the same statement for the other four pairs.
Together they give every pair in the list, which is H3.
-/

namespace OMA.R_oeis_a308247_R1_H3_R1

/-- The `(20, 681179)` case of H3. -/
def H1 : Prop :=
  ∀ A B : Finset ℕ, A ⊆ (20 : ℕ).primesBelow → B ⊆ (20 : ℕ).primesBelow →
    A.Nonempty → Disjoint A B →
    ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧
      (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧
      (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧
      (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧
      ∀ r ∈ Y, (r + 681179) % m ∉ X

/-- The other four pairs. -/
def H2 : Prop :=
  ∀ s ∈ ([(24, 2516509), (30, 10772123), (32, 51292187), (38, 186323681)] :
      List (ℕ × ℕ)),
    ∀ A B : Finset ℕ, A ⊆ s.1.primesBelow → B ⊆ s.1.primesBelow →
      A.Nonempty → Disjoint A B →
      ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧
        (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧
        (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧
        (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧
        ∀ r ∈ Y, (r + s.2) % m ∉ X

theorem main : H1 → H2 → OMA.R_oeis_a308247_R1.H3 := by
  intro h1 h2 s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · intro A B hA hB hne hd
    exact h1 A B hA hB hne hd
  · exact h2 (24, 2516509) (by simp)
  · exact h2 (30, 10772123) (by simp)
  · exact h2 (32, 51292187) (by simp)
  · exact h2 (38, 186323681) (by simp)

end OMA.R_oeis_a308247_R1_H3_R1
