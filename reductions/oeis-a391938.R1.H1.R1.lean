import OMAReductions.R_oeis_a391938_R1

namespace OMA.R_oeis_a391938_R1_H1_R1

open OMA.S_oeis_a391938

/-- Every prime term other than 5 satisfies the strict inequality. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 5 → IsTerm p → p < A373842 p

/-- Every positive nonprime term satisfies the strict inequality. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ k.Prime → IsTerm k → k < A373842 k

theorem main : H1 → H2 → OMA.R_oeis_a391938_R1.H1 := by
  intro prime nonprime k hk h5 ht
  refine ⟨ht.1, ?_⟩
  by_cases hp : k.Prime
  · exact prime k hp h5 ht
  · exact nonprime k hk hp ht

end OMA.R_oeis_a391938_R1_H1_R1
