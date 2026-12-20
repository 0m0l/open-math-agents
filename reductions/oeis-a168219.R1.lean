import OMAStatements.S_oeis_a168219

-- Reduction oeis-a168219.R1 of A168219: Naturals n for which 1 + 10*n^3 (A168147) is prime.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the infinitude conjecture into a concrete base witness and a successor/unboundedness step.

namespace OMA.R_oeis_a168219_R1

open OMA.S_oeis_a168219

/-- H1: the concrete base witness 1 in a168219Set (1 + 10*1^3 = 11 is prime). -/
def H1 : Prop := 1 ∈ a168219Set

/-- H2: every n in a168219Set has a larger m in a168219Set. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ a168219Set → ∃ m : ℕ, n < m ∧ m ∈ a168219Set

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a168219.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hN : ∀ N : ℕ, ∃ b : ℕ, N < b ∧ b ∈ a168219Set := by
    intro N
    induction N with
    | zero =>
        refine ⟨1, ?_, ?_⟩
        · norm_num
        · exact h1
    | succ N ih =>
        rcases ih with ⟨b, hbN, hbmem⟩
        rcases h2 b hbmem with ⟨m, hbm, hmem⟩
        exact ⟨m, by omega, hmem⟩
  rcases hN N with ⟨b, hbN, hbmem⟩
  exact ⟨b, hbmem, hbN⟩

end OMA.R_oeis_a168219_R1
