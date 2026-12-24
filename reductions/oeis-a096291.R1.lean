import OMAStatements.S_oeis_a096291

-- Reduction oeis-a096291.R1 of A096291: Sum of digits(product of nonzero digits(n^n)).
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split the infinitude conjecture into a concrete base witness and a successor/unboundedness step.

namespace OMA.R_oeis_a096291_R1

open OMA.S_oeis_a096291

/-- H1: the concrete base witness a(8) = a(9) = 27. -/
def H1 : Prop := a 8 = a 9

/-- H2: every positive matching index has a larger matching index. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → a n = a (n + 1) →
    ∃ m : ℕ, n < m ∧ 0 < m ∧ a m = a (m + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096291.main := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hN : ∀ N : ℕ, ∃ b : ℕ, N < b ∧ 0 < b ∧ a b = a (b + 1) := by
    intro N
    induction N with
    | zero =>
        refine ⟨8, ?_, ?_, ?_⟩
        · norm_num
        · norm_num
        · simpa [H1] using h1
    | succ N ih =>
        rcases ih with ⟨b, hbN, hbpos, hbeq⟩
        rcases h2 b hbpos hbeq with ⟨m, hbm, hmpos, hmeq⟩
        exact ⟨m, by omega, hmpos, hmeq⟩
  rcases hN N with ⟨b, hbN, hbpos, hbeq⟩
  exact ⟨b, ⟨hbpos, hbeq⟩, hbN⟩

end OMA.R_oeis_a096291_R1
