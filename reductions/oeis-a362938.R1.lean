import OMAStatements.S_oeis_a362938

-- Reduction oeis-a362938.R1 of A362938: a(n) = minimum number of pieces needed to dissect a regular n-sided polygon into a monotile, i.e. a polygonal tile which tiles the
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a362938_R1

open OMA.S_oeis_a362938

/-- The open half (Theobald's conjecture, minimality): no dissection of the regular `2t`-gon into
a monotile uses fewer than `t / 2` pieces. -/
def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ k : ℕ, Feasible (2 * t) k → t / 2 ≤ k

/-- The known half: the construction of Sloane and Theobald (Remark 1.6 of arXiv:2309.14866)
dissects the regular `2t`-gon into `t / 2` pieces that reassemble into a monotile. -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t → Feasible (2 * t) (t / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362938.main := by
  intro lower attain t ht
  refine ⟨attain t ht, ?_⟩
  rw [mem_lowerBounds]
  intro k hk
  exact lower t ht k hk

end OMA.R_oeis_a362938_R1
