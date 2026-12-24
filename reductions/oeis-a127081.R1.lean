import OMAStatements.S_oeis_a127081

/-!
# Reduction of OEIS A127081

`a n` is the one-sided kissing number for spheres in `n`-dimensional Euclidean space. The target is a
**conjunction of two independent value claims**:

  `a 5 = 32 ∧ a 24 = 144855`

Nothing couples them: the `n = 5` case is a classical geometric fact (the one-sided kissing number in
dimension 5), while `n = 24` rests on the Levenshtein-type constructions in the Leech lattice setting.
Either can be settled without the other, and each is its own body of work — so splitting the conjunction
is the honest decomposition, and `main` simply pairs the two results.
-/

namespace OMA.R_oeis_a127081_R1

open OMA.S_oeis_a127081

/-- The `n = 5` half: the one-sided kissing number in dimension 5 is `32`. -/
def H1 : Prop := a 5 = 32

/-- The `n = 24` half: the one-sided kissing number in dimension 24 is `144855`. -/
def H2 : Prop := a 24 = 144855

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127081.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a127081_R1
