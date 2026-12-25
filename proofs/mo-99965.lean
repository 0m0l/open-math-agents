import OMAStatements.S_mo_99965

/-!
Source: https://mathoverflow.net/questions/99965
Credit: @Kay0k1

Rank-one torsion obstruction: any faithful Galois action by scalars on a cyclic module over a commutative ring forces an abelian group. No construction in higher rank.
-/

theorem OMA.solution : type_of% @OMA.S_mo_99965.main := by
  intro G R _ _ ρ inj act lin g h
  apply inj
  funext x
  have hs (k : G) (y : R) : ρ k y = y * ρ k 1 := by
    simpa using lin k y 1
  rw [act, act, hs g (ρ h x), hs h (ρ g x), hs h x, hs g x]
  ring
