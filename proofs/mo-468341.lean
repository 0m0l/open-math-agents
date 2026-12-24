import OMAStatements.S_mo_468341

/-!
Source: https://mathoverflow.net/questions/468341
Credit: @Kay0k1

U(2) at level two: single positive-frequency particle shell of four fermions. The two-particle character splits into the flavor triplet times the color determinant and the color triplet times the flavor determinant. This is a torus character identity, not the affine branching theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468341.main := by
  intro a b u v
  ring
