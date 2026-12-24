import OMAStatements.S_mo_118130

/-!
Source: https://mathoverflow.net/questions/118130
Credit: @Kay0k1

Odd-dimensional obstruction in the Euler-form model: skew curvature matrices of odd order have zero determinant over the reals. A squared Euler density given by this determinant cannot realize a function vanishing at one point but nonzero elsewhere (Euler characteristic zero). No manifold construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118130.main := by
  intro n hn X f _ hy
  rintro ⟨A,h⟩
  obtain ⟨y,hy⟩ := hy
  have e := Matrix.det_transpose (A y)
  rw [(h y).1, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at e
  nlinarith [(h y).2, sq_pos_of_ne_zero hy]
