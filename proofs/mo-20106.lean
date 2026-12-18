import OMAStatements.S_mo_20106

-- Problem: fundamental theorem of symmetric polynomials (MathOverflow 20106)
-- Upstream: formal-conjectures statements/mo-20106.lean (declaration OMA.S_mo_20106.main)
-- Credit: @yhay81
-- This is Mathlib's fundamental theorem of symmetric polynomials (injectivity by comparing leading
-- monomials in the lexicographic order, surjectivity by well-founded induction on the leading
-- monomial).

theorem OMA.solution : type_of% @OMA.S_mo_20106.main := by
  intro R _ n
  exact MvPolynomial.esymmAlgHom_fin_bijective R n
