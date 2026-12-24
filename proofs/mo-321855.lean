import OMAStatements.S_mo_321855
/- Source: https://mathoverflow.net/questions/321855
Credit: @Kay0k1
Two-orbit Shalika expansion: recover both germ values from a nonsingular pair of test functions by explicit inversion. Pointwise on the common domain, not existence of expansions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321855.main := by
  intro a b c d x y u v h hu hv
  subst u
  subst v
  constructor <;> apply (eq_div_iff h).mpr <;> ring
