import OMAStatements.S_mo_455041

/-!
Source: https://mathoverflow.net/questions/455041
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the covering fact underlying the equivalence quoted in the post. Every compact Hausdorff space receives a surjection from an extremally disconnected compact Hausdorff space, so extremally disconnected spaces form a basis of the site. An explicit sheaf of anima on compact Hausdorff spaces that is not a hypersheaf is NOT constructed; infinity-sheaves are not formalized.
-/

open OMA.S_mo_455041

theorem OMA.solution : type_of% @OMA.S_mo_455041.main := by
  intro X
  exact ⟨X.presentation, CompHaus.presentation.π X,
    (CompHaus.epi_iff_surjective _).mp inferInstance⟩
