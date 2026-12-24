import OMAStatements.S_mo_296336

/-!
Source: https://mathoverflow.net/questions/296336
Credit: @Kay0k1

Numerical obstruction only: for a smooth connected double cover of a rational conductor, assuming Riemann-Hurwitz and genus at least two, possible branch counts are exactly the even integers at least six at the numerical level. No surface construction.
-/

open OMA.S_mo_296336

theorem OMA.solution : type_of% @OMA.S_mo_296336.main := by
  intro b
  constructor
  · rintro ⟨g,hg,e⟩; omega
  · intro h; exact ⟨b / 2 - 1, by omega, by omega⟩
