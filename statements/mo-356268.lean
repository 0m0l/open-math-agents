import Mathlib

/-!
# The category of groups is not cartesian closed

Source: https://mathoverflow.net/questions/356268, comments on the question. The question compares
a cartesian closed category `C` with its category `Grp(C)` of group objects. Comments answer the
cartesian closedness part: `Grp(C)` is pointed, so it cannot be cartesian closed, and, for
`C = Set`, the category `Grp` of groups is not cartesian closed.

Stated here for `C = Set`: whatever cartesian monoidal structure (a choice of finite products) is
put on Mathlib's category `GrpCat` of groups, it admits no monoidal closed structure, i.e. `GrpCat`
is not cartesian closed.

Credit: @yhay81

Not stated: the general claim for `Grp(C)` with `C` nontrivial, and the questions on
completeness, free group objects and references.
-/

namespace OMA.S_mo_356268

open CategoryTheory

theorem main : ∀ [CartesianMonoidalCategory GrpCat.{0}], IsEmpty (MonoidalClosed GrpCat.{0}) := by
  sorry

end OMA.S_mo_356268
