import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# MathOverflow 511573: Is $\mathbf{FreeAb}^\mathrm{op}$ accessible?

Source: https://mathoverflow.net/questions/511573

Question: Let $\mathbf{FreeAb}$ be the full subcategory of $\mathbf{Ab}$ consisting of free
abelian groups. Is $\mathbf{FreeAb}^\mathrm{op}$ an accessible category (equivalently, is
$\mathbf{FreeAb}$ coaccessible)?
-/

namespace OMA.S_mo_511573

open CategoryTheory

/-- The full subcategory of `AddCommGrpCat.{0}` consisting of free abelian groups. -/
abbrev FreeAb : Type 1 :=
  ObjectProperty.FullSubcategory (fun A : AddCommGrpCat.{0} => Module.Free ℤ A)

/-- Statement of MathOverflow 511573: `FreeAbᵒᵖ` is an accessible category. -/
theorem main : IsAccessibleCategory.{0} FreeAbᵒᵖ := by
  sorry

end OMA.S_mo_511573
