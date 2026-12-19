import OMAStatements.S_mo_61391
import Mathlib.GroupTheory.ResiduallyFinite

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_61391_R1

open OMA.S_mo_61391 (HasZipperAction IsSofic permDist)

/-- Residual finiteness gives sofic approximations without any zipper assumption. -/
def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ], Group.ResiduallyFinite Γ → IsSofic Γ

/-- The remaining case is a zipper group that is not residually finite. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ], ¬ Group.ResiduallyFinite Γ → HasZipperAction Γ → IsSofic Γ

theorem main : H1 → H2 → type_of% @OMA.S_mo_61391.main := by
  classical
  intro h₁ h₂ Γ _ hZ
  by_cases hRF : Group.ResiduallyFinite Γ
  · exact h₁ Γ hRF
  · exact h₂ Γ hRF hZ

end OMA.R_mo_61391_R1
