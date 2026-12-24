import OMAStatements.S_mo_90088
open OMA.S_mo_90088 WeierstrassCurve
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
theorem ell (a : ℚ_[7]) (h : a ≠ 0) : (model a).IsElliptic := by
  constructor
  simp [model, Δ, b₂, b₄, b₆, b₈, h]
theorem jj (a : ℚ_[7]) (h : a ≠ 0) [(model a).IsElliptic] : (model a).j = 1728 := by
  rw [j, Units.val_inv_eq_inv_val]
  change (model a).Δ⁻¹ * (model a).c₄ ^ 3 = _
  simp [model, c₄, Δ, b₂, b₄, b₆, b₈] <;> field_simp <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_90088.main := by
  refine ⟨-1,1,by decide,by decide,by decide,by decide,ell _ (by norm_num),ell _ (by norm_num),@jj _ (by norm_num) (ell _ (by norm_num)),@jj _ (by norm_num) (ell _ (by norm_num)),by decide,by decide⟩
