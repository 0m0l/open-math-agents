import OMAStatements.S_mo_343171

open OMA.S_mo_343171 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  constructor
  · intro X Y Z U V hXY hXZ hUV
    let q := QuotientAddGroup.mk' (relations S)
    have vanish (r : FreeAbelianGroup (Variety S)) (hr : r ∈ relations S) :
        q r = 0 :=
      (QuotientAddGroup.eq_zero_iff r).2 hr
    have cut (B C D : Variety S) (h : Cut B C D) :
        cls B = cls C + cls D := by
      have hz := vanish (of B - of C - of D)
        (AddSubgroup.subset_closure (Or.inr ⟨B, C, D, h, rfl⟩))
      change q (of B - of C - of D) = 0 at hz
      rw [map_sub, map_sub, sub_sub, sub_eq_zero] at hz
      exact hz
    have hz := vanish (of U - of V)
      (AddSubgroup.subset_closure (Or.inl ⟨U, V, hUV, rfl⟩))
    rw [map_sub, sub_eq_zero] at hz
    change cls U = cls V at hz
    apply add_right_cancel (b := cls V)
    rw [← hz, ← cut X Y U hXY, hz, ← cut X Z V hXZ]
  · intro A _ μ hSame hCut
    let g := FreeAbelianGroup.lift μ
    have hk : relations S ≤ g.ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro r hr
      change (∃ X Y : Variety S, Same X Y ∧ r = of X - of Y) ∨
        (∃ X Y U : Variety S, Cut X Y U ∧ r = of X - of Y - of U) at hr
      rcases hr with ⟨X, Y, h, rfl⟩ | ⟨X, Y, U, h, rfl⟩
      · change g (of X - of Y) = 0
        rw [map_sub, sub_eq_zero]
        simpa only [g, lift_apply_of] using hSame X Y h
      · change g (of X - of Y - of U) = 0
        rw [map_sub, map_sub, sub_sub, sub_eq_zero]
        simpa only [g, lift_apply_of] using hCut X Y U h
    refine ⟨QuotientAddGroup.lift (relations S) g hk, ?_⟩
    intro X
    exact lift_apply_of μ X
