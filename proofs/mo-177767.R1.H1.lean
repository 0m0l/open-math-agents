import OMAReductions.R_mo_177767_R1

-- Credit: @bigdegenenergy.

theorem OMA.solution : OMA.R_mo_177767_R1.H1 := by
  intro α _ d χ hadd hconj hne e he
  let a : α ≃o α := e.trans d.symm
  let c : α ≃o α := (d.trans a.dual).trans d.symm
  let s : α ≃o α := (d.trans d.dual).trans (OrderIso.dualDual α).symm
  have hea (x : α) : d (a x) = e x := d.apply_symm_apply (e x)
  have hcd (x : α) : d (c x) = OrderDual.toDual (a (OrderDual.ofDual (d x))) :=
    d.apply_symm_apply _
  have hs (x : α) : s x = OrderDual.ofDual (d (OrderDual.ofDual (d x))) := rfl
  -- In application order, the square of e factors as a, c, then s.
  have hcomp : (a.trans c).trans s = OrderIso.refl α := by
    ext x
    change s (c (a x)) = x
    rw [hs, hcd (a x)]
    change OrderDual.ofDual (d (a (OrderDual.ofDual (d (a x))))) = x
    rw [hea (OrderDual.ofDual (d (a x))), hea x]
    exact he x
  have hid : (OrderIso.refl α).trans (OrderIso.refl α) = OrderIso.refl α := by
    ext x
    rfl
  have hzero : χ (OrderIso.refl α) = 0 := by
    have h := hadd (OrderIso.refl α) (OrderIso.refl α)
    rw [hid] at h
    have hc : χ (OrderIso.refl α) + 0 = χ (OrderIso.refl α) + χ (OrderIso.refl α) := by
      simpa only [add_zero] using h
    exact (add_left_cancel hc).symm
  have htwo : χ a + χ a = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hc : χ c = χ a := hconj a
  apply hne
  change χ s = 0
  calc
    χ s = χ ((a.trans c).trans s) := by rw [hadd, hadd, hc, htwo, zero_add]
    _ = 0 := by rw [hcomp, hzero]
