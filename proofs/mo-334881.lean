import OMAStatements.S_mo_334881

-- Term-mode skeleton; the commute part conjugates the H-equation at g^-1 h g by s g and (r g)^-1 and lets simpa cancel.
theorem OMA.solution : type_of% @OMA.S_mo_334881.main := fun H hn _ r s e => by
  unfold OMA.S_mo_334881.discrepancy
  exact ⟨fun g h hh => by simp [← e h hh, mul_assoc], fun g h hh => by simpa [← e h hh, mul_assoc, commute_iff_eq] using congrArg (s g * · * (r g)⁻¹) (e _ (hn.conj_mem' h hh g)), fun g k => by simp [mul_assoc], fun ⟨a,ha⟩ => ⟨a, fun h hh => mul_inv_eq_iff_eq_mul.1 ((e h hh).trans (ha h)).symm, by simp [ha]⟩, fun ⟨a,_,ha⟩ => ⟨a, fun g => mul_right_cancel (ha g)⟩⟩
