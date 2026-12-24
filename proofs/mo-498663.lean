import OMAStatements.S_mo_498663

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := by
  intro E inst
  have invariant (z w : E) (hz : z ∈ Subgroup.center E)
      (hw : w ∈ Subgroup.center E) (x y : E) :
      (z * x) * (w * y) * (z * x)⁻¹ * (w * y)⁻¹ =
        x * y * x⁻¹ * y⁻¹ := by
    have cancel (a : E) (ha : a ∈ Subgroup.center E) (b : E) :
        a * b * a⁻¹ = b := by
      rw [← Subgroup.mem_center_iff.mp ha b, mul_inv_cancel_right]
    rw [mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc,
      mul_assoc z x, mul_assoc z, cancel z hz,
      ← mul_assoc x w, Subgroup.mem_center_iff.mp hw x,
      mul_assoc w x, mul_assoc w, mul_assoc w, cancel w hw]
  refine ⟨invariant, ?_⟩
  choose r hr using (QuotientGroup.mk_surjective :
    Function.Surjective (QuotientGroup.mk : E → E ⧸ Subgroup.center E))
  refine ⟨fun a b => r a * r b * (r a)⁻¹ * (r b)⁻¹, ?_⟩
  intro x y
  have h (a : E) : r (QuotientGroup.mk a) / a ∈ Subgroup.center E :=
    QuotientGroup.eq_iff_div_mem.mp (hr (QuotientGroup.mk a))
  simpa only [div_mul_cancel] using invariant _ _ (h x) (h y) x y
