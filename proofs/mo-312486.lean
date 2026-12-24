import OMAStatements.S_mo_312486

open scoped TensorProduct
open TensorProduct LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let S := k ∙ (1 : A)
  let m := LinearMap.mul' k A
  let q := S.mkQ.lTensor A
  let f := q.domRestrict (ker m)
  have kill (a : A) : q (a ⊗ₜ[k] 1) = 0 := by
    have h : S.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr
      (Submodule.subset_span (Set.mem_singleton _))
    simp [q, h]
  have hker (x : A ⊗[k] A) (hx : q x = 0) : m x ⊗ₜ[k] 1 = x := by
    have h : x ∈ ker (S.mkQ.lTensor A) := hx
    rw [lTensor_mkQ] at h
    obtain ⟨y,rfl⟩ := h
    clear hx
    induction y with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, add_tmul, hu, hv]
    | tmul a b =>
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp b.property
      simp only [lTensor_tmul, Submodule.subtype_apply, ← hc, m, mul'_apply,
        mul_one, tmul_smul, smul_tmul']
  have hb : Function.Bijective f := by
    constructor
    · refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
      have h := hker x.val hx
      simpa only [show m x.val = 0 from x.property, zero_tmul] using! h.symm
    · intro y
      obtain ⟨x,rfl⟩ := LinearMap.lTensor_surjective A S.mkQ_surjective y
      refine ⟨⟨x - m x ⊗ₜ[k] 1, ?_⟩, ?_⟩
      · simp [mem_ker, m]
      · change q (x - m x ⊗ₜ[k] 1) = q x
        rw [map_sub, kill, sub_zero]
  exact ⟨LinearEquiv.ofBijective f hb, fun _ => rfl⟩
