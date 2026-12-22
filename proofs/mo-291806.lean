import OMAStatements.S_mo_291806

theorem OMA.solution : type_of% @OMA.S_mo_291806.main := by
  intro F E _ _ _ f hf hd A B hA hB p hp
  have hpA := (hA _).1 p.2
  have hpos : 0 < ‖(p : F)‖ := norm_pos_iff.2 hp
  have hfp : f p ≠ 0 := by rwa [← norm_ne_zero_iff, hf, norm_ne_zero_iff]
  let g : A →+* B := (f.comp A.subtype).codRestrict B fun a => (hB _).2 (by simpa [hf] using (hA _).1 a.2)
  let φ : A →+* B ⧸ Ideal.span {g p} := (Ideal.Quotient.mk _).comp g
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.1 hd (b : E) ‖(p : F)‖ hpos
    rw [dist_eq_norm] at hx
    refine ⟨⟨x, (hA _).2 ?_⟩, ?_⟩
    · rw [← hf, show f x = (b : E) + (f x - b) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((hB _).1 b.2) (by rw [norm_sub_rev]; exact hx.le.trans hpA))
    · rw [show φ _ = Ideal.Quotient.mk _ (g _) from rfl, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨⟨(f x - b) / f p, (hB _).2 (by rw [norm_div, hf, norm_sub_rev]; exact (div_le_one hpos).2 hx.le)⟩,
        Subtype.ext (by show f x - (b : E) = f p * ((f x - b) / f p); field_simp)⟩
  have hker : RingHom.ker φ = Ideal.span {p} := by
    ext a
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ => ⟨⟨(a : F) / p, (hA _).2 ?_⟩, Subtype.ext (by simp; field_simp)⟩, fun ⟨c, hc⟩ => ⟨g c, hc ▸ map_mul g p c⟩⟩
    have hc' : f a = f p * c := congrArg Subtype.val hc
    rw [norm_div, div_le_one hpos, ← hf a, ← hf p, hc', norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hB _).1 c.2)
  exact ⟨g, (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj),
    fun _ => rfl, fun _ => rfl⟩
