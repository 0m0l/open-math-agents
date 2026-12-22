import OMAStatements.S_arxiv_2606_25641

namespace OMA.Aux2606_25641

theorem smul_inj {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R} {i : Fin n}
    (hi : IsUnit (v i)) {r s : R} (h : r • v = s • v) : r = s := by
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact hi.mul_right_cancel this

end OMA.Aux2606_25641

open OMA.S_arxiv_2606_25641 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨i, hi⟩
    refine ⟨?_, ?_⟩
    · have hinj : Function.Injective (LinearMap.toSpanSingleton R (Fin n → R) v) := by
        intro r s h
        simp only [LinearMap.toSpanSingleton_apply] at h
        exact OMA.Aux2606_25641.smul_inj hi h
      exact ⟨(LinearEquiv.ofInjective _ hinj).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v))⟩
    · refine ⟨LinearMap.ker (LinearMap.proj i), ?_⟩
      obtain ⟨u, hu⟩ := hi
      rw [isCompl_iff]
      constructor
      · rw [Submodule.disjoint_def]
        intro x hx hx2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hx2
        have : r = 0 := by
          have := congrArg (· * (↑u⁻¹ : R)) hx2
          simpa [← hu, mul_assoc] using this
        simp [this]
      · rw [codisjoint_iff, eq_top_iff]
        intro w _
        rw [Submodule.mem_sup]
        refine ⟨(w i * ↑u⁻¹) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
          w - (w i * ↑u⁻¹) • v, ?_, by abel⟩
        simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, ← hu]
        rw [mul_assoc, Units.inv_mul, mul_one, sub_self]
  · rintro P ⟨⟨e⟩, Q, hPQ⟩
    let f : (Fin n → R) →ₗ[R] R := e.symm.toLinearMap ∘ₗ Submodule.projectionOnto P Q hPQ
    set v : Fin n → R := (e 1 : Fin n → R) with hv
    have hfv : f v = 1 := by
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hv]
      rw [Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
    refine ⟨v, ?_, ?_⟩
    · by_contra hcon
      simp only [Primitive, not_exists] at hcon
      have hsum : f v = ∑ j, v j * f (Pi.single j 1) := by
        conv_lhs => rw [show v = ∑ j, v j • Pi.single j (1 : R) by
          ext k; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        simp [map_smul]
      have hmem : f v ∈ IsLocalRing.maximalIdeal R := by
        rw [hsum]
        exact Ideal.sum_mem _ (fun j _ =>
          Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hcon j)))
      rw [hfv] at hmem
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        ((Ideal.eq_top_iff_one _).2 hmem)
    · apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact (e 1).2
      · intro p hp
        rw [Submodule.mem_span_singleton]
        refine ⟨e.symm ⟨p, hp⟩, ?_⟩
        have : e.symm ⟨p, hp⟩ • e 1 = ⟨p, hp⟩ := by
          rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
        exact congrArg Subtype.val this
  · rintro v w ⟨i, hi⟩ ⟨j, hj⟩
    constructor
    · intro hspan
      have hw : w ∈ Submodule.span R {v} := hspan ▸ Submodule.mem_span_singleton_self w
      have hv : v ∈ Submodule.span R {w} := hspan.symm ▸ Submodule.mem_span_singleton_self v
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hv
      have hsr : (s * r) • v = (1 : R) • v := by rw [mul_smul, hr, hs, one_smul]
      have h1 := OMA.Aux2606_25641.smul_inj hi hsr
      have hu : IsUnit r := IsUnit.of_mul_eq_one_right s h1
      refine ⟨hu.unit, by simpa using hr, ?_⟩
      intro u' hu'
      apply Units.ext
      apply OMA.Aux2606_25641.smul_inj hi
      rw [hu', IsUnit.unit_spec, hr]
    · rintro ⟨u, hu, _⟩
      rw [← hu]
      exact (Submodule.span_singleton_smul_eq u.isUnit v).symm
