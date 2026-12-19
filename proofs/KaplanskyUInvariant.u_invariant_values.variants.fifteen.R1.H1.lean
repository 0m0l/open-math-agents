import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1

/-! If `15` is an anisotropic dimension of `F` and `16` is not, then `15` is the greatest one:
an anisotropic form in `m ≥ 16` variables restricts to an anisotropic form in `16` variables
(precompose with `funLeft` along the surjection `Fin m → Fin 16, i ↦ min i 15`, which is injective
on functions), so `16` would be an anisotropic dimension. -/

open QuadraticForm KaplanskyUInvariant in
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1.H1 := by
  unfold OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1.H1
  rintro ⟨F, _, _, h15, h16⟩
  refine ⟨F, inferInstance, inferInstance, h15, ?_⟩
  intro m hm
  by_contra hlt
  apply h16
  rw [mem_anisotropicDims_iff] at hm ⊢
  obtain ⟨Q, hQ⟩ := hm
  let f : Fin m → Fin 16 := fun i => ⟨min i.val 15, by omega⟩
  have hf : Function.Surjective f := by
    intro j
    have hj := j.isLt
    refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    show min j.val 15 = j.val
    omega
  refine ⟨Q.comp (LinearMap.funLeft F F f), ?_⟩
  intro v hv
  have h0 : LinearMap.funLeft F F f v = 0 := hQ _ hv
  exact LinearMap.funLeft_injective_of_surjective (R := F) (M := F) f hf
    (h0.trans (map_zero _).symm)
