import OMAStatements.S_mo_378498

open OMA.S_mo_378498 AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_378498.main := by
  intro k _ _ X _ f D _ _ _ L hBPF hSIO hdim
  letI : Module k Γ(L.sheaf, ⊤) := Module.compHom _ (constants f)
  rcases hSIO with ⟨s, t, p, _, _, _, _, hst⟩
  rcases hBPF p with ⟨u, _, hu⟩
  let g : (Fin 3 → k) →ₗ[k] Γ(L.sheaf, ⊤) :=
    { toFun := fun v => v 0 • s + v 1 • t + v 2 • u
      map_add' := fun v w => by
        simp [add_smul]
        abel
      map_smul' := fun c v => by
        simp [smul_add, mul_smul] }
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · rw [lt_top_iff_ne_top]
    intro htop
    have hsurj : Function.Surjective g := LinearMap.range_eq_top.mp htop
    have hle : Module.finrank k Γ(L.sheaf, ⊤) ≤ Module.finrank k (Fin 3 → k) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_fin_fun] at hle
    omega
  · intro x
    by_cases hxp : x = p
    · subst hxp
      refine ⟨u, ⟨fun i => if i = 2 then 1 else 0, ?_⟩, hu⟩
      simp [g]
    · rcases hst x hxp with hs | ht
      · refine ⟨s, ⟨fun i => if i = 0 then 1 else 0, ?_⟩, hs⟩
        simp [g]
      · refine ⟨t, ⟨fun i => if i = 1 then 1 else 0, ?_⟩, ht⟩
        simp [g]
