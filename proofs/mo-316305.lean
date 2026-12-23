import OMAStatements.S_mo_316305
/-- `pull` is injective by duality, hence bijective by equal rank; so `H = pull a`, and an infinite
fiber would contain a curve on which `H` has degree zero, contradicting ampleness. -/
theorem OMA.solution : type_of% @OMA.S_mo_316305.main := by
  intro X Y V W T U _ _ _ _ _ _ g regular closed curve pull complement P Q deg H hfin hcl hcurve
    hP hQ hdeg hpos hrank
  apply hfin
  have hinj : Function.Injective pull := by
    intro a b hab
    apply hP
    intro t
    rw [← hQ a t, ← hQ b t, hab]
  have hsurj : Function.Surjective pull := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hrank]
  obtain ⟨a, rfl⟩ := hsurj H
  intro y
  by_contra hinf
  obtain ⟨D, hD, hDZ⟩ := hcurve _ (hcl y) hinf
  have := hdeg a D hD y (fun x hx => hDZ hx)
  have := hpos D hD
  linarith
