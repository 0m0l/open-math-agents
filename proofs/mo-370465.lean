import OMAStatements.S_mo_370465

open OMA.S_mo_370465
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_370465.main := by
  intro X Y f hf
  have hloc : Sheaf.IsLocallySurjective f := by
    constructor
    intro T s
    obtain ⟨U, g, l, hfin, het, hsurj, hl, _⟩ := hf T s
    letI : Surjective g := ⟨hsurj⟩
    have hcov := Precoverage.generate_mem_toGrothendieck g.singleton_mem_fppfPrecoverage
    apply Scheme.fppfTopology.superset_covering _ hcov
    rw [Sieve.generate_le_iff]
    intro V a ha
    cases ha
    exact ⟨⟨l⟩, hl⟩
  haveI : Epi f := (Sheaf.isLocallySurjective_iff_epi f).mp hloc
  haveI : EffectiveEpi f := (regularEpiOfEpi f).effectiveEpi
  exact ⟨isColimitCoforkOfEffectiveEpi f _ (pullback.isLimit f f)⟩
