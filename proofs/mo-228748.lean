import OMAStatements.S_mo_228748

/-!
Source: https://mathoverflow.net/questions/228748
Credit: @Kay0k1

Invisible odd-primary summand obstruction in the additive model of mod-two cohomology. Restriction from a sum with Z/3 is bijective on maps into every exponent-two group, whereas inclusion is not surjective. Not a construction of spectra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228748.main := by
  intro A B _ _ h
  have kill (f : (A × ZMod 3) →+ B) (z : ZMod 3) : f (0,z) = 0 := by
    have e : (0,z) + (0,z) + (0,z) = (0 : A × ZMod 3) := by
      ext <;> simp
      fin_cases z <;> decide
    have w := congrArg f e
    simpa only [map_add, h, zero_add, map_zero] using w
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f g e
    ext ⟨a,z⟩
    have w : f (a,0) = g (a,0) := DFunLike.congr_fun e a
    have de : (a,z) = (a,0) + (0,z) := by simp
    rw [de, map_add, map_add, kill, kill, w]
  · intro f
    exact ⟨f.comp (AddMonoidHom.fst A (ZMod 3)), by ext; rfl⟩
  · intro hs
    obtain ⟨x,hx⟩ := hs (0,1)
    exact zero_ne_one (congrArg Prod.snd hx : (0 : ZMod 3) = 1)
