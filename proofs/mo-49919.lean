import OMAStatements.S_mo_49919

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_49919.main := by
  intro C _ Z X Y u v f hf ⟨hc⟩
  have hcond : coyoneda.map f.op ≫ coyoneda.map u.op =
      coyoneda.map f.op ≫ coyoneda.map v.op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact congrArg Quiver.Hom.op hf
  refine ⟨hcond, ?_, ?_⟩
  · refine ⟨Fork.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)⟩
    · refine
        { app := fun W => TypeCat.ofHom fun x =>
            Cofork.IsColimit.desc hc (s.ι.app W x) (by
              have h := congrArg (fun α => α.app W x) s.condition
              simpa [coyoneda] using h)
          naturality := fun W W' k => by
            ext x
            apply Cofork.IsColimit.hom_ext hc
            have hnat := congrArg (fun α => α x) (s.ι.naturality k)
            have hcondW : u ≫ s.ι.app W x = v ≫ s.ι.app W x := by
              have h := congrArg (fun α => α.app W x) s.condition
              simpa [coyoneda] using h
            have hcondW' : u ≫ s.ι.app W' (s.pt.map k x) = v ≫ s.ι.app W' (s.pt.map k x) := by
              have h := congrArg (fun α => α.app W' (s.pt.map k x)) s.condition
              simpa [coyoneda] using h
            have h1 : f ≫ Cofork.IsColimit.desc hc (s.ι.app W x) hcondW = s.ι.app W x :=
              hc.fac (Cofork.ofπ (s.ι.app W x) hcondW) WalkingParallelPair.one
            have h2 : f ≫ Cofork.IsColimit.desc hc (s.ι.app W' (s.pt.map k x)) hcondW' =
                s.ι.app W' (s.pt.map k x) :=
              hc.fac (Cofork.ofπ (s.ι.app W' (s.pt.map k x)) hcondW') WalkingParallelPair.one
            change f ≫ Cofork.IsColimit.desc hc (s.ι.app W' (s.pt.map k x)) hcondW' =
              f ≫ (Cofork.IsColimit.desc hc (s.ι.app W x) hcondW ≫ k)
            rw [← Category.assoc, h1, h2]
            simpa [coyoneda] using hnat }
    · ext W x
      have hcondW : u ≫ s.ι.app W x = v ≫ s.ι.app W x := by
        have h := congrArg (fun α => α.app W x) s.condition
        simpa [coyoneda] using h
      have h1 : f ≫ Cofork.IsColimit.desc hc (s.ι.app W x) hcondW = s.ι.app W x :=
        hc.fac (Cofork.ofπ (s.ι.app W x) hcondW) WalkingParallelPair.one
      simpa [coyoneda] using h1
    · ext W x
      apply Cofork.IsColimit.hom_ext hc
      have hcondW : u ≫ s.ι.app W x = v ≫ s.ι.app W x := by
        have h := congrArg (fun α => α.app W x) s.condition
        simpa [coyoneda] using h
      have h1 : f ≫ Cofork.IsColimit.desc hc (s.ι.app W x) hcondW = s.ι.app W x :=
        hc.fac (Cofork.ofπ (s.ι.app W x) hcondW) WalkingParallelPair.one
      have h2 := congrArg (fun α => α.app W x) hm
      simpa [coyoneda] using h2.trans h1.symm
  · refine ⟨fun {F} g₁ g₂ hg => ?_⟩
    ext W x
    apply Cofork.IsColimit.hom_ext hc
    have h := congrArg (fun α => α.app W x) hg
    simpa [coyoneda] using h
