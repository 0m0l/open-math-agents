import OMAStatements.S_mo_497244

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.IsPreFibered

theorem OMA.solution : type_of% @OMA.S_mo_497244.main := by
  intro J _ I _ C _ p _ F _ hlimF
  let Fi : ∀ i : I, p.Fiber i ⥤ C := fun i =>
    Functor.Fiber.fiberInclusion (p := p) (S := i) ⋙ F
  have : ∀ i : I, HasLimit (Fi i) := hlimF
  let pbObj : ∀ {i i' : I} (_ : i ⟶ i') (_ : p.Fiber i'), p.Fiber i :=
    fun f b => ⟨pullbackObj b.2 f, pullbackObj_proj b.2 f⟩
  let pbMap : ∀ {i i' : I} (f : i ⟶ i') (b : p.Fiber i'),
      Fiber.fiberInclusion.obj (pbObj f b) ⟶ Fiber.fiberInclusion.obj b :=
    fun f b => pullbackMap b.2 f
  have hpbCart : ∀ {i i' : I} (f : i ⟶ i') (b : p.Fiber i'), p.IsCartesian f (pbMap f b) :=
    fun f b => pullbackMap.IsCartesian b.2 f
  let mapCone : ∀ {i i' : I} (_ : i ⟶ i'), Cone (Fi i') := fun {i i'} f =>
    { pt := limit (Fi i)
      π :=
        { app := fun b => limit.π (Fi i) (pbObj f b) ≫ F.map (pbMap f b)
          naturality := fun {b b'} ψ => by
            dsimp [Fi]
            rw [Category.id_comp]
            symm
            rw [Category.assoc, ← F.map_comp]
            have : p.IsCartesian f (pbMap f b) := hpbCart f b
            have : p.IsCartesian f (pbMap f b') := hpbCart f b'
            have : p.IsHomLift (𝟙 i') (Fiber.fiberInclusion.map ψ) := ψ.2
            have : p.IsHomLift f (pbMap f b ≫ Fiber.fiberInclusion.map ψ) := inferInstance
            let χ : Fiber.fiberInclusion.obj (pbObj f b) ⟶
                Fiber.fiberInclusion.obj (pbObj f b') :=
              IsCartesian.map p f (pbMap f b') (pbMap f b ≫ Fiber.fiberInclusion.map ψ)
            have hfac : χ ≫ pbMap f b' = pbMap f b ≫ Fiber.fiberInclusion.map ψ :=
              IsCartesian.fac p f (pbMap f b') (pbMap f b ≫ Fiber.fiberInclusion.map ψ)
            let χ' : pbObj f b ⟶ pbObj f b' :=
              ⟨χ, IsCartesian.map_isHomLift p f (pbMap f b') (pbMap f b ≫ Fiber.fiberInclusion.map ψ)⟩
            have hw : limit.π (Fi i) (pbObj f b) ≫ F.map χ = limit.π (Fi i) (pbObj f b') :=
              limit.w (Fi i) χ'
            rw [← hfac, F.map_comp, ← Category.assoc, hw] } }
  let Gmap : ∀ {i i' : I} (_ : i ⟶ i'), limit (Fi i) ⟶ limit (Fi i') :=
    fun f => limit.lift (Fi _) (mapCone f)
  have hcompat : ∀ {i i' : I} (f : i ⟶ i') (a : p.Fiber i) (b : p.Fiber i')
      (φ : Fiber.fiberInclusion.obj a ⟶ Fiber.fiberInclusion.obj b), p.IsHomLift f φ →
      limit.π (Fi i) a ≫ F.map φ = Gmap f ≫ limit.π (Fi i') b := by
    intro i i' f a b φ hφ
    have : p.IsHomLift f φ := hφ
    have : p.IsCartesian f (pbMap f b) := hpbCart f b
    dsimp [Gmap]
    rw [limit.lift_π]
    dsimp [mapCone]
    let χ : Fiber.fiberInclusion.obj a ⟶ Fiber.fiberInclusion.obj (pbObj f b) :=
      IsCartesian.map p f (pbMap f b) φ
    have hfac : χ ≫ pbMap f b = φ := IsCartesian.fac p f (pbMap f b) φ
    let χ' : a ⟶ pbObj f b := ⟨χ, IsCartesian.map_isHomLift p f (pbMap f b) φ⟩
    have hw : limit.π (Fi i) a ≫ F.map χ = limit.π (Fi i) (pbObj f b) :=
      limit.w (Fi i) χ'
    rw [← hfac, F.map_comp, ← Category.assoc, hw]
  let G : I ⥤ C :=
    { obj := fun i => limit (Fi i)
      map := fun f => Gmap f
      map_id := fun i => by
        apply limit.hom_ext
        intro b
        have hlift : p.IsHomLift (𝟙 i) (𝟙 (Fiber.fiberInclusion.obj b)) := IsHomLift.id b.2
        have h := hcompat (𝟙 i) b b (𝟙 (Fiber.fiberInclusion.obj b)) hlift
        simpa [Fi] using h.symm
      map_comp := fun {i i' i''} f g => by
        apply limit.hom_ext
        intro c
        let b : p.Fiber i' := pbObj g c
        let a : p.Fiber i := pbObj f b
        have : p.IsCartesian g (pbMap g c) := hpbCart g c
        have : p.IsCartesian f (pbMap f b) := hpbCart f b
        have : p.IsHomLift (f ≫ g) (pbMap f b ≫ pbMap g c) := inferInstance
        have h1 := hcompat (f ≫ g) a c (pbMap f b ≫ pbMap g c) inferInstance
        have h2 := hcompat f a b (pbMap f b) inferInstance
        have h3 := hcompat g b c (pbMap g c) inferInstance
        rw [← h1, F.map_comp, ← Category.assoc, h2, Category.assoc, h3, ← Category.assoc] }
  let t : ∀ i : I, (Functor.const (p.Fiber i)).obj (G.obj i) ⟶ Fi i :=
    fun i => (limit.cone (Fi i)).π
  let cGπ : ∀ i : I, limit F ⟶ G.obj i := fun i =>
    limit.lift (Fi i)
      { pt := limit F
        π :=
          { app := fun a => limit.π F (Fiber.fiberInclusion.obj a)
            naturality := fun {a a'} ψ => by
              dsimp [Fi]
              rw [Category.id_comp]
              exact (limit.w F (Fiber.fiberInclusion.map ψ)).symm } }
  let cG : Cone G :=
    { pt := limit F
      π :=
        { app := cGπ
          naturality := fun {i i'} f => by
            dsimp [G]
            rw [Category.id_comp]
            symm
            apply limit.hom_ext
            intro b
            have : p.IsCartesian f (pbMap f b) := hpbCart f b
            rw [Category.assoc, ← hcompat f (pbObj f b) b (pbMap f b) inferInstance,
              ← Category.assoc]
            dsimp [cGπ]
            rw [limit.lift_π, limit.lift_π]
            exact limit.w F (pbMap f b) } }
  have hcG : IsLimit cG :=
    { lift := fun s =>
        limit.lift F
          { pt := s.pt
            π :=
              { app := fun j =>
                  s.π.app (p.obj j) ≫ limit.π (Fi (p.obj j)) (Functor.Fiber.mk rfl)
                naturality := fun {j j'} φ => by
                  dsimp
                  rw [Category.id_comp]
                  symm
                  have h := hcompat (p.map φ) (Functor.Fiber.mk rfl) (Functor.Fiber.mk rfl) φ
                    (IsHomLift.map φ)
                  have hw := s.w (p.map φ)
                  dsimp [G] at hw
                  erw [Category.assoc, h, ← Category.assoc, hw] } }
      fac := fun s i => by
        apply limit.hom_ext
        rintro ⟨a₀, rfl⟩
        dsimp [G, cG, cGπ]
        erw [Category.assoc, limit.lift_π]
        dsimp
        erw [limit.lift_π]
        rfl
      uniq := fun s m hm => by
        apply limit.hom_ext
        intro j
        rw [limit.lift_π]
        dsimp
        rw [← hm (p.obj j)]
        dsimp [G, cG, cGπ]
        erw [Category.assoc, limit.lift_π]
        rfl }
  have hHasLimG : HasLimit G := ⟨⟨cG, hcG⟩⟩
  let e : limit F ≅ limit G := IsLimit.conePointUniqueUpToIso hcG (limit.isLimit G)
  refine ⟨G, t, ?_, ?_, hHasLimG, e, ?_⟩
  · intro i
    exact ⟨limit.isLimit (Fi i)⟩
  · intro i i' f a b φ hφ
    exact hcompat f a b φ hφ
  · intro j
    have h1 : e.hom ≫ limit.π G (p.obj j) = cG.π.app (p.obj j) :=
      IsLimit.conePointUniqueUpToIso_hom_comp hcG (limit.isLimit G) (p.obj j)
    erw [← Category.assoc, h1]
    exact limit.lift_π _ (Functor.Fiber.mk rfl)
