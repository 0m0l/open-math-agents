import OMAStatements.S_mo_84259

open CategoryTheory CategoryTheory.Bicategory

namespace OMA.S_mo_84259

variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  {x y z : A}

private theorem join {f f' : x ⟶ y} {g g' : y ⟶ z}
    (h : Zigzag f f') (k : Zigzag g g') : Zigzag (f ≫ g) (f' ≫ g') :=
  (zigzag_obj_of_zigzag (postcomp x g) h).trans (zigzag_obj_of_zigzag (precomp z f') k)

private theorem sandwich {f : x ⟶ y} {g : y ⟶ x} {s : y ⟶ z} {t : z ⟶ y}
    (h : Zigzag (f ≫ g) (𝟙 x)) (k : Zigzag (s ≫ t) (𝟙 y)) :
    Zigzag ((f ≫ s) ≫ (t ≫ g)) (𝟙 x) := by
  calc
    Zigzag ((f ≫ s) ≫ (t ≫ g)) (f ≫ s ≫ t ≫ g) := Zigzag.of_hom (α_ f s (t ≫ g)).hom
    Zigzag _ (f ≫ (s ≫ t) ≫ g) := Zigzag.of_hom (f ◁ (α_ s t g).inv)
    Zigzag _ (f ≫ 𝟙 y ≫ g) := join (.refl _) (join k (.refl _))
    Zigzag _ (f ≫ g) := Zigzag.of_hom (f ◁ (λ_ g).hom)
    Zigzag _ (𝟙 x) := h

private theorem chain (h : Equivalent x y) (k : Equivalent y z) : Equivalent x z := by
  obtain ⟨f, g, a, b⟩ := h
  obtain ⟨s, t, c, d⟩ := k
  exact ⟨f ≫ s, t ≫ g, sandwich a c, sandwich d b⟩

private theorem preserve (F : A ⥤ᵖ B) {f : x ⟶ y} {g : y ⟶ x}
    (h : Zigzag (f ≫ g) (𝟙 x)) : Zigzag (F.map f ≫ F.map g) (𝟙 (F.obj x)) :=
  (Zigzag.of_hom (F.mapComp f g).inv).trans
    ((zigzag_obj_of_zigzag (F.mapFunctor x x) h).trans (Zigzag.of_hom (F.mapId x).hom))

private theorem liftBack {W : LocalTheory} {F : A ⥤ᵖ B} (h : DK W F)
    (e : Equivalent (F.obj x) (F.obj y)) : Equivalent x y := by
  obtain ⟨u, v, a, b⟩ := e
  obtain ⟨f, hf⟩ := W.onto _ (h.1 x y) u
  obtain ⟨g, hg⟩ := W.onto _ (h.1 y x) v
  refine ⟨f, g, W.reflect _ (h.1 x x) _ _ ?_, W.reflect _ (h.1 y y) _ _ ?_⟩
  · exact (Zigzag.of_hom (F.mapComp f g).hom).trans
      ((join hf hg).trans (a.trans (Zigzag.of_hom (F.mapId x).inv)))
  · exact (Zigzag.of_hom (F.mapComp g f).hom).trans
      ((join hg hf).trans (b.trans (Zigzag.of_hom (F.mapId y).inv)))

private theorem preLoop {f : x ⟶ y} {g : y ⟶ x} (z : A)
    (h : Zigzag (f ≫ g) (𝟙 x)) : Zigzag (precomp z g ⋙ precomp z f) (𝟭 (x ⟶ z)) :=
  (Zigzag.of_hom (associatorNatIsoRight f g z).inv).trans
    ((zigzag_obj_of_zigzag (precomposing x x z) h).trans
      (Zigzag.of_hom (leftUnitorNatIso x z).hom))

private theorem postLoop {f : x ⟶ y} {g : y ⟶ x} (z : A)
    (h : Zigzag (f ≫ g) (𝟙 x)) : Zigzag (postcomp z f ⋙ postcomp z g) (𝟭 (z ⟶ x)) :=
  (Zigzag.of_hom (associatorNatIsoLeft z f g).hom).trans
    ((zigzag_obj_of_zigzag (postcomposing z x x) h).trans
      (Zigzag.of_hom (rightUnitorNatIso z x).hom))

private theorem transferLeft (W : LocalTheory) (F : A ⥤ᵖ B) (z : A)
    (e : Equivalent x y) (h : W.weak (F.mapFunctor x z)) : W.weak (F.mapFunctor y z) := by
  obtain ⟨f, g, a, b⟩ := e
  have p := W.inverse _ _ (preLoop z a) (preLoop z b)
  have q := W.inverse _ _ (preLoop (F.obj z) (preserve F a)) (preLoop (F.obj z) (preserve F b))
  let η : precomp z g ⋙ F.mapFunctor y z ⟶ F.mapFunctor x z ⋙ precomp (F.obj z) (F.map g) :=
    { app := fun t => (F.mapComp g t).hom
      naturality := fun _ _ t => F.toOplax.mapComp_naturality_right g t }
  exact (W.cancel _ _).2.1 p ((W.deform η).mpr ((W.cancel _ _).1 h q))

private theorem transferRight (W : LocalTheory) (F : A ⥤ᵖ B) (z : A)
    (e : Equivalent x y) (h : W.weak (F.mapFunctor z x)) : W.weak (F.mapFunctor z y) := by
  obtain ⟨f, g, a, b⟩ := e
  have p := W.inverse _ _ (postLoop z a) (postLoop z b)
  have q := W.inverse _ _ (postLoop (F.obj z) (preserve F a)) (postLoop (F.obj z) (preserve F b))
  let η : postcomp z f ⋙ F.mapFunctor z y ⟶ F.mapFunctor z x ⋙ postcomp (F.obj z) (F.map f) :=
    { app := fun t => (F.mapComp t f).hom
      naturality := fun _ _ t => F.toOplax.mapComp_naturality_left t f }
  exact (W.cancel _ _).2.1 p ((W.deform η).mpr ((W.cancel _ _).1 h q))

end OMA.S_mo_84259

open OMA.S_mo_84259

theorem OMA.solution : type_of% @OMA.S_mo_84259.main := by
  intro A B C _ _ _ W F G
  have localCancel (x y : A) := W.cancel (F.mapFunctor x y) (G.mapFunctor (F.obj x) (F.obj y))
  refine ⟨?_, ?_, ?_⟩
  · intro h k
    refine ⟨fun x y => (localCancel x y).1 (h.1 x y) (k.1 _ _), ?_⟩
    intro z
    obtain ⟨y, e⟩ := k.2 z
    obtain ⟨x, f, g, a, b⟩ := h.2 y
    exact ⟨x, chain ⟨G.map f, G.map g, preserve G a, preserve G b⟩ e⟩
  · intro h k
    refine ⟨?_, fun z => ?_⟩
    · intro u v
      obtain ⟨x, a⟩ := h.2 u
      obtain ⟨y, b⟩ := h.2 v
      exact transferRight W G u b (transferLeft W G _ a
        ((localCancel x y).2.1 (h.1 x y) (k.1 x y)))
    · obtain ⟨x, e⟩ := k.2 z
      exact ⟨F.obj x, e⟩
  · intro h k
    refine ⟨fun x y => (localCancel x y).2.2 (h.1 _ _) (k.1 x y), ?_⟩
    intro y
    obtain ⟨x, e⟩ := k.2 (G.obj y)
    exact ⟨x, liftBack h e⟩
