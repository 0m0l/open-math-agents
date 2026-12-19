import OMAStatements.S_mo_160061

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace OMA.AdjoinRightAdjoints

universe u v w l

variable {B : Type u} [Bicategory.{w, v} B]

/-- The disjoint union of hom categories of arrows out of an object. -/
private abbrev Out (a : B) := Σ i : B, (a ⟶ i)

private abbrev pre {a b : B} (f : a ⟶ b) : Out b ⥤ Out a :=
  CategoryTheory.Sigma.Functor.sigma (fun i => Bicategory.precomp i f)

private abbrev pre₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : pre f ⟶ pre g :=
  CategoryTheory.Sigma.natTrans.sigma
    (Bicategory.precomposing a b · |>.map η)

private theorem sigma_eq {a i : B} {f g : a ⟶ i} (e : f = g) :
    (CategoryTheory.Sigma.SigmaHom.mk (eqToHom e) :
      (⟨i, f⟩ : Out a) ⟶ ⟨i, g⟩) = eqToHom (congrArg (Sigma.mk i) e) := by
  cases e
  rfl

variable [Bicategory.Strict B]

private theorem pre_id (a : B) : pre (𝟙 a) = 𝟭 (Out a) := by
  refine CategoryTheory.Functor.ext (fun ⟨i, h⟩ => congrArg (Sigma.mk i) (Bicategory.Strict.id_comp h)) ?_
  rintro ⟨i, h⟩ _ ⟨η⟩
  rename_i k
  change CategoryTheory.Sigma.SigmaHom.mk (𝟙 a ◁ η) =
    eqToHom (congrArg (Sigma.mk i) (Bicategory.Strict.id_comp h)) ≫
      CategoryTheory.Sigma.SigmaHom.mk η ≫
      eqToHom (congrArg (Sigma.mk i) (Bicategory.Strict.id_comp k).symm)
  rw [← sigma_eq (Bicategory.Strict.id_comp h), ← sigma_eq (Bicategory.Strict.id_comp k).symm]
  change CategoryTheory.Sigma.SigmaHom.mk (𝟙 a ◁ η) =
    CategoryTheory.Sigma.SigmaHom.mk
      (eqToHom (Bicategory.Strict.id_comp h) ≫ η ≫ eqToHom (Bicategory.Strict.id_comp k).symm)
  apply congrArg CategoryTheory.Sigma.SigmaHom.mk
  rw [← eqToIso.hom (Bicategory.Strict.id_comp h), ← eqToIso.inv (Bicategory.Strict.id_comp k),
    ← Bicategory.Strict.leftUnitor_eqToIso h, ← Bicategory.Strict.leftUnitor_eqToIso k,
    ← Bicategory.leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem pre_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    pre (f ≫ g) = pre g ⋙ pre f := by
  refine CategoryTheory.Functor.ext (fun ⟨i, h⟩ => congrArg (Sigma.mk i) (Bicategory.Strict.assoc f g h)) ?_
  rintro ⟨i, h⟩ _ ⟨η⟩
  rename_i k
  change CategoryTheory.Sigma.SigmaHom.mk ((f ≫ g) ◁ η) =
    eqToHom (congrArg (Sigma.mk i) (Bicategory.Strict.assoc f g h)) ≫
      CategoryTheory.Sigma.SigmaHom.mk (f ◁ g ◁ η) ≫
      eqToHom (congrArg (Sigma.mk i) (Bicategory.Strict.assoc f g k).symm)
  rw [← sigma_eq (Bicategory.Strict.assoc f g h), ← sigma_eq (Bicategory.Strict.assoc f g k).symm]
  change CategoryTheory.Sigma.SigmaHom.mk ((f ≫ g) ◁ η) =
    CategoryTheory.Sigma.SigmaHom.mk
      (eqToHom (Bicategory.Strict.assoc f g h) ≫ f ◁ g ◁ η ≫
        eqToHom (Bicategory.Strict.assoc f g k).symm)
  apply congrArg CategoryTheory.Sigma.SigmaHom.mk
  rw [← eqToIso.hom (Bicategory.Strict.assoc f g h), ← eqToIso.inv (Bicategory.Strict.assoc f g k),
    ← Bicategory.Strict.associator_eqToIso f g h, ← Bicategory.Strict.associator_eqToIso f g k,
    ← Bicategory.associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Type-valued diagrams detect 2-cells, and codiscrete Boolean tags distinguish objects. -/
private abbrev Probe := Type l × Codiscrete Bool

private abbrev diagram (a : B) : Cat.{max u v w, (max u v w) + 1} :=
  Cat.of (Out a ⥤ Probe.{max u v w})

private abbrev precompose (a b : B) : (Out b ⥤ Out a) ⥤ (diagram a ⟶ diagram b) where
  obj F := ((Functor.whiskeringLeft _ _ _).obj F).toCatHom
  map η := ((Functor.whiskeringLeft _ _ _).map η).toCatHom₂
  map_id F := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp η θ := by
    rw [CategoryTheory.Functor.map_comp]
    rfl

private abbrev restrict {a b : B} (f : a ⟶ b) :
    diagram a ⟶ diagram b := (precompose a b).obj (pre f)

private abbrev restrict₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    restrict f ⟶ restrict g := (precompose a b).map (pre₂ η)

private theorem restrict_id (a : B) : restrict (𝟙 a) = 𝟙 (diagram a) := by
  change (precompose a a).obj (pre (𝟙 a)) = _
  rw [pre_id]
  rfl

private theorem restrict_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    restrict (f ≫ g) = restrict f ≫ restrict g := by
  change (precompose a c).obj (pre (f ≫ g)) = _
  rw [pre_comp]
  rfl

private theorem pre_comp_app {a b c i : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ i) :
    (eqToHom (pre_comp f g) : pre (f ≫ g) ⟶ pre g ⋙ pre f).app (⟨i, h⟩ : Out c) =
      (CategoryTheory.Sigma.incl i).map ((α_ f g h).hom) := by
  rw [eqToHom_app, Bicategory.Strict.associator_eqToIso, eqToIso.hom]
  exact (sigma_eq (Bicategory.Strict.assoc f g h)).symm

private theorem pre₂_whisker_left {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    pre₂ (f ◁ η) ≫ eqToHom (pre_comp f g') =
      eqToHom (pre_comp f g) ≫ Functor.whiskerRight (pre₂ η) (pre f) := by
  ext ⟨i, h⟩
  simp only [NatTrans.comp_app, pre_comp_app]
  change CategoryTheory.Sigma.SigmaHom.mk ((f ◁ η) ▷ h ≫ (α_ f g' h).hom) =
    CategoryTheory.Sigma.SigmaHom.mk ((α_ f g h).hom ≫ f ◁ η ▷ h)
  rw [Bicategory.associator_naturality_middle]

private theorem pre₂_whisker_right {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    pre₂ (η ▷ g) ≫ eqToHom (pre_comp f' g) =
      eqToHom (pre_comp f g) ≫ Functor.whiskerLeft (pre g) (pre₂ η) := by
  ext ⟨i, h⟩
  simp only [NatTrans.comp_app, pre_comp_app]
  change CategoryTheory.Sigma.SigmaHom.mk (η ▷ g ▷ h ≫ (α_ f' g h).hom) =
    CategoryTheory.Sigma.SigmaHom.mk ((α_ f g h).hom ≫ η ▷ (g ≫ h))
  rw [Bicategory.associator_naturality_left]

private noncomputable def embedding :
    StrictPseudofunctor B (Cat.{max u v w, (max u v w) + 1}) :=
  StrictPseudofunctor.mk'' {
    obj := diagram
    map := restrict
    map₂ := restrict₂
    map₂_id := by
      intro a b f
      change (precompose a b).map (pre₂ (𝟙 f)) = 𝟙 _
      have h : pre₂ (𝟙 f) = 𝟙 (pre f) := by
        ext ⟨i, k⟩
        change CategoryTheory.Sigma.SigmaHom.mk (𝟙 f ▷ k) = _
        rw [Bicategory.id_whiskerRight]
        rfl
      rw [h, CategoryTheory.Functor.map_id]
    map₂_comp := by
      intro a b f g h η θ
      change (precompose a b).map (pre₂ (η ≫ θ)) = _
      have he : pre₂ (η ≫ θ) = pre₂ η ≫ pre₂ θ := by
        ext ⟨i, k⟩
        change CategoryTheory.Sigma.SigmaHom.mk ((η ≫ θ) ▷ k) =
          CategoryTheory.Sigma.SigmaHom.mk ((η ▷ k) ≫ (θ ▷ k))
        rw [Bicategory.comp_whiskerRight]
      rw [he, CategoryTheory.Functor.map_comp]
    map_id := restrict_id
    map_comp := restrict_comp
    map₂_whisker_left := by
      intro a b c f g g' η
      rw [← cancel_mono (eqToHom (restrict_comp f g')),
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have h := congrArg (fun θ => (precompose a c).map θ) (pre₂_whisker_left f η)
      change (precompose a c).map (_ ≫ _) = (precompose a c).map (_ ≫ _) at h
      rw [(precompose a c).map_comp, (precompose a c).map_comp,
        eqToHom_map (precompose a c), eqToHom_map (precompose a c)] at h
      exact h
    map₂_whisker_right := by
      intro a b c f f' η g
      rw [← cancel_mono (eqToHom (restrict_comp f' g)),
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have h := congrArg (fun θ => (precompose a c).map θ) (pre₂_whisker_right η g)
      change (precompose a c).map (_ ≫ _) = (precompose a c).map (_ ≫ _) at h
      rw [(precompose a c).map_comp, (precompose a c).map_comp,
        eqToHom_map (precompose a c), eqToHom_map (precompose a c)] at h
      exact h }

private theorem restrict_injective {a b : B} :
    Function.Injective (restrict (a := a) (b := b)) := by
  classical
  intro f g h
  let X : Out b := ⟨b, 𝟙 b⟩
  let W : Out a := ⟨b, f ≫ 𝟙 b⟩
  let P : Out a ⥤ Probe.{max u v w} :=
    ((Functor.const (Out a)).obj (PUnit : Type (max u v w))).prod'
      (Codiscrete.functor (fun Y => decide (Y = W)))
  have e := congrArg (fun K : diagram a ⟶ diagram b => ((K.toFunctor.obj P).obj X).2.as) h
  change decide (W = W) = decide ((⟨b, g ≫ 𝟙 b⟩ : Out a) = W) at e
  have same : (⟨b, g ≫ 𝟙 b⟩ : Out a) = ⟨b, f ≫ 𝟙 b⟩ := by
    exact of_decide_eq_true (e.symm.trans (decide_eq_true rfl))
  have same' : g ≫ 𝟙 b = f ≫ 𝟙 b := by
    injection same
  simpa only [Bicategory.Strict.comp_id] using same'.symm

private theorem restrict₂_injective {a b : B} {f g : a ⟶ b} :
    Function.Injective (restrict₂ (f := f) (g := g)) := by
  intro η θ h
  let X : Out b := ⟨b, 𝟙 b⟩
  let W : Out a := ⟨b, f ≫ 𝟙 b⟩
  let P : Out a ⥤ Probe.{max u v w} :=
    (coyoneda.obj (Opposite.op W)).prod' (Codiscrete.functor (fun _ => false))
  have e : P.map ((pre₂ η).app X) = P.map ((pre₂ θ).app X) :=
    congrArg (fun κ : restrict f ⟶ restrict g => (κ.toNatTrans.app P).app X) h
  have same := congrArg (fun k => k.1 (𝟙 W)) e
  change 𝟙 W ≫ (CategoryTheory.Sigma.incl b).map (η ▷ 𝟙 b) =
    𝟙 W ≫ (CategoryTheory.Sigma.incl b).map (θ ▷ 𝟙 b) at same
  apply (Bicategory.whiskerRight_iff η θ).mp
  apply (CategoryTheory.Sigma.incl b).map_injective
  exact (cancel_epi (𝟙 ((CategoryTheory.Sigma.incl b).obj (f ≫ 𝟙 b)))).mp same

/-- A limit consists of the limit of the Type component and any Boolean tag. -/
private theorem probe_hasLimit {J : Type l} [Category.{l} J]
    (F : J ⥤ Probe.{l}) : HasLimit F := by
  let G := F ⋙ CategoryTheory.Prod.fst (Type l) (Codiscrete Bool)
  let c : Cone F := {
    pt := (limit G, ⟨false⟩)
    π := {
      app j := ⟨limit.π G j, ()⟩
      naturality := by
        intro i j f
        apply CategoryTheory.Prod.hom_ext
        · exact (limit.cone G).π.naturality f
        · apply Subsingleton.elim } }
  refine ⟨⟨c, { lift := fun s => ⟨limit.lift G ((CategoryTheory.Prod.fst _ _).mapCone s), ()⟩
                fac := ?_, uniq := ?_ }⟩⟩
  · intro s j
    apply CategoryTheory.Prod.hom_ext
    · exact limit.lift_π _ _
    · apply Subsingleton.elim
  · intro s m hm
    apply CategoryTheory.Prod.hom_ext
    · apply limit.hom_ext
      intro j
      rw [limit.lift_π]
      exact congrArg (fun k => k.1) (hm j)
    · apply Subsingleton.elim

/-- Right Kan extension is right adjoint to restriction. -/
private theorem restriction_hasRightAdjoint {a b : B} (f : a ⟶ b) :
    ∃ r : diagram b ⟶ diagram a, Nonempty (Bicategory.Adjunction (restrict f) r) := by
  let (P : Out b ⥤ Probe.{max u v w}) : (pre f).HasPointwiseRightKanExtension P :=
    fun X => probe_hasLimit (StructuredArrow.proj X (pre f) ⋙ P)
  let adj := (pre f).ranAdjunction Probe.{max u v w}
  exact ⟨_, ⟨adj.toCat⟩⟩

end OMA.AdjoinRightAdjoints

theorem OMA.solution : type_of% @OMA.S_mo_160061.main := by
  intro C _ _
  refine ⟨Cat, inferInstance, inferInstance, OMA.AdjoinRightAdjoints.embedding, ?_, ?_, ?_⟩
  · intro a b
    exact OMA.AdjoinRightAdjoints.restrict_injective
  · intro a b f g
    exact OMA.AdjoinRightAdjoints.restrict₂_injective
  · intro a b f
    exact OMA.AdjoinRightAdjoints.restriction_hasRightAdjoint f
