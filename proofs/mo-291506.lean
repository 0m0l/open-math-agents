import OMAStatements.S_mo_291506

/- Crux (Edouard's cofinality argument).
For every locally κ-presentable category C, every regular cardinal κ in
the hom universe, every object property Q closed under isomorphisms and
small κ-filtered colimits, and every object X of C, suppose that for every
κ-presentable object Y and every arrow f : Y ⟶ X there are a κ-presentable
object Z satisfying Q and arrows g : Y ⟶ Z and h : Z ⟶ X with g ≫ h = f.
Then the inclusion of the κ-presentable Q-objects over X into the category
of κ-presentable objects over X is final, so Q X.
-/

open CategoryTheory Limits
open scoped Cardinal
open OMA.S_mo_291506 (arrowsIn factorizationFunctor)

universe v u v' u'

namespace OMA.Mo291506

private theorem of_presentable_factorizations
    {C : Type u} [Category.{v} C] {κ : Cardinal.{v}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory C κ] (Q : ObjectProperty C)
    (hQ : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      Q.IsClosedUnderColimitsOfShape J)
    (X : C)
    (h : ∀ (Y : C) [IsCardinalPresentable Y κ] (f : Y ⟶ X),
      ∃ (Z : C) (_ : IsCardinalPresentable Z κ) (_ : Q Z)
        (g : Y ⟶ Z) (k : Z ⟶ X), g ≫ k = f) :
    Q X := by
  let P := isCardinalPresentable C κ
  let S := P ⊓ Q
  let I := ObjectProperty.ιOfLE (show S ≤ P from inf_le_left)
  let G : CostructuredArrow S.ι X ⥤ CostructuredArrow P.ι X :=
    CostructuredArrow.pre I P.ι X
  have cover (Y : CostructuredArrow P.ι X) :
      ∃ Z, Nonempty (Y ⟶ G.obj Z) := by
    obtain ⟨Z, hZ, hz, g, k, eq⟩ := h Y.left.obj Y.hom
    let Z' : S.FullSubcategory := ⟨Z, hZ, hz⟩
    let V : CostructuredArrow S.ι X := CostructuredArrow.mk (Y := Z') (show S.ι.obj Z' ⟶ X from k)
    exact ⟨V, ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) (by exact eq)⟩⟩
  have : G.Full := inferInstanceAs (CostructuredArrow.pre I P.ι X).Full
  have : G.Faithful := inferInstanceAs (CostructuredArrow.pre I P.ι X).Faithful
  have : IsCardinalFiltered (CostructuredArrow S.ι X) κ := by
    constructor
    intro J _ D hJ
    let c := IsCardinalFiltered.cocone (D ⋙ G) hJ
    obtain ⟨Z, ⟨m⟩⟩ := cover c.pt
    refine ⟨{ pt := Z, ι := { app := fun j ↦ G.preimage (c.ι.app j ≫ m), naturality := ?_ } }⟩
    intro j k f
    apply G.map_injective
    simp [← c.w f]
  have := isFiltered_of_isCardinalFiltered (CostructuredArrow S.ι X) κ
  have := isFiltered_of_isCardinalFiltered (CostructuredArrow P.ι X) κ
  have : G.Final := by
    rw [Functor.final_iff_of_isFiltered]
    refine ⟨cover, fun {Y Z} f g ↦ ?_⟩
    obtain ⟨T, ⟨m⟩⟩ := cover (IsFiltered.coeq f g)
    refine ⟨T, G.preimage (IsFiltered.coeqHom f g ≫ m), ?_⟩
    rw [G.map_preimage, ← Category.assoc, ← Category.assoc, IsFiltered.coeq_condition]
  have : ObjectProperty.EssentiallySmall.{v} S := .of_le (show S ≤ P from inf_le_left)
  let E := equivSmallModel.{v} (CostructuredArrow S.ι X)
  have : IsCardinalFiltered (SmallModel.{v} (CostructuredArrow S.ι X)) κ :=
    IsCardinalFiltered.of_equivalence κ E
  have := hQ (SmallModel.{v} (CostructuredArrow S.ι X))
  have hc := ((P.ι.denseAt X).precompOfFinal I).whiskerEquivalence E.symm
  exact Q.prop_of_isColimit hc (fun j ↦ (E.inverse.obj j).left.property.2)


section ArrowPresentability
variable {A : Type u} [Category.{v} A]

private abbrev leftGenerator : A ⥤ Arrow A where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

private noncomputable def rightGenerator [HasInitial A] : A ⥤ Arrow A where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)

private def leftAdj : (leftGenerator : A ⥤ _) ⊣ Arrow.leftFunc :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun := fun f ↦ f.left
          invFun := fun g ↦ Arrow.homMk g (g ≫ Y.hom) (by simp; rfl)
          left_inv := fun f ↦ by
            ext
            · rfl
            · change f.left ≫ Y.hom = f.right
              simpa only [Category.id_comp] using Arrow.w_mk_left f
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply Arrow.hom_ext
        · rfl
        · exact Category.assoc _ _ _
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private noncomputable def rightAdj [HasInitial A] : (rightGenerator : A ⥤ _) ⊣ Arrow.rightFunc :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun := fun f ↦ f.right
          invFun := fun g ↦ Arrow.homMk (initial.to Y.left) g (initial.hom_ext _ _)
          left_inv := fun f ↦ Arrow.hom_ext _ _ (initial.hom_ext _ _) rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun f g ↦
        Arrow.hom_ext _ _ (initial.hom_ext _ _) rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private theorem gen_adj {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : ObjectProperty C}
    (hP : P.IsStrongGenerator) {Q : ObjectProperty D}
    (hF : ∀ X, P X → Q (F.obj X)) {X Y : D} (f : X ⟶ Y) [Mono f]
    (hf : ∀ (T : D), Q T → Function.Surjective (fun (g : T ⟶ X) ↦ g ≫ f)) :
    IsIso (G.map f) := by
  have : G.IsRightAdjoint := adj.isRightAdjoint
  apply hP.isIso_of_mono
  intro T hT g
  obtain ⟨g', hg'⟩ := hf (F.obj T) (hF T hT) ((adj.homEquiv T Y).symm g)
  exact ⟨adj.homEquiv _ _ g', by
    change adj.homEquiv _ _ g' ≫ G.map f = g
    change g' ≫ f = _ at hg'
    rw [← adj.homEquiv_naturality_right, hg', Equiv.apply_symm_apply]⟩

private theorem arrowPresentable {κ : Cardinal.{v}} [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable A κ] : IsCardinalLocallyPresentable (Arrow A) κ := by
  have : HasColimitsOfSize.{v,v} (Arrow A) := ⟨fun _ _ ↦ inferInstance⟩
  have : HasInitial A := inferInstance
  obtain ⟨P, _, hP, hp⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator A κ).1 inferInstance
  let G : (Subtype P ⊕ Subtype P) → Arrow A :=
    Sum.elim (fun X ↦ leftGenerator.obj X.val) (fun X ↦ rightGenerator.obj X.val)
  let Q := ObjectProperty.ofObj G
  have hleft (X : A) (hX : P X) : Q (leftGenerator.obj X) :=
    ObjectProperty.ofObj_apply G (Sum.inl ⟨X, hX⟩)
  have hright (X : A) (hX : P X) : Q (rightGenerator.obj X) :=
    ObjectProperty.ofObj_apply G (Sum.inr ⟨X, hX⟩)
  have : (Arrow.leftFunc : Arrow A ⥤ A).IsCardinalAccessible κ := by
    constructor
    intros
    infer_instance
  have : (Arrow.rightFunc : Arrow A ⥤ A).IsCardinalAccessible κ := by
    constructor
    intros
    infer_instance
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (Arrow A) κ).2
  refine ⟨Q, inferInstanceAs (ObjectProperty.Small (ObjectProperty.ofObj G)), ?_, ?_⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    constructor
    · intro X Y f g h
      apply Arrow.hom_ext
      · apply hP.isSeparating
        intro T hT a
        have e := h _ (hleft T hT) (Arrow.homMk a (a ≫ X.hom) (by simp [leftGenerator]) :
          leftGenerator.obj T ⟶ X)
        exact Arrow.hom.congr_left e
      · apply hP.isSeparating
        intro T hT a
        have e := h _ (hright T hT) (Arrow.homMk (initial.to X.left) a (initial.hom_ext _ _) :
          rightGenerator.obj T ⟶ X)
        exact Arrow.hom.congr_right e
    · intro X Y f _ h
      have : IsIso f.left := gen_adj leftAdj hP hleft f h
      have : IsIso f.right := gen_adj rightAdj hP hright f h
      exact Arrow.isIso_of_isIso_left_of_isIso_right f
  · rintro _ ⟨j⟩
    cases j with
    | inl j =>
      have : IsCardinalPresentable j.val κ := hp _ j.property
      exact leftAdj.isCardinalPresentable_leftAdjoint_obj κ j.val
    | inr j =>
      have : IsCardinalPresentable j.val κ := hp _ j.property
      exact rightAdj.isCardinalPresentable_leftAdjoint_obj κ j.val

end ArrowPresentability

section PresentabilityRank
open Cardinal

/- At the larger rank, the family of smaller subsets of a bounded set is still bounded. -/
private theorem subset_bound (κ μ : Cardinal.{v}) (hκ : ℵ₀ ≤ κ) (hμ : κ ≤ μ)
    (X : Type v) (hX : HasCardinalLT X (Order.succ (2 ^ μ))) :
    HasCardinalLT (CardinalDirectedPoset.SetCardinalLT κ X) (Order.succ (2 ^ μ)) := by
  classical
  let S := CardinalDirectedPoset.SetCardinalLT κ X
  have emb (s : S) : Nonempty (s.val ↪ κ.out) := by
    apply (Cardinal.le_def _ _).1
    rw [Cardinal.mk_out]
    exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 s.2).le
  let code (s : S) : κ.out → Option X :=
    Function.extend (emb s).some (fun x ↦ some x.val) (fun _ ↦ none)
  have hc (s : S) (x : X) : some x ∈ Set.range (code s) ↔ x ∈ s.val := by
    constructor
    · rintro ⟨y, hy⟩
      by_cases h : ∃ z, (emb s).some z = y
      · obtain ⟨z, rfl⟩ := h
        have : some z.val = some x := by
          simpa only [code, (emb s).some.injective.extend_apply] using hy
        simpa only [(Option.some.inj this).symm] using z.property
      · simp only [code, Function.extend_apply' _ _ _ h] at hy
        cases hy
    · intro hx
      exact ⟨(emb s).some ⟨x, hx⟩, by simp only [code, (emb s).some.injective.extend_apply]⟩
  have hi : Function.Injective code := by
    intro s t e
    apply Subtype.ext
    ext x
    rw [← hc, ← hc, e]
  have hbase := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hX
  rw [Order.lt_succ_iff] at hbase
  have hlarge : ℵ₀ ≤ 2 ^ μ := (hκ.trans hμ).trans (Cardinal.cantor μ).le
  apply (hasCardinalLT_iff_cardinal_mk_lt _ _).2
  rw [Order.lt_succ_iff]
  apply (Cardinal.mk_le_of_injective hi).trans
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_out, Cardinal.mk_option]
  calc
    (#X + 1) ^ κ ≤ (2 ^ μ + 1) ^ κ := Cardinal.power_le_power_right (add_le_add hbase le_rfl)
    _ = 2 ^ μ := by
      rw [Cardinal.add_one_eq hlarge, ← Cardinal.power_mul,
        Cardinal.mul_eq_left (hκ.trans hμ) hμ (Cardinal.aleph0_pos.trans_le hκ).ne']


private abbrev Parts (J : Type v) [PartialOrder J] (κ τ : Cardinal.{v})
    [Fact κ.IsRegular] :=
  { B : Set J // IsCardinalFiltered B κ ∧ HasCardinalLT B τ }

private abbrev incl {J : Type v} [PartialOrder J] (B : Set J) : B ⥤ J :=
  (show Monotone (Subtype.val : B → J) from fun _ _ h ↦ h).functor

private abbrev inclPart {J : Type v} [PartialOrder J] {B B' : Set J} (h : B ⊆ B') : B ⥤ B' :=
  (show Monotone (Set.inclusion h) from fun _ _ h ↦ h).functor

section Parts
variable {J : Type v} [PartialOrder J] {κ τ : Cardinal.{v}} [Fact κ.IsRegular]
  {C : Type u} [Category.{v} C] [HasColimitsOfSize.{v,v} C]

private noncomputable def partsMap (D : J ⥤ C) {B B' : Set J} (h : B ⊆ B') :
    colimit (incl B ⋙ D) ⟶ colimit (incl B' ⋙ D) :=
  colimit.desc (incl B ⋙ D)
    { pt := colimit (incl B' ⋙ D)
      ι := { app := fun j ↦ colimit.ι (incl B' ⋙ D) ((inclPart h).obj j)
             naturality := fun j k f ↦ by
               refine Eq.trans ?_ (Category.comp_id _).symm
               exact colimit.w (incl B' ⋙ D) ((inclPart h).map f) } }

private theorem partsMap_ι (D : J ⥤ C) {B B' : Set J} (h : B ⊆ B') (j : B) :
    colimit.ι (incl B ⋙ D) j ≫ partsMap D h =
      colimit.ι (incl B' ⋙ D) ((inclPart h).obj j) :=
  colimit.ι_desc _ _

private noncomputable def partsDiagram (D : J ⥤ C) : Parts J κ τ ⥤ C where
  obj B := colimit (incl B.val ⋙ D)
  map {B B'} f := partsMap D (leOfHom f)
  map_id B := by
    apply colimit.hom_ext
    intro j
    rw [partsMap_ι, Category.comp_id]
    rfl
  map_comp f g := by
    apply colimit.hom_ext
    intro j
    rw [partsMap_ι, ← Category.assoc, partsMap_ι]
    exact (partsMap_ι D (leOfHom g) ((inclPart (leOfHom f)).obj j)).symm

private noncomputable def partsCocone (D : J ⥤ C) (c : Cocone D) :
    Cocone (partsDiagram (κ := κ) (τ := τ) D) where
  pt := c.pt
  ι :=
    { app := fun B ↦ colimit.desc _ (c.whisker (incl B.val))
      naturality := by
        intro B B' f
        refine Eq.trans ?_ (Category.comp_id _).symm
        apply colimit.hom_ext
        intro j
        change _ ≫ partsMap D (leOfHom f) ≫ _ = _
        rw [← Category.assoc, partsMap_ι]
        exact (colimit.ι_desc (c.whisker (incl B'.val)) ((inclPart (leOfHom f)).obj j)).trans
          (colimit.ι_desc (c.whisker (incl B.val)) j).symm }

/- A directed cover by parts computes the original colimit as a colimit of restricted colimits. -/
private noncomputable def partsIsColimit (D : J ⥤ C) {c : Cocone D} (hc : IsColimit c)
    (hcover : ∀ j : J, ∃ B : Parts J κ τ, j ∈ B.val)
    [IsFiltered (Parts J κ τ)] :
    IsColimit (partsCocone (κ := κ) (τ := τ) D c) := by
  classical
  choose B hB using hcover
  let leg (s : Cocone (partsDiagram (κ := κ) (τ := τ) D))
      (B : Parts J κ τ) (j : J) (hj : j ∈ B.val) : D.obj j ⟶ s.pt :=
    colimit.ι (incl B.val ⋙ D) ⟨j, hj⟩ ≫ s.ι.app B
  have leg_le (s : Cocone (partsDiagram (κ := κ) (τ := τ) D))
      {B B' : Parts J κ τ} (h : B ≤ B') (j : J) (hj : j ∈ B.val) :
      leg s B j hj = leg s B' j (h hj) := by
    dsimp [leg]
    rw [← s.w (homOfLE h)]
    change _ ≫ partsMap D h ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun m : D.obj j ⟶ colimit (incl B'.val ⋙ D) ↦ m ≫ s.ι.app B')
      (partsMap_ι D h ⟨j, hj⟩)
  have leg_eq (s : Cocone (partsDiagram (κ := κ) (τ := τ) D))
      (B₁ B₂ : Parts J κ τ) (j : J) (h₁ : j ∈ B₁.val) (h₂ : j ∈ B₂.val) :
      leg s B₁ j h₁ = leg s B₂ j h₂ :=
    (leg_le s (leOfHom (IsFiltered.leftToMax B₁ B₂)) j h₁).trans
      (leg_le s (leOfHom (IsFiltered.rightToMax B₁ B₂)) j h₂).symm
  let lift (s : Cocone (partsDiagram (κ := κ) (τ := τ) D)) : Cocone D :=
    { pt := s.pt
      ι := { app := fun j ↦ leg s (B j) j (hB j)
             naturality := by
               intro j k f
               let M := IsFiltered.max (B j) (B k)
               let hj : j ∈ M.val := leOfHom (IsFiltered.leftToMax (B j) (B k)) (hB j)
               let hk : k ∈ M.val := leOfHom (IsFiltered.rightToMax (B j) (B k)) (hB k)
               refine Eq.trans ?_ (Category.comp_id _).symm
               rw [leg_eq s (B j) M j (hB j) hj, leg_eq s (B k) M k (hB k) hk]
               exact colimit.w_assoc (incl M.val ⋙ D)
                 (homOfLE (show (⟨j,hj⟩ : M.val) ≤ ⟨k,hk⟩ from leOfHom f)) _ } }
  refine { desc := fun s ↦ hc.desc (lift s), fac := ?_, uniq := ?_ }
  · intro s M
    apply colimit.hom_ext
    intro j
    change _ ≫ colimit.desc _ (c.whisker (incl M.val)) ≫ _ = _
    rw [colimit.ι_desc_assoc]
    change c.ι.app j.val ≫ hc.desc (lift s) = leg s M j.val j.property
    rw [hc.fac]
    exact leg_eq s _ _ _ _ _
  · intro s m hm
    apply hc.hom_ext
    intro j
    rw [hc.fac]
    change _ = leg s (B j) j (hB j)
    change _ = colimit.ι _ ⟨j, hB j⟩ ≫ s.ι.app (B j)
    rw [← hm (B j)]
    change _ = _ ≫ colimit.desc _ (c.whisker (incl (B j).val)) ≫ _
    exact (colimit.ι_desc_assoc (c.whisker (incl (B j).val)) ⟨j, hB j⟩ m).symm
end Parts
private theorem extendPart {J : Type v} [PartialOrder J] {κ μ : Cardinal.{v}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hμ : κ ≤ μ)
    (B : Set J) (hB : HasCardinalLT B (Order.succ ((2 : Cardinal.{v}) ^ μ))) :
    ∃ (M : Parts J κ (Order.succ ((2 : Cardinal.{v}) ^ μ))), B ⊆ M.val := by
  let τ := Order.succ ((2 : Cardinal.{v}) ^ μ)
  have : Fact τ.IsRegular :=
    ⟨Cardinal.isRegular_succ ((Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)).trans
      (hμ.trans (Cardinal.cantor μ).le))⟩
  have hκτ : κ < τ := (hμ.trans (Cardinal.cantor μ).le).trans_lt (Order.lt_succ _)
  obtain ⟨M, hm, hMf, hMs⟩ := Cardinal.SharplyLT.exists_isCardinalFiltered_set_of_exists_cofinal
    hκτ (fun X hX ↦ ⟨Set.univ, (subset_bound κ μ
      (Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)) hμ X hX).of_injective Subtype.val
        Subtype.val_injective, fun x ↦ ⟨x, Set.mem_univ _, le_rfl⟩⟩) B hB
  exact ⟨⟨M, hMf, hMs⟩, hm⟩

private theorem partsFiltered {J : Type v} [PartialOrder J] {κ μ : Cardinal.{v}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hμ : κ ≤ μ)
    [Fact (Order.succ ((2 : Cardinal.{v}) ^ μ)).IsRegular] :
    IsCardinalFiltered (Parts J κ (Order.succ ((2 : Cardinal.{v}) ^ μ))) (Order.succ ((2 : Cardinal.{v}) ^ μ)) :=
  isCardinalFiltered_preorder _ _ (fun _ B hB ↦ by
    obtain ⟨M, hM⟩ := extendPart hμ (⋃ i, (B i).val)
      (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hB)
        (fun i ↦ (B i).property.2))
    exact ⟨M, fun i ↦ (Set.subset_iUnion (fun j ↦ (B j).val) i).trans hM⟩)

private theorem partsCover {J : Type v} [PartialOrder J] {κ μ : Cardinal.{v}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hμ : κ ≤ μ)
    (j : J) : ∃ (B : Parts J κ (Order.succ ((2 : Cardinal.{v}) ^ μ))), j ∈ B.val := by
  have h : ℵ₀ < Order.succ ((2 : Cardinal.{v}) ^ μ) :=
    ((Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)).trans
      (hμ.trans (Cardinal.cantor μ).le)).trans_lt (Order.lt_succ _)
  obtain ⟨B, hB⟩ := extendPart hμ ({j} : Set J)
    ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 (by
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans h))
  exact ⟨B, hB (Set.mem_singleton j)⟩

private theorem smallPartsArrows {J : Type v} [PartialOrder J] {κ τ : Cardinal.{v}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] (B : Parts J κ τ) :
    HasCardinalLT (Arrow B.val) τ := by
  have hc := hasCardinalLT_prod' (Cardinal.IsRegular.aleph0_le (Fact.out : τ.IsRegular))
    B.property.2 B.property.2
  apply hc.of_injective (fun a : Arrow B.val ↦ (a.left, a.right))
  intro a b h
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  exact Arrow.ext hl hr (Subsingleton.elim _ _)

/- Presentability at the larger rank gives a retract of one restricted colimit. -/
private theorem preservesLarge {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{v,v} C] {T : C ⥤ C}
    {κ μ : Cardinal.{v}} [Fact κ.IsRegular] [T.IsCardinalAccessible κ] (hμ : κ ≤ μ)
    [Fact (Order.succ ((2 : Cardinal.{v}) ^ μ)).IsRegular] {P : ObjectProperty C}
    (hP : P.IsCardinalFilteredGenerator κ)
    (hpres : ∀ x, P x → IsCardinalPresentable (T.obj x) (Order.succ ((2 : Cardinal.{v}) ^ μ)))
    (X : C) [IsCardinalPresentable X (Order.succ ((2 : Cardinal.{v}) ^ μ))] :
    IsCardinalPresentable (T.obj X) (Order.succ ((2 : Cardinal.{v}) ^ μ)) := by
  let τ := Order.succ ((2 : Cardinal.{v}) ^ μ)
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  obtain ⟨I, _, _, E, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  let D := E ⋙ p.diag
  let c : Cocone D := p.cocone.whisker E
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv E p.cocone).symm p.isColimit
  have : IsCardinalFiltered (Parts I κ τ) τ := partsFiltered hμ
  have : IsFiltered (Parts I κ τ) := isFiltered_of_isCardinalFiltered _ τ
  let t := partsCocone (κ := κ) (τ := τ) D c
  have ht : IsColimit t := partsIsColimit D hc (partsCover hμ)
  obtain ⟨B, i, hi⟩ := IsCardinalPresentable.exists_hom_of_isColimit τ ht (𝟙 X)
  let V := incl B.val ⋙ D
  have : IsCardinalFiltered B.val κ := B.property.1
  have := T.preservesColimitsOfShape_of_isCardinalAccessible κ B.val
  have (j : B.val) : IsCardinalPresentable ((V ⋙ T).obj j) τ :=
    hpres _ (p.prop_diag_obj (E.obj j.val))
  have : IsCardinalPresentable (T.obj (colimit V)) τ :=
    isCardinalPresentable_of_isColimit _ (isColimitOfPreserves T (colimit.isColimit V))
      τ (smallPartsArrows B)
  let ret : Retract X (colimit V) := ⟨i, t.ι.app B, hi⟩
  exact (ret.map T).isCardinalPresentable τ

private theorem existsPreservesLarge {C : Type u} [Category.{v} C]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    (T : C ⥤ C) [T.IsCardinalAccessible κ] :
    ∃ (τ : Cardinal.{v}) (_ : Fact τ.IsRegular), κ ≤ τ ∧
      ∀ x, IsCardinalPresentable x τ → IsCardinalPresentable (T.obj x) τ := by
  classical
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  let e := equivShrink.{v} (Subtype P)
  let Y (j : Shrink.{v} (Subtype P)) := T.obj (e.symm j).val
  have h (j) : ∃ (ξ : Cardinal.{v}) (_ : Fact ξ.IsRegular), IsCardinalPresentable (Y j) ξ := by
    have : IsPresentable.{v} (Y j) := hP.presentable (Y j)
    exact Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (Opposite.op (Y j)))
  choose ξ hξ hp using h
  let μ := max κ (Cardinal.sum ξ)
  let τ := Order.succ ((2 : Cardinal.{v}) ^ μ)
  have hμ : κ ≤ μ := le_max_left _ _
  have hτ : μ ≤ τ := (Cardinal.cantor μ).le.trans (Order.le_succ _)
  have : Fact τ.IsRegular :=
    ⟨Cardinal.isRegular_succ ((Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)).trans
      (hμ.trans (Cardinal.cantor μ).le))⟩
  refine ⟨τ, inferInstance, hμ.trans hτ, fun x hx ↦ ?_⟩
  apply preservesLarge hμ hP _ x
  intro y hy
  let j := e ⟨y, hy⟩
  have := hξ j
  have := hp j
  have he : Y j = T.obj y := by simp [Y, j]
  rw [← he]
  exact isCardinalPresentable_of_le _ ((Cardinal.le_sum ξ j).trans
    ((le_max_right _ _).trans hτ))

end PresentabilityRank

section Generation
variable {A : Type u} [Category.{v} A]
  {L R : MorphismProperty A} (F : MorphismProperty.FunctorialFactorizationData L R)

private def rightFactor : Arrow A ⥤ Arrow A where
  obj f := Arrow.mk (F.p.app f)
  map s := Arrow.homMk (F.Z.map s) s.right (F.p.naturality s)

private theorem rightFactorAccessible [HasColimitsOfSize.{v,v} A] (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [(factorizationFunctor F).IsCardinalAccessible κ] :
    (rightFactor F).IsCardinalAccessible κ := by
  have h₁ : rightFactor F ⋙ Arrow.leftFunc =
      factorizationFunctor F ⋙ (evaluation (Fin 3) A).obj 1 := rfl
  have h₂ : rightFactor F ⋙ Arrow.rightFunc =
      factorizationFunctor F ⋙ (evaluation (Fin 3) A).obj 2 := rfl
  have : ((evaluation (Fin 3) A).obj 1).IsCardinalAccessible κ := ⟨fun J _ _ ↦ inferInstance⟩
  have : ((evaluation (Fin 3) A).obj 2).IsCardinalAccessible κ := ⟨fun J _ _ ↦ inferInstance⟩
  have : (rightFactor F ⋙ Arrow.leftFunc).IsCardinalAccessible κ := h₁.symm ▸ inferInstance
  have : (rightFactor F ⋙ Arrow.rightFunc).IsCardinalAccessible κ := h₂.symm ▸ inferInstance
  constructor
  intro J _ _
  have := (rightFactor F ⋙ Arrow.leftFunc).preservesColimitsOfShape_of_isCardinalAccessible κ J
  have := (rightFactor F ⋙ Arrow.rightFunc).preservesColimitsOfShape_of_isCardinalAccessible κ J
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hleft : IsColimit ((rightFactor F ⋙ Arrow.leftFunc).mapCocone c) :=
    isColimitOfPreserves (rightFactor F ⋙ Arrow.leftFunc) hc
  have hright : IsColimit ((rightFactor F ⋙ Arrow.rightFunc).mapCocone c) :=
    isColimitOfPreserves (rightFactor F ⋙ Arrow.rightFunc) hc
  exact Comma.fstSndJointlyReflectColimit (c := (rightFactor F).mapCocone c) hleft hright

private theorem closedRight [MorphismProperty.IsWeakFactorizationSystem L R]
    (J : Type v) [SmallCategory J] [HasColimitsOfShape J (arrowsIn R).FullSubcategory]
    [PreservesColimitsOfShape J (arrowsIn R).ι] :
    (arrowsIn R).IsClosedUnderColimitsOfShape J := by
  have : R.RespectsIso := by
    rw [← MorphismProperty.rlp_eq_of_wfs L R]
    infer_instance
  have : (arrowsIn R).IsClosedUnderIsomorphisms := by
    constructor
    intro X Y e hx
    exact (R.arrow_mk_iso_iff e).1 hx
  constructor
  rintro X ⟨p⟩
  let E := (arrowsIn R).lift p.diag p.prop_diag_obj
  have hE : IsColimit ((arrowsIn R).ι.mapCocone (colimit.cocone E)) :=
    isColimitOfPreserves _ (colimit.isColimit E)
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
    (hE.coconePointUniqueUpToIso p.isColimit) (colimit E).property

private theorem viaRightFactor {q f : Arrow A}
    [hip : HasLiftingProperty (F.i.app q) f.hom] (a : q ⟶ f) :
    ∃ (g : q ⟶ (rightFactor F).obj q) (k : (rightFactor F).obj q ⟶ f),
      g ≫ k = a := by
  have sq : CommSq a.left (F.i.app q) f.hom (F.p.app q ≫ a.right) :=
    ⟨(Arrow.w a).trans (F.fac_app_assoc a.right).symm⟩
  have : sq.HasLift := hip.sq_hasLift sq
  let g : q ⟶ (rightFactor F).obj q := Arrow.homMk (F.i.app q) (𝟙 _) (by
    change F.i.app q ≫ F.p.app q = q.hom ≫ 𝟙 _
    rw [F.fac_app, Category.comp_id])
  let k : (rightFactor F).obj q ⟶ f := Arrow.homMk sq.lift a.right sq.fac_right
  exact ⟨g, k, Arrow.hom_ext _ _ sq.fac_left (Category.id_comp _)⟩

private theorem generate [MorphismProperty.IsWeakFactorizationSystem L R]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory (Arrow A) κ]
    (hQ : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ],
      (arrowsIn R).IsClosedUnderColimitsOfShape J)
    (hpres : ∀ x : Arrow A, IsCardinalPresentable x κ →
      IsCardinalPresentable ((rightFactor F).obj x) κ) :
    ∃ L₀ : MorphismProperty A, L₀.IsSmall.{v} ∧ L₀ ≤ L ∧ L₀.rlp = R := by
  obtain ⟨Q, _, hQ₁, hQ₂⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{v} (isCardinalPresentable (Arrow A) κ)
  let L₀ := MorphismProperty.ofHoms (fun x : Subtype Q ↦ F.i.app x.val)
  have hl : L₀ ≤ L := by
    rintro _ _ _ ⟨q⟩
    exact F.hi q.val
  refine ⟨L₀, inferInstanceAs (MorphismProperty.ofHoms _).IsSmall.{v}, hl, le_antisymm ?_ ?_⟩
  · intro X Y f hf
    refine of_presentable_factorizations (arrowsIn R) hQ (Arrow.mk f) ?_
    intro p hp s
    obtain ⟨q, hq, ⟨e⟩⟩ := hQ₂ p hp
    have : HasLiftingProperty (F.i.app q) (Arrow.mk f).hom :=
      hf _ (MorphismProperty.ofHoms.mk (f := fun x : Subtype Q ↦ F.i.app x.val) ⟨q, hq⟩)
    obtain ⟨g, k, hk⟩ := viaRightFactor F (e.inv ≫ s)
    refine ⟨(rightFactor F).obj q, hpres q (hQ₁ q hq), F.hp q, e.hom ≫ g, k, ?_⟩
    simp [Category.assoc, hk]
  · rw [← MorphismProperty.rlp_eq_of_wfs L R]
    exact MorphismProperty.antitone_rlp hl

end Generation
end OMA.Mo291506

open OMA.Mo291506 in
theorem OMA.solution : type_of% @OMA.S_mo_291506.main := by
  intro A _ _ L R _ F _ _ _
  obtain ⟨κA, hκA, _⟩ := IsLocallyPresentable.exists_cardinal A
  obtain ⟨κF, _, _⟩ := Functor.IsAccessible.exists_cardinal (F := factorizationFunctor F)
  obtain ⟨κR, _, _⟩ := IsAccessibleCategory.exists_cardinal (arrowsIn R).FullSubcategory
  obtain ⟨κI, _, _⟩ := Functor.IsAccessible.exists_cardinal (F := (arrowsIn R).ι)
  let κ := Order.succ (max κA (max κF (max κR κI)))
  have hA : κA ≤ κ := (le_max_left _ _).trans (Order.le_succ _)
  have hF : κF ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hR : κR ≤ κ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (Order.le_succ _)))
  have hI : κI ≤ κ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (Order.le_succ _)))
  have : Fact κ.IsRegular :=
    ⟨Cardinal.isRegular_succ (hκA.out.aleph0_le.trans (le_max_left _ _))⟩
  have : IsCardinalLocallyPresentable A κ := IsCardinalLocallyPresentable.of_le A hA
  have : IsCardinalLocallyPresentable (Arrow A) κ := arrowPresentable
  have := (factorizationFunctor F).isCardinalAccessible_of_le hF
  have := rightFactorAccessible F κ
  obtain ⟨τ, _, hτ, hT⟩ := existsPreservesLarge (κ := κ) (rightFactor F)
  have : IsCardinalLocallyPresentable (Arrow A) τ := IsCardinalLocallyPresentable.of_le _ hτ
  have := (arrowsIn R).ι.isCardinalAccessible_of_le (hI.trans hτ)
  apply generate F τ _ hT
  intro J _ _
  have := IsCardinalFiltered.of_le J (hR.trans hτ)
  have := HasCardinalFilteredColimits.hasColimitsOfShape (arrowsIn R).FullSubcategory κR J
  have := (arrowsIn R).ι.preservesColimitsOfShape_of_isCardinalAccessible τ J
  exact closedRight (L := L) J
