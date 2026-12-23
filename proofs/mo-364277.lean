import OMAStatements.S_mo_364277

open CategoryTheory CategoryTheory.Limits OMA.S_mo_364277

universe w u

namespace OMA

abbrev Stage (K : Type w) [SmallCategory K] (κ : Cardinal.{w}) :=
  {S : Set (Arrow K) // HasCardinalLT (↥S) κ}

instance {K : Type w} [SmallCategory K] {κ : Cardinal.{w}} [Fact κ.IsRegular] :
    IsCardinalFiltered (Stage K κ) κ := by
  apply isCardinalFiltered_preorder
  intro T f hf
  refine ⟨⟨⋃ t, (f t).1, hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hf)
    (fun t => (f t).2)⟩, ?_⟩
  intro t
  exact Set.subset_iUnion (fun t => (f t).1) t

variable {K : Type w} [SmallCategory K] {κ : Cardinal.{w}}

abbrev Vtx (S : Stage K κ) := {j : K // Arrow.mk (𝟙 j) ∈ S.1}
abbrev Edg (S : Stage K κ) := {e : Arrow K // e ∈ S.1 ∧
  Arrow.mk (𝟙 e.left) ∈ S.1 ∧ Arrow.mk (𝟙 e.right) ∈ S.1}

abbrev stageShape (S : Stage K κ) : MultispanShape where
  L := Edg S
  R := Vtx S
  fst e := ⟨e.1.left, e.2.2.1⟩
  snd e := ⟨e.1.right, e.2.2.2⟩

lemma stageBound [Fact κ.IsRegular] (S : Stage K κ) :
    HasCardinalLT (Arrow (WalkingMultispan (stageShape S))) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  have hl : HasCardinalLT (Edg S) κ := S.2.of_injective
    (fun e => ⟨e.1, e.2.1⟩) (fun _ _ h => Subtype.ext (congrArg (fun a : ↥S.1 => a.1) h))
  have hr : HasCardinalLT (Vtx S) κ := S.2.of_injective
    (fun j => ⟨Arrow.mk (𝟙 j.1), j.2⟩) (fun _ _ h => Subtype.ext (congrArg (fun a : ↥S.1 => a.1.left) h))
  refine (hasCardinalLT_iff_of_equiv (WalkingMultispan.arrowEquiv _) _).2 ?_
  exact (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨
    (hasCardinalLT_iff_of_equiv (WalkingMultispan.equiv _) _).2
      ((hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hl, hr⟩),
    (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hl, hl⟩⟩

variable {C : Type u} [Category.{w} C]

abbrev stageIndex (F : K ⥤ C) (S : Stage K κ) : MultispanIndex (stageShape S) C where
  left e := F.obj e.1.left
  right j := F.obj j.1
  fst _ := 𝟙 _
  snd e := F.map e.1.hom

lemma stageHasProp (P : ObjectProperty C) (F : K ⥤ C) (hF : ∀ j, P (F.obj j))
    (S : Stage K κ) : ∀ j, P ((stageIndex F S).multispan.obj j) := by
  rintro (e | j)
  · exact hF e.1.left
  · exact hF j.1

section
variable [HasColimitsOfSize.{w, w} C]

noncomputable abbrev stagePoint (F : K ⥤ C) (S : Stage K κ) := colimit (stageIndex F S).multispan

noncomputable abbrev stageLeg (F : K ⥤ C) (S : Stage K κ) (j : Vtx S) :
    F.obj j.1 ⟶ stagePoint F S := Multicoequalizer.π (stageIndex F S) j

lemma stageCondition (F : K ⥤ C) (S : Stage K κ) (e : Edg S) :
    F.map e.1.hom ≫ stageLeg F S ⟨e.1.right, e.2.2.2⟩ = stageLeg F S ⟨e.1.left, e.2.2.1⟩ := by
  have he := (Multicoequalizer.condition (stageIndex F S) e).symm
  change _ = 𝟙 _ ≫ _ at he
  rwa [Category.id_comp] at he

noncomputable def stageMap (F : K ⥤ C) {S T : Stage K κ} (h : S ≤ T) :
    stagePoint F S ⟶ stagePoint F T :=
  Multicoequalizer.desc (stageIndex F S) _ (fun j => stageLeg F T ⟨j.1, h j.2⟩) (by
    intro e
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact (stageCondition F T ⟨e.1, h e.2.1, h e.2.2.1, h e.2.2.2⟩).symm)

@[simp] lemma stageLegMap (F : K ⥤ C) {S T : Stage K κ} (h : S ≤ T) (j : Vtx S) :
    stageLeg F S j ≫ stageMap F h = stageLeg F T ⟨j.1, h j.2⟩ :=
  Multicoequalizer.π_desc _ _ _ _ _

lemma stageMapComp (F : K ⥤ C) {S T U : Stage K κ} (h : S ≤ T) (g : T ≤ U) :
    stageMap F h ≫ stageMap F g = stageMap F (h.trans g) := by
  apply Multicoequalizer.hom_ext (stageIndex F S)
  intro j
  change stageLeg F S j ≫ (stageMap F h ≫ stageMap F g) = stageLeg F S j ≫ stageMap F _
  simp only [← Category.assoc, stageLegMap]

noncomputable abbrev stageFunctor (F : K ⥤ C) : Stage K κ ⥤ C where
  obj := stagePoint F
  map f := stageMap F (leOfHom f)
  map_id S := by
    apply Multicoequalizer.hom_ext (stageIndex F S)
    intro j
    change stageLeg F S j ≫ stageMap F _ = stageLeg F S j ≫ 𝟙 _
    rw [stageLegMap, Category.comp_id]
  map_comp f g := (stageMapComp F (leOfHom f) (leOfHom g)).symm

noncomputable def stageTo {F : K ⥤ C} (c : Cocone F) (S : Stage K κ) : stagePoint F S ⟶ c.pt :=
  Multicoequalizer.desc (stageIndex F S) _ (fun j => c.ι.app j.1) (by
    intro e
    change 𝟙 _ ≫ c.ι.app e.1.left = F.map e.1.hom ≫ c.ι.app e.1.right
    simpa using (c.w e.1.hom).symm)

@[simp] lemma stageLegTo {F : K ⥤ C} (c : Cocone F) (S : Stage K κ) (j : Vtx S) :
    stageLeg F S j ≫ stageTo c S = c.ι.app j.1 :=
  Multicoequalizer.π_desc _ _ _ _ _

lemma stageMapTo {F : K ⥤ C} (c : Cocone F) {S T : Stage K κ} (h : S ≤ T) :
    stageMap F h ≫ stageTo c T = stageTo c S := by
  apply Multicoequalizer.hom_ext (stageIndex F S)
  intro j
  change stageLeg F S j ≫ (stageMap F h ≫ stageTo c T) = stageLeg F S j ≫ stageTo c S
  rw [← Category.assoc, stageLegMap, stageLegTo, stageLegTo]

noncomputable abbrev stageOuter {F : K ⥤ C} (c : Cocone F) : Cocone (stageFunctor (κ := κ) F) where
  pt := c.pt
  ι := {
    app := stageTo c
    naturality S T f := by
      change stageMap F (leOfHom f) ≫ stageTo c T = stageTo c S ≫ 𝟙 _
      rw [Category.comp_id, stageMapTo] }

lemma stageInner {F : K ⥤ C} (s : Cocone (stageFunctor (κ := κ) F)) {S T : Stage K κ}
    (h : S ≤ T) (j : Vtx S) :
    stageLeg F S j ≫ s.ι.app S = stageLeg F T ⟨j.1, h j.2⟩ ≫ s.ι.app T := by
  rw [← stageLegMap F h j, Category.assoc]
  exact congrArg (fun f => stageLeg F S j ≫ f) (s.w (homOfLE h)).symm

variable [Fact κ.IsRegular]

abbrev oneStage (j : K) : Stage K κ :=
  ⟨{Arrow.mk (𝟙 j)}, by
    let : Finite (↥({Arrow.mk (𝟙 j)} : Set (Arrow K))) := (Set.finite_singleton _).to_subtype
    exact hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le⟩

def arrowStage {j k : K} (f : j ⟶ k) : Stage K κ :=
  ⟨{Arrow.mk f, Arrow.mk (𝟙 j), Arrow.mk (𝟙 k)}, by
    let : Finite (↥({Arrow.mk f, Arrow.mk (𝟙 j), Arrow.mk (𝟙 k)} : Set (Arrow K))) :=
      ((Set.finite_singleton _).insert _ |>.insert _).to_subtype
    exact hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le⟩

lemma oneStageLe (S : Stage K κ) (j : Vtx S) : oneStage j.1 ≤ S :=
  Set.singleton_subset_iff.mpr j.2

noncomputable abbrev stageGlue {F : K ⥤ C} (s : Cocone (stageFunctor (κ := κ) F)) : Cocone F where
  pt := s.pt
  ι := {
    app j := stageLeg F (oneStage j) ⟨j, rfl⟩ ≫ s.ι.app (oneStage j)
    naturality j k f := by
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
      let T := arrowStage (κ := κ) f
      have hj : Arrow.mk (𝟙 j) ∈ T.1 := by simp [T, arrowStage]
      have hk : Arrow.mk (𝟙 k) ∈ T.1 := by simp [T, arrowStage]
      rw [stageInner s (oneStageLe T ⟨j, hj⟩) ⟨j, rfl⟩,
        stageInner s (oneStageLe T ⟨k, hk⟩) ⟨k, rfl⟩, ← Category.assoc]
      exact congrArg (fun g => g ≫ s.ι.app T)
        (stageCondition F T ⟨Arrow.mk f, by simp [T, arrowStage], hj, hk⟩) }

lemma stageGlueApp {F : K ⥤ C} (s : Cocone (stageFunctor (κ := κ) F)) (S : Stage K κ) (j : Vtx S) :
    (stageGlue s).ι.app j.1 = stageLeg F S j ≫ s.ι.app S :=
  stageInner s (oneStageLe S j) ⟨j.1, rfl⟩

noncomputable def stageOuterColim {F : K ⥤ C} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (stageOuter (κ := κ) c) where
  desc s := hc.desc (stageGlue s)
  fac s S := by
    apply Multicoequalizer.hom_ext (stageIndex F S)
    intro j
    change stageLeg F S j ≫ (stageTo c S ≫ hc.desc (stageGlue s)) = stageLeg F S j ≫ s.ι.app S
    rw [← Category.assoc, stageLegTo, hc.fac, stageGlueApp]
  uniq s m h := by
    apply hc.hom_ext
    intro j
    have hj := h (oneStage (κ := κ) j)
    change stageTo c (oneStage j) ≫ m = _ at hj
    rw [hc.fac, stageGlueApp s (oneStage j) ⟨j, rfl⟩, ← hj, ← Category.assoc, stageLegTo]

lemma stagePresentable {F : K ⥤ C} (hF : ∀ j, IsCardinalPresentable (F.obj j) κ) (S : Stage K κ) :
    IsCardinalPresentable (stagePoint F S) κ := by
  let : ∀ j, IsCardinalPresentable ((stageIndex F S).multispan.obj j) κ :=
    stageHasProp (isCardinalPresentable C κ) F hF S
  exact isCardinalPresentable_of_isColimit (colimit.cocone _) (colimit.isColimit _) κ (stageBound S)

set_option maxHeartbeats 800000 in
lemma stageSplit {F : K ⥤ C} {c : Cocone F} (hc : IsColimit c) (hκ : Cardinal.aleph0 < κ)
    (hF : ∀ j, IsCardinalPresentable (F.obj j) κ) [IsCardinalPresentable c.pt κ] :
    ∃ S : Stage K κ, Nonempty (stagePoint F S ≅ c.pt) := by
  classical
  let d := stageOuter (κ := κ) c
  let hd : IsColimit d := stageOuterColim hc
  let : IsFiltered (Stage K κ) := isFiltered_of_isCardinalFiltered _ κ
  let : PreservesColimitsOfShape (Stage K κ) (coyoneda.obj (Opposite.op c.pt)) :=
    preservesColimitsOfShape_of_isCardinalPresentable _ κ _
  obtain ⟨S₀, i, hi⟩ := exists_hom_of_preservesColimit_coyoneda hd (𝟙 c.pt)
  change i ≫ stageTo c S₀ = _ at hi
  have next : ∀ (S : Stage K κ) (a : S₀ ≤ S), ∃ (T : Stage K κ) (b : S ≤ T),
      stageMap F b = (stageTo c S ≫ i) ≫ stageMap F (a.trans b) := by
    intro S a
    let : IsCardinalPresentable (stagePoint F S) κ := stagePresentable hF S
    let : PreservesColimitsOfShape (Stage K κ) (coyoneda.obj (Opposite.op (stagePoint F S))) :=
      preservesColimitsOfShape_of_isCardinalPresentable _ κ _
    have heq : (𝟙 (stagePoint F S)) ≫ stageTo c S =
        (stageTo c S ≫ i ≫ stageMap F a) ≫ stageTo c S := by
      simp only [Category.id_comp, Category.assoc, stageMapTo, hi, Category.comp_id]
    obtain ⟨T, f, hf⟩ := exists_eq_of_preservesColimit_coyoneda_self hd _ _ heq
    refine ⟨T, leOfHom f, ?_⟩
    change (𝟙 _) ≫ stageMap F (leOfHom f) = _ at hf
    simpa only [Category.id_comp, Category.assoc, stageMapComp] using hf
  let step (S : {T : Stage K κ // S₀ ≤ T}) : {T : Stage K κ // S₀ ≤ T} :=
    ⟨(next S.val S.property).choose, S.property.trans (next S.val S.property).choose_spec.choose⟩
  let t : ℕ → {T : Stage K κ // S₀ ≤ T} := fun n => Nat.rec ⟨S₀, le_rfl⟩ (fun _ S => step S) n
  let s (n : ℕ) : Stage K κ := (t n).1
  have hs (n : ℕ) : s n ≤ s (n+1) := (next (s n) (t n).2).choose_spec.choose
  have he (n : ℕ) : stageMap F (hs n) =
      (stageTo c (s n) ≫ i) ≫ stageMap F ((t n).2.trans (hs n)) :=
    (next (s n) (t n).2).choose_spec.choose_spec
  have hn : HasCardinalLT ℕ κ := by simpa [HasCardinalLT, Cardinal.mk_nat] using hκ
  let U : Stage K κ := ⟨⋃ n, (s n).1, hasCardinalLT_iUnion _ hn (fun n => (s n).2)⟩
  have hu (n : ℕ) : s n ≤ U := Set.subset_iUnion (fun n => (s n).1) n
  have h₀ : S₀ ≤ U := hu 0
  let l : c.pt ⟶ stagePoint F U := i ≫ stageMap F h₀
  have hl : l ≫ stageTo c U = 𝟙 c.pt := by
    change (i ≫ stageMap F h₀) ≫ _ = _
    rw [Category.assoc, stageMapTo, hi]
  have hu' (n : ℕ) : stageMap F (hu n) = stageTo c (s n) ≫ l := by
    calc
      _ = stageMap F (hs n) ≫ stageMap F (hu (n+1)) := (stageMapComp F _ _).symm
      _ = _ := by rw [he, Category.assoc, stageMapComp, ← Category.assoc]
  refine ⟨U, ⟨⟨stageTo c U, l, ?_, hl⟩⟩⟩
  apply Multicoequalizer.hom_ext (stageIndex F U)
  intro j
  obtain ⟨n, hj⟩ := Set.mem_iUnion.mp j.2
  let j' : Vtx (s n) := ⟨j.1, hj⟩
  change stageLeg F U j ≫ (stageTo c U ≫ l) = stageLeg F U j ≫ 𝟙 _
  have hleg : stageLeg F (s n) j' ≫ stageMap F (hu n) = stageLeg F U j := stageLegMap F _ _
  rw [← hleg, Category.comp_id, Category.assoc,
    ← Category.assoc (stageMap F (hu n)), stageMapTo, hu']

end

lemma smallDenseDiagram {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {P : ObjectProperty C} (h : DensePresentables κ P) (X : C) :
    ∃ (K : Type w) (_i : SmallCategory K) (F : K ⥤ C) (c : Cocone F),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) ∧ ∀ j, P (F.obj j) := by
  let := h.1
  let := h.2.1
  let : ObjectProperty.EssentiallySmall.{w} P :=
    ObjectProperty.EssentiallySmall.of_le (Q := isCardinalPresentable C κ) (fun _ => h.2.2 _)
  let G := (equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι
  let : G.IsDense := inferInstance
  let K := CostructuredArrow G X
  let F : K ⥤ C := CostructuredArrow.proj G X ⋙ G
  let c : Cocone F := (Functor.LeftExtension.mk (𝟭 C) G.rightUnitor.inv).coconeAt X
  refine ⟨K, inferInstance, F, c, ⟨G.denseAt X⟩, ⟨Iso.refl X⟩, ?_⟩
  intro j
  exact ((equivSmallModel.{w} P.FullSubcategory).inverse.obj j.left).property

lemma smallClosurePresentable {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {P : ObjectProperty C} (h : DensePresentables κ P) :
    smallColimitClosure κ P ≤ isCardinalPresentable C κ := by
  let := h.1
  let : ∀ J : SmallShape κ, SmallCategory J.val.1 := fun J => J.val.2
  let (J : SmallShape κ) : (isCardinalPresentable C κ).IsClosedUnderColimitsOfShape J.val.1 :=
    isClosedUnderColimitsOfShape_isCardinalPresentable C J.2
  exact ObjectProperty.colimitsClosure_le (fun _ => h.2.2 _)

lemma smallStepLe {κ : Cardinal.{w}} {P : ObjectProperty C} :
    colimitStep κ P ≤ smallColimitClosure κ P := by
  intro X h
  rcases h with ⟨J, ⟨pres⟩⟩
  let : ∀ J : SmallShape κ, SmallCategory J.val.1 := fun J => J.val.2
  exact ObjectProperty.colimitsClosure.of_colimitPresentation (a := J) pres.toColimitPresentation
    (fun j => ObjectProperty.colimitsClosure.of_mem _ (pres.prop_diag_obj j))

lemma smallStageEquality {κ : Cardinal.{w}} [Fact κ.IsRegular] (hlt : Cardinal.aleph0 < κ)
    {P : ObjectProperty C} (h : DensePresentables κ P) :
    smallColimitClosure κ P = colimitStep κ P := by
  refine le_antisymm ?_ smallStepLe
  intro X hX
  let := h.1
  let : IsCardinalPresentable X κ := smallClosurePresentable h X hX
  obtain ⟨K, _, F, c, ⟨hc⟩, ⟨e⟩, hp⟩ := smallDenseDiagram h X
  let : IsCardinalPresentable c.pt κ := isCardinalPresentable_of_iso e.symm κ
  obtain ⟨S, ⟨i⟩⟩ := stageSplit hc hlt (fun j => h.2.2 _ (hp j))
  refine ⟨⟨⟨WalkingMultispan (stageShape S), inferInstance⟩, stageBound S⟩, ?_⟩
  exact ⟨(ObjectProperty.ColimitOfShape.colimit _ (stageHasProp P F hp S)).ofIso (i.trans e)⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364277.main) := by
  intro h
  obtain ⟨κ, hκ, hlt, C, hC, P, hP, hne⟩ := h.2.2
  let : Fact κ.IsRegular := ⟨hκ⟩
  exact hne (OMA.smallStageEquality hlt hP)
