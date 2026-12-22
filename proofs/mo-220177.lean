import OMAStatements.S_mo_220177

namespace OMA.S_mo_220177

open CategoryTheory CategoryTheory.Limits

universe u

private abbrev yonedaDiagram {n : ℕ} (t : TestIndex n) :=
  gridDiagram t ⋙ (uliftYoneda.{u} : Grid n ⥤ GridPresheaf.{u} n)

private abbrev testCocone {n : ℕ} (t : TestIndex n) : Cocone (yonedaDiagram.{u} t) :=
  uliftYoneda.{u}.mapCocone (gridCocone t)

/-- The map from the colimit of the representable edge string to its simplex. -/
private noncomputable def testMap {n : ℕ} (t : TestIndex n) :
    colimit (yonedaDiagram.{u} t) ⟶ (testCocone.{u} t).pt :=
  colimit.desc _ (testCocone.{u} t)

private noncomputable def tests (n : ℕ) : MorphismProperty (GridPresheaf.{u} n) :=
  MorphismProperty.ofHoms (testMap.{u} (n := n))

-- Yoneda and the colimit property identify maps out of the string with sections.
open Opposite in
private noncomputable def colimitSections {C J : Type} [SmallCategory C] [SmallCategory J]
    (F : J ⥤ C) (X : Cᵒᵖ ⥤ Type u) :
    (colimit (F ⋙ uliftYoneda.{u}) ⟶ X) ≃ (F.op ⋙ X).sections := by
  let D := F ⋙ uliftYoneda.{u}
  let e (j : J) : (D.obj j ⟶ X) ≃ (F.op ⋙ X).obj (op j) := uliftYonedaEquiv
  let sectionsOfHom (g : colimit D ⟶ X) : (F.op ⋙ X).sections :=
    ⟨fun j => e j.unop (colimit.ι D j.unop ≫ g), by
      intro a b v
      have hv := uliftYonedaEquiv_naturality (colimit.ι D a.unop ≫ g) (F.map v.unop).op
      change X.map (F.map v.unop).op (e a.unop (colimit.ι D a.unop ≫ g)) =
        e b.unop (colimit.ι D b.unop ≫ g)
      rw [show X.map (F.map v.unop).op (e a.unop (colimit.ι D a.unop ≫ g)) =
          e b.unop (D.map v.unop ≫ (colimit.ι D a.unop ≫ g)) from hv,
        ← Category.assoc, colimit.w]⟩
  let coconeOfSection (s : (F.op ⋙ X).sections) : Cocone D :=
    { pt := X
      ι := {
        app j := (e j).symm (s.val (op j))
        naturality := by
          intro a b v
          change D.map v ≫ (e b).symm (s.val (op b)) =
            (e a).symm (s.val (op a)) ≫ 𝟙 X
          rw [Category.comp_id]
          have hv := uliftYonedaEquiv_symm_map (F.map v).op (s.val (op b))
          change (e a).symm (X.map (F.map v).op (s.val (op b))) =
            D.map v ≫ (e b).symm (s.val (op b)) at hv
          rw [← hv]
          exact congrArg (e a).symm (s.2 v.op) } }
  refine ⟨sectionsOfHom, fun s => colimit.desc D (coconeOfSection s), ?_, ?_⟩
  · intro g
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    exact (e j).symm_apply_apply _
  · intro s
    apply Subtype.ext
    funext j
    change e j.unop (colimit.ι D j.unop ≫ colimit.desc D (coconeOfSection s)) = s.val j
    rw [colimit.ι_desc]
    exact (e j.unop).apply_symm_apply _

private theorem segalTest {n : ℕ} (t : TestIndex n) (X : GridPresheaf.{u} n) :
    Nonempty (IsLimit (X.mapCone (gridCocone t).op)) ↔
      Function.Bijective (fun g : (testCocone.{u} t).pt ⟶ X => testMap t ≫ g) := by
  rw [Types.isLimit_iff_bijective_sectionOfCone,
    ← Function.Bijective.of_comp_iff _ uliftYonedaEquiv.bijective]
  have h :
      Types.sectionOfCone (X.mapCone (gridCocone t).op) ∘ uliftYonedaEquiv =
        colimitSections (gridDiagram t) X ∘ (fun g => testMap t ≫ g) := by
    funext g
    apply Subtype.ext
    funext j
    change X.map ((gridCocone t).ι.app j.unop).op (uliftYonedaEquiv g) =
      uliftYonedaEquiv (colimit.ι (yonedaDiagram.{u} t) j.unop ≫ (testMap t ≫ g))
    rw [uliftYonedaEquiv_naturality, ← Category.assoc]
    simp only [testMap, colimit.ι_desc]
    rfl
  rw [h]
  exact (colimitSections (gridDiagram t) X).comp_bijective _

private theorem segalObjects_eq (n : ℕ) : segalObjects.{u} n = (tests.{u} n).isLocal := by
  funext P
  apply propext
  constructor
  · intro h A B f hf
    rcases hf with ⟨t⟩
    exact (segalTest t P).mp (h t)
  · intro h t
    exact (segalTest t P).mpr (h _ ⟨t⟩)

private theorem stringArrowsFinite (m : ℕ) : Finite (Arrow (WalkingMultispan (stringShape m))) := by
  let : Finite (WalkingMultispan (stringShape m)) :=
    Finite.of_surjective
      (Sum.elim (WalkingMultispan.left (J := stringShape m)) WalkingMultispan.right)
      (by rintro (a | b); exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩])
  let f : WalkingMultispan (stringShape m) ⊕ (Fin m ⊕ Fin m) →
      Arrow (WalkingMultispan (stringShape m)) :=
    Sum.elim (fun a => Arrow.mk (𝟙 a))
      (Sum.elim (fun a => Arrow.mk (WalkingMultispan.Hom.fst (J := stringShape m) a))
        (fun a => Arrow.mk (WalkingMultispan.Hom.snd (J := stringShape m) a)))
  apply Finite.of_surjective f
  rintro ⟨_, _, h⟩
  change WalkingMultispan.Hom _ _ at h
  cases h with
  | id => exact ⟨.inl _, rfl⟩
  | fst a => exact ⟨.inr (.inl a), rfl⟩
  | snd a => exact ⟨.inr (.inr a), rfl⟩

private theorem foldColimits (n : ℕ) : HasColimitsOfSize.{u, u} (FoldCat.{u} n) := by
  unfold FoldCat
  rw [segalObjects_eq]
  let := Cardinal.fact_isRegular_aleph0.{u}
  have : MorphismProperty.IsSmall.{u} (tests.{u} n) := by
    have : Small.{u} (TestIndex n) := small_lift.{0, u} _
    exact MorphismProperty.isSmall_ofHoms _
  -- Every test has finitely presentable source and target.
  have : (tests.{u} n).isLocal.ι.IsRightAdjoint := by
    apply MorphismProperty.isRightAdjoint_ι_isLocal _ Cardinal.aleph0.{u}
    rintro _ _ _ ⟨t⟩
    constructor
    · let := stringArrowsFinite t.2.2
      have (j : WalkingMultispan (stringShape t.2.2)) :
          IsCardinalPresentable
            ((yonedaDiagram.{u} t).obj j)
            Cardinal.aleph0.{u} := by
        change IsCardinalPresentable (uliftYoneda.obj _) Cardinal.aleph0.{u}
        infer_instance
      exact isCardinalPresentable_of_isColimit _ (colimit.isColimit _) _
        (hasCardinalLT_of_finite _ _ le_rfl)
    · change IsCardinalPresentable (uliftYoneda.obj _) Cardinal.aleph0.{u}
      infer_instance
  let : Reflective (tests.{u} n).isLocal.ι :=
    { L := _
      adj := Adjunction.ofIsRightAdjoint _ }
  exact hasColimits_of_reflective (tests.{u} n).isLocal.ι

end OMA.S_mo_220177

open CategoryTheory CategoryTheory.Limits OMA.S_mo_220177

theorem OMA.solution : type_of% @OMA.S_mo_220177.main := by
  intro n
  let := foldColimits n
  exact ⟨inferInstance, inferInstance, inferInstance⟩
