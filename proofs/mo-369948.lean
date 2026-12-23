import OMAStatements.S_mo_369948
/- References:
Zhen Lin, comments on Kan extensions and restriction (MathOverflow, 2020), https://mathoverflow.net/questions/369948/kan-extensions-and-restriction
-/

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

namespace OMA.KanRestriction

variable {A B : Type} [SmallCategory A] [Category.{0} B]

private theorem retract_of_left (i : A ⥤ B) (b : B)
    (L : B ⥤ Type) (α : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ L)
    [L.IsLeftKanExtension α] (e : L ≅ coyoneda.obj (Opposite.op b)) :
    ∃ a : A, Nonempty (Retract b (i.obj a)) := by
  let H := coyoneda.obj (Opposite.op b)
  let y : L.obj b := e.inv.app b (𝟙 b)
  obtain ⟨j, f, hf⟩ := Limits.Types.jointly_surjective _
    (isPointwiseLeftKanExtensionOfIsLeftKanExtension L α b) y
  change L.map j.hom (α.app j.left f) = y at hf
  refine ⟨j.left, ⟨⟨e.hom.app (i.obj j.left) (α.app j.left f), j.hom, ?_⟩⟩⟩
  change H.map j.hom (e.hom.app (i.obj j.left) (α.app j.left f)) = 𝟙 b
  rw [← e.hom.naturality_apply, hf]
  exact ConcreteCategory.congr_hom (e.inv_hom_id_app b) (𝟙 b)

private theorem left_of_retract (i : A ⥤ B) [i.Full] {b : B} {a : A}
    (r : Retract b (i.obj a)) :
    (coyoneda.obj (Opposite.op b)).IsLeftKanExtension
      (𝟙 (i ⋙ coyoneda.obj (Opposite.op b))) := by
  let H := coyoneda.obj (Opposite.op b)
  let E := LeftExtension.mk H (𝟙 (i ⋙ H))
  have h : E.IsPointwiseLeftKanExtension := by
    intro x
    change IsColimit (E.coconeAt x)
    let representative (g : b ⟶ x) : CostructuredArrow i x :=
      CostructuredArrow.mk (r.r ≫ g)
    refine IsColimit.mk (fun s => ↾fun g => s.ι.app (representative g) r.i) ?_ ?_
    · intro s j
      apply ConcreteCategory.hom_ext
      intro f
      change b ⟶ i.obj j.left at f
      change s.ι.app (representative (f ≫ j.hom)) r.i = s.ι.app j f
      let k : representative (f ≫ j.hom) ⟶ j :=
        CostructuredArrow.homMk (i.preimage (r.r ≫ f)) (by
          change i.map (i.preimage (r.r ≫ f)) ≫ j.hom = r.r ≫ f ≫ j.hom
          rw [i.map_preimage]
          exact Category.assoc _ _ _)
      have hk := s.ι.naturality_apply k r.i
      change s.ι.app j (r.i ≫ i.map (i.preimage (r.r ≫ f))) =
        s.ι.app (representative (f ≫ j.hom)) r.i at hk
      have heq : r.i ≫ i.map (i.preimage (r.r ≫ f)) = f := by
        rw [i.map_preimage, ← Category.assoc, r.retract, Category.id_comp]
      exact hk.symm.trans (congrArg (fun t : b ⟶ i.obj j.left => s.ι.app j t) heq)
    · intro s m hm
      apply ConcreteCategory.hom_ext
      intro g
      change b ⟶ x at g
      have hg := ConcreteCategory.congr_hom (hm (representative g)) r.i
      change m (r.i ≫ r.r ≫ g) = s.ι.app (representative g) r.i at hg
      have heq : r.i ≫ (r.r ≫ g) = g := by
        rw [← Category.assoc, r.retract, Category.id_comp]
      rw [heq] at hg
      exact hg
  exact h.isLeftKanExtension

private theorem right_of_codense (i : A ⥤ B) [i.op.IsDense] (b : B) :
    (coyoneda.obj (op b)).IsRightKanExtension
      (𝟙 (i ⋙ coyoneda.obj (op b))) := by
  let H := coyoneda.obj (op b)
  let E := RightExtension.mk H (𝟙 (i ⋙ H))
  have h : E.IsPointwiseRightKanExtension := by
    intro x
    change IsLimit (E.coneAt x)
    let D := (LeftExtension.mk (𝟭 Bᵒᵖ) i.op.rightUnitor.inv).coconeAt (op x)
    let hd : IsColimit D := Classical.choice (IsDense.isDenseAt i.op (op x))
    have hD (j : CostructuredArrow i.op (op x)) : D.ι.app j = j.hom := by
      change 𝟙 _ ≫ j.hom = j.hom
      exact Category.id_comp _
    let asArrow (j : CostructuredArrow i.op (op x)) : StructuredArrow x i :=
      StructuredArrow.mk (Y := j.left.unop) j.hom.unop
    let dual (s : Cone (StructuredArrow.proj x i ⋙ (i ⋙ H))) (z : s.pt) :
        Cocone (CostructuredArrow.proj i.op (op x) ⋙ i.op) :=
      { pt := op b
        ι :=
          { app j := (s.π.app (asArrow j) z).op
            naturality := by
              intro j k f
              apply Quiver.Hom.unop_inj
              change s.π.app (asArrow k) z ≫ i.map f.left.unop = 𝟙 b ≫ s.π.app (asArrow j) z
              rw [Category.id_comp]
              let q : asArrow k ⟶ asArrow j := StructuredArrow.homMk f.left.unop
                (congrArg Quiver.Hom.unop (CostructuredArrow.w f))
              exact ConcreteCategory.congr_hom (s.w q) z } }
    refine IsLimit.mk (fun s => ↾fun z => (hd.desc (dual s z)).unop) ?_ ?_
    · intro s j
      apply ConcreteCategory.hom_ext
      intro z
      let k : CostructuredArrow i.op (op x) :=
        CostructuredArrow.mk (Y := op j.right) j.hom.op
      have he := hd.fac (dual s z) k
      rw [hD] at he
      have hf := congrArg Quiver.Hom.unop he
      change (hd.desc (dual s z)).unop ≫ j.hom = s.π.app (asArrow k) z at hf
      cases j
      exact hf
    · intro s m hm
      apply ConcreteCategory.hom_ext
      intro z
      apply Quiver.Hom.op_inj
      change (m z).op = hd.desc (dual s z)
      apply hd.hom_ext
      intro j
      rw [hd.fac, hD]
      apply Quiver.Hom.unop_inj
      change m z ≫ j.hom.unop = s.π.app (asArrow j) z
      exact ConcreteCategory.congr_hom (hm (asArrow j)) z
  exact h.isRightKanExtension

end OMA.KanRestriction

open OMA.KanRestriction in
theorem OMA.solution : type_of% @OMA.S_mo_369948.main := by
  constructor
  · intro A B _ _ i _ _ b L α _
    constructor
    · rintro ⟨e⟩
      exact retract_of_left i b L α e
    · rintro ⟨a, ⟨r⟩⟩
      haveI := left_of_retract i r
      exact ⟨L.leftKanExtensionUnique α (coyoneda.obj (op b)) (𝟙 _)⟩
  · intro A B _ _ i _ _ _ b R α _
    haveI := right_of_codense i b
    exact ⟨R.rightKanExtensionUnique α (coyoneda.obj (op b)) (𝟙 _)⟩
