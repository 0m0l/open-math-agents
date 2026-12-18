import OMAStatements.S_mo_382250

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_382250

universe u v w

namespace QHelper

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
  [HasLimitsOfSize.{v, max u v} D] (Q : Cᵒᵖ ⥤ D)

noncomputable def asCone {Z : D} {X : Cᵒᵖ ⥤ Type v}
    (a : X ⟶ Q ⋙ coyoneda.obj (op Z)) : Cone (CategoryOfElements.π X ⋙ Q) where
  pt := Z
  π :=
    { app := fun e => a.app e.1 e.2
      naturality := by
        intro e d f
        dsimp
        erw [Category.id_comp]
        have h := congrArg (fun k : X.obj e.1 ⟶ (Q ⋙ coyoneda.obj (op Z)).obj d.1 => k e.2) (a.naturality f.val)
        change a.app d.1 (X.map f.val e.2) = a.app e.1 e.2 ≫ Q.map f.val at h
        rw [f.property] at h
        exact h }

noncomputable def equiv (Z : D) (X : Cᵒᵖ ⥤ Type v) :
    (Z ⟶ qcohPrestack Q X) ≃ (X ⟶ Q ⋙ coyoneda.obj (op Z)) where
  toFun f :=
    { app := fun S => ↾fun x => f ≫ limit.π (CategoryOfElements.π X ⋙ Q) ⟨S, x⟩
      naturality := by
        intro S T g
        ext x
        let p := CategoryOfElements.homMk (F := X) ⟨S, x⟩ ⟨T, X.map g x⟩ g rfl
        change f ≫ limit.π (CategoryOfElements.π X ⋙ Q) ⟨T, X.map g x⟩ =
          (f ≫ limit.π (CategoryOfElements.π X ⋙ Q) ⟨S, x⟩) ≫ Q.map g
        rw [Category.assoc]
        exact congrArg (f ≫ ·) (limit.w (CategoryOfElements.π X ⋙ Q) p).symm }
  invFun a := limit.lift _ (asCone Q a)
  left_inv f := by
    apply limit.hom_ext
    intro e
    rw [limit.lift_π]
    rfl
  right_inv a := by
    ext S x
    exact limit.lift_π (asCone Q a) ⟨S, x⟩

lemma compat {Z : D} {X Y : Cᵒᵖ ⥤ Type v} (a : X ⟶ Y)
    (f : Z ⟶ qcohPrestack Q Y) :
    equiv Q Z X (f ≫ qcohPullback Q a) = a ≫ equiv Q Z Y f := by
  ext S x
  change (f ≫ qcohPullback Q a) ≫ limit.π (CategoryOfElements.π X ⋙ Q) ⟨S, x⟩ =
    f ≫ limit.π (CategoryOfElements.π Y ⋙ Q) ⟨S, a.app S x⟩
  erw [Category.assoc, qcohPullback, limit.lift_π]
  rfl

end QHelper

open QHelper

theorem OMA.solution : type_of% @OMA.S_mo_382250.main := by
  intro C _ D _ _ _ Q
  constructor
  · intro Z X
    exact ⟨equiv Q Z X, fun _ _ _ => rfl⟩
  intro I _ F c hc
  suffices h : Nonempty (IsLimit (qcohCoconeCone Q c)) by
    obtain ⟨l⟩ := h
    exact ⟨⟨l⟩, l.conePointUniqueUpToIso (limit.isLimit _),
      fun i => l.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (op i)⟩
  refine ⟨IsLimit.ofExistsUnique ?_⟩
  intro s
  let t : Cocone F :=
    { pt := Q ⋙ coyoneda.obj (op s.pt)
      ι :=
        { app := fun i => equiv Q s.pt (F.obj i) (s.π.app (op i))
          naturality := by
            intro i j g
            dsimp
            erw [Category.comp_id, ← compat]
            exact congrArg (equiv Q s.pt (F.obj i)) (s.w g.op) } }
  refine ⟨(equiv Q s.pt c.pt).symm (hc.desc t), ?_, ?_⟩
  · intro i
    apply (equiv Q s.pt (F.obj i.unop)).injective
    dsimp only [qcohCoconeCone]
    erw [compat, Equiv.apply_symm_apply]
    exact hc.fac t i.unop
  · intro m hm
    apply (equiv Q s.pt c.pt).injective
    erw [Equiv.apply_symm_apply]
    apply hc.hom_ext
    intro i
    erw [hc.fac, ← compat]
    exact congrArg (equiv Q s.pt (F.obj i)) (hm (op i))
