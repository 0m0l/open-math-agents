import OMAStatements.S_mo_38424

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory CategoryTheory.Limits OMA.S_mo_38424

private abbrev P₁ := CategoryTheory.Prod.fst (Type) (Type)
private abbrev P₂ := CategoryTheory.Prod.snd (Type) (Type)

private def adj₁ : CategoryTheory.Prod.sectL (Type) Empty ⊣ P₁ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => {
      toFun := fun f => f.1
      invFun := fun f => (f, TypeCat.ofHom Empty.elim)
      left_inv := fun f => Prod.ext rfl (by ext x; exact x.elim)
      right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun _ _ => Prod.ext rfl (by ext x; exact x.elim)
    homEquiv_naturality_right := fun _ _ => rfl }

private def adj₂ : CategoryTheory.Prod.sectR Empty (Type) ⊣ P₂ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => {
      toFun := fun f => f.2
      invFun := fun f => (TypeCat.ofHom Empty.elim, f)
      left_inv := fun f => Prod.ext (by ext x; exact x.elim) rfl
      right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := fun _ _ => Prod.ext (by ext x; exact x.elim) rfl
    homEquiv_naturality_right := fun _ _ => rfl }

private theorem membership_bij (A : Type) : Function.Bijective
    (fun (s : Set A) => {x : A | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x}) := by
  have eq : (fun (s : Set A) => {x : A | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x}) = id := by
    funext s
    ext x
    constructor
    · rintro ⟨⟨⟨t, y⟩, hy⟩, rfl, rfl⟩
      exact hy
    · exact fun hx => ⟨⟨(s, x), hx⟩, rfl, rfl⟩
  rw [eq]
  exact Function.bijective_id

private theorem sum_bij (A B : Type) : Function.Bijective
    (Sum.elim Sum.inl Sum.inr : A ⊕ B → A ⊕ B) := by
  have h : (Sum.elim Sum.inl Sum.inr : A ⊕ B → A ⊕ B) = id := by
    funext x; cases x <;> rfl
  rw [h]
  exact Function.bijective_id

private def firstModel : Models := by
  letI : PreservesLimitsOfSize.{0,0} P₁ := adj₁.rightAdjoint_preservesLimits
  exact ⟨P₁, inferInstance, fun X => membership_bij X.1, fun X Y => sum_bij X.1 Y.1,
    ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩

private def secondModel : Models := by
  letI : PreservesLimitsOfSize.{0,0} P₂ := adj₂.rightAdjoint_preservesLimits
  exact ⟨P₂, inferInstance, fun X => membership_bij X.2, fun X Y => sum_bij X.2 Y.2,
    ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩

private abbrev U : E := (Unit, Empty)
private abbrev V : E := (Empty, Unit)

private def toPoint : plus U V ⟶ (Unit, Unit) :=
  (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))

private def fromPoint : (Unit, Unit) ⟶ plus U V :=
  (TypeCat.ofHom (fun _ => Sum.inl ()), TypeCat.ofHom (fun _ => Sum.inr ()))

private theorem point_id : toPoint ≫ fromPoint = 𝟙 _ := by
  apply Prod.ext
  · ext x
    rcases x with u | v
    · cases u; rfl
    · exact v.elim
  · ext x
    rcases x with u | v
    · exact u.elim
    · cases v; rfl

private theorem alternatives (F : Models) : Nonempty (F.obj.obj U) ∨ Nonempty (F.obj.obj V) := by
  obtain ⟨p⟩ := F.property.2.2.2.1
  obtain ⟨y, _⟩ := (F.property.2.2.1 U V).surjective (F.obj.map fromPoint p)
  cases y with
  | inl a => exact Or.inl ⟨a⟩
  | inr a => exact Or.inr ⟨a⟩

private theorem incompatible (F : Models) (u : F.obj.obj U) (v : F.obj.obj V) : False := by
  have h : Function.Injective (F.obj.map toPoint) := by
    intro a b hab
    have same := congrArg (F.obj.map fromPoint) hab
    simpa only [← Functor.map_comp_apply, point_id, Functor.map_id_apply] using same
  have := F.property.2.2.2.2
  have equal : F.obj.map (inl U V) u = F.obj.map (inr U V) v := h (Subsingleton.elim _ _)
  have bad : (Sum.inl u : F.obj.obj U ⊕ F.obj.obj V) = Sum.inr v :=
    (F.property.2.2.1 U V).injective equal
  cases bad

theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  constructor
  · intro h
    let F := firstModel ⨯ secondModel
    rcases alternatives F with hu | hv
    · obtain ⟨u⟩ := hu
      exact (show Empty from (prod.snd : F ⟶ secondModel).hom.app U u).elim
    · obtain ⟨v⟩ := hv
      exact (show Empty from (prod.fst : F ⟶ firstModel).hom.app V v).elim
  · intro h
    let F := firstModel ⨿ secondModel
    exact incompatible F ((coprod.inl : firstModel ⟶ F).hom.app U ())
      ((coprod.inr : secondModel ⟶ F).hom.app V ())
