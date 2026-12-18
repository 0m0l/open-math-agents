import OMAStatements.S_mo_416950

open CategoryTheory

namespace OMA_Helpers

def groupoidOpFunctor (G : Type) [Groupoid G] : G ⥤ Gᵒᵖ where
  obj a := Opposite.op a
  map f := (Groupoid.inv f).op
  map_id a := by
    simp [Groupoid.inv_eq_inv]
  map_comp f g := by
    simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, op_comp]

def groupoidUnopFunctor (G : Type) [Groupoid G] : Gᵒᵖ ⥤ G where
  obj a := a.unop
  map f := Groupoid.inv f.unop
  map_id a := by
    simp [Groupoid.inv_eq_inv]
  map_comp f g := by
    simp only [unop_comp, Groupoid.inv_eq_inv, IsIso.inv_comp]

def groupoidOpEquiv (G : Type) [Groupoid G] : G ≌ Gᵒᵖ where
  functor := groupoidOpFunctor G
  inverse := groupoidUnopFunctor G
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [groupoidOpFunctor, groupoidUnopFunctor, Groupoid.inv_eq_inv]
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    simp [groupoidOpFunctor, groupoidUnopFunctor, Groupoid.inv_eq_inv]
  functor_unitIso_comp a := by
    change (Groupoid.inv (𝟙 a)).op ≫ 𝟙 (Opposite.op a) = 𝟙 (Opposite.op a)
    simp [Groupoid.inv_eq_inv]

def homPresheaf (C : Type) [SmallCategory C] (x : C) : Cᵒᵖ ⥤ Type where
  obj y := y.unop ⟶ x
  map f := TypeCat.ofHom (fun g => f.unop ≫ g)
  map_id _ := by
    ext g
    exact Category.id_comp g
  map_comp f g := by
    ext h
    exact Category.assoc g.unop f.unop h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_416950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ x u y f
    let v₀ : Over x := Over.mk (f ≫ u.hom)
    let φ₀ : v₀ ⟶ u := Over.homMk f rfl
    refine ⟨⟨v₀, ⟨φ₀, rfl, by simp [φ₀]⟩⟩, trivial, ?_⟩
    rintro ⟨v, ⟨φ, hvy, hφ⟩⟩ _
    rcases v with ⟨vleft, ⟨⟩, vhom⟩
    change vleft = y at hvy
    subst hvy
    have hφeq : φ.left = f := by
      simpa only [eqToHom_refl, Category.id_comp] using hφ
    have hvhomeq : vhom = f ≫ u.hom := by
      have hw := Over.w φ
      change φ.left ≫ u.hom = vhom at hw
      rw [← hw, hφeq]
    subst hvhomeq
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    ext
    exact hφeq
  · intro C _ x
    exact ⟨homPresheaf C x, fun _ => Equiv.refl _, fun _ _ => rfl⟩
  · intro G _
    refine ⟨groupoidOpEquiv G, fun _ => rfl, fun f => ?_⟩
    change eqToHom rfl ≫ (Groupoid.inv f).op ≫ eqToHom rfl = (Groupoid.inv f).op
    simp
