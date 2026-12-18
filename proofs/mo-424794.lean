import OMAStatements.S_mo_424794
open CategoryTheory MonoidalCategory Opposite

/-!
Take two object degrees and a copy of ℤ/2 as the automorphism group of each.
The Hom-set bijection adds the degree of its first object to the arrow label.
An arrow preserves that degree, so the twist is natural in all three variables.
The proposed unitor equation compares the twists at degrees one and zero.
-/
namespace UnitorCounterexample

private abbrev Bit := ZMod 2
private structure Gr where
  degree : Bit

private structure Arrow (x y : Gr) where
  same : x = y
  label : Bit

private theorem arrow_ext {x y : Gr} {f g : Arrow x y} (e : f.label = g.label) : f = g := by
  cases f; cases g; congr

private instance gradeCategory : Category.{0} Gr where
  Hom := Arrow
  id _ := ⟨rfl,0⟩
  comp f g := ⟨f.same.trans g.same,f.label+g.label⟩
  id_comp _ := arrow_ext (zero_add _)
  comp_id _ := arrow_ext (add_zero _)
  assoc _ _ _ := arrow_ext (add_assoc ..)

private def plus (x y : Gr) : Gr := ⟨x.degree+y.degree⟩
private def zero : Gr := ⟨0⟩

private def unitIso {x y : Gr} (h : x = y) : x ≅ y where
  hom := ⟨h,0⟩
  inv := ⟨h.symm,0⟩
  hom_inv_id := arrow_ext (zero_add _)
  inv_hom_id := arrow_ext (zero_add _)

private instance tensorData : MonoidalCategoryStruct Gr where
  tensorObj := plus
  tensorUnit := zero
  whiskerLeft x _ _ f := ⟨congrArg (plus x) f.same,f.label⟩
  whiskerRight f y := ⟨congrArg (fun x => plus x y) f.same,f.label⟩
  tensorHom f g := ⟨congrArg₂ plus f.same g.same, f.label+g.label⟩
  associator x y z := unitIso (by cases x; cases y; cases z; simp [plus,add_assoc])
  leftUnitor x := unitIso (by cases x; simp [plus,zero])
  rightUnitor x := unitIso (by cases x; simp [plus,zero])

private instance : MonoidalCategory Gr := by
  apply MonoidalCategory.ofTensorHom
  all_goals
    unfold autoParam
    intros
    apply arrow_ext
    dsimp only [CategoryStruct.id, CategoryStruct.comp, MonoidalCategoryStruct.tensorHom,
      MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight,
      MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor, tensorData, gradeCategory, unitIso]
    abel

private def flip {x y : Gr} (f : x ⟶ y) : y ⟶ x := ⟨f.same.symm,f.label⟩

private def dual : Grᵒᵖ ⥤ Gr where
  obj := unop
  map f := flip f.unop
  map_id _ := rfl
  map_comp _ _ := arrow_ext (add_comm ..)

private def undual : Gr ⥤ Grᵒᵖ where
  obj := op
  map f := (flip f).op
  map_id _ := rfl
  map_comp _ _ := by apply Quiver.Hom.unop_inj; exact arrow_ext (add_comm ..)

private theorem inv₁ : undual ⋙ dual = 𝟭 Gr := rfl

private theorem inv₂ : dual ⋙ undual = 𝟭 Grᵒᵖ := rfl

private theorem label_eqToHom {x y : Gr} (h : x=y) : (eqToHom h).label=0 := by
  subst y; rfl

private theorem switch (x y z : Gr) : plus x y=z ↔ x=plus y z := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  obtain ⟨c⟩ := z
  simpa [plus] using (show ∀ i j k : Bit, i+j=k ↔ i=j+k by decide) a b c

private def twist (x y z : Gr) :
    (x ⊗ y ⟶ dual.obj (op z)) ≃ (x ⟶ dual.obj (op (y ⊗ z))) where
  toFun f := ⟨(switch x y z).mp f.same, f.label+x.degree⟩
  invFun g := ⟨(switch x y z).mpr g.same, g.label-x.degree⟩
  left_inv _ := arrow_ext (add_sub_cancel_right ..)
  right_inv _ := arrow_ext (sub_add_cancel ..)

private theorem fails : ¬ (type_of% @OMA.S_mo_424794.main) := by
  intro h
  have assoc0 (X Y Z : Gr) : ∃ e : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom e := by
    let e := (α_ X Y Z).hom.same
    exact ⟨e,arrow_ext (label_eqToHom e).symm⟩
  have nat₁ (X X' Y Z : Gr) (g : X' ⟶ X) (f : X ⊗ Y ⟶ dual.obj (op Z)) :
      twist X' Y Z ((g ▷ Y) ≫ f) = g ≫ twist X Y Z f := by
    apply arrow_ext
    change (g.label+f.label)+X'.degree = g.label+(f.label+X.degree)
    rw [congrArg Gr.degree g.same]; abel
  have nat₂ (X Y Y' Z : Gr) (g : Y' ⟶ Y) (f : X ⊗ Y ⟶ dual.obj (op Z)) :
      twist X Y' Z ((X ◁ g) ≫ f) = twist X Y Z f ≫ dual.map (g ▷ Z).op := by
    apply arrow_ext
    change (g.label+f.label)+X.degree = (f.label+X.degree)+g.label
    abel
  have nat₃ (X Y Z Z' : Gr) (g : Z' ⟶ Z) (f : X ⊗ Y ⟶ dual.obj (op Z)) :
      twist X Y Z' (f ≫ dual.map g.op) = twist X Y Z f ≫ dual.map (Y ◁ g).op := by
    apply arrow_ext
    change (f.label+g.label)+X.degree = (f.label+X.degree)+g.label
    abel
  obtain ⟨e,he⟩ := h Gr dual undual inv₁ inv₂ assoc0 twist nat₁ nat₂ nat₃ ⟨1⟩ ⟨0⟩
  have eq := congrArg Arrow.label he
  change (0 + (0+1) : Bit) = ((0+(eqToHom _ : (⟨0⟩ : Gr) ⟶ _).label)+0)+0+(eqToHom e).label at eq
  simp only [label_eqToHom,add_zero,zero_add] at eq
  exact one_ne_zero eq

end UnitorCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424794.main) := UnitorCounterexample.fails
