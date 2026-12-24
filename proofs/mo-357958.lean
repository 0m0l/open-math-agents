import OMAStatements.S_mo_357958
import Mathlib

open CategoryTheory MonoidalCategory BraidedCategory Opposite

namespace OMA.S_mo_357958_Aux

universe v₁ v₂ u₁ u₂

private def oplaxToOpLax {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} (h : F.OplaxMonoidal) : F.op.LaxMonoidal :=
  letI : F.OplaxMonoidal := h
  { ε := (Functor.OplaxMonoidal.η F).op
    μ := fun X Y => (Functor.OplaxMonoidal.δ F X.unop Y.unop).op
    μ_natural_left := fun f Z =>
      Quiver.Hom.unop_inj (by
        dsimp
        exact Functor.OplaxMonoidal.δ_natural_left F f.unop Z.unop)
    μ_natural_right := fun Z f =>
      Quiver.Hom.unop_inj (by
        dsimp
        exact Functor.OplaxMonoidal.δ_natural_right F Z.unop f.unop)
    associativity := fun X Y Z =>
      Quiver.Hom.unop_inj (by
        simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
          Functor.op_map, unop_op, unop_tensorObj, Functor.op_obj, Category.assoc]
        exact (Functor.OplaxMonoidal.associativity_inv F X.unop Y.unop Z.unop).symm)
    left_unitality := fun X =>
      Quiver.Hom.unop_inj (by
        simp only [unop_comp, unop_whiskerRight, unop_hom_leftUnitor, Functor.op_map, unop_op,
          unop_tensorUnit, Functor.op_obj, Category.assoc]
        exact Functor.OplaxMonoidal.left_unitality F X.unop)
    right_unitality := fun X =>
      Quiver.Hom.unop_inj (by
        simp only [unop_comp, unop_whiskerLeft, unop_hom_rightUnitor, Functor.op_map, unop_op,
          unop_tensorUnit, Functor.op_obj, Category.assoc]
        exact Functor.OplaxMonoidal.right_unitality F X.unop) }

private def opLaxToOplax {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} (h : F.op.LaxMonoidal) : F.OplaxMonoidal :=
  letI : F.op.LaxMonoidal := h
  { η := (Functor.LaxMonoidal.ε F.op).unop
    δ := fun X Y => (Functor.LaxMonoidal.μ F.op (op X) (op Y)).unop
    δ_natural_left := fun f Z => by
      have hnat := congrArg Quiver.Hom.unop
        (Functor.LaxMonoidal.μ_natural_left F.op f.op (op Z))
      simpa using hnat
    δ_natural_right := fun Z f => by
      have hnat := congrArg Quiver.Hom.unop
        (Functor.LaxMonoidal.μ_natural_right F.op (op Z) f.op)
      simpa using hnat
    oplax_associativity := fun X Y Z => by
      have hassoc := congrArg Quiver.Hom.unop
        (Functor.LaxMonoidal.associativity_inv F.op (op X) (op Y) (op Z))
      simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_inv_associator,
        Functor.op_map, unop_op, unop_tensorObj, Functor.op_obj, Category.assoc] at hassoc
      exact hassoc.symm
    oplax_left_unitality := fun X => by
      have hl := congrArg Quiver.Hom.unop
        (Functor.LaxMonoidal.left_unitality F.op (op X))
      simpa [Category.assoc] using hl
    oplax_right_unitality := fun X => by
      have hr := congrArg Quiver.Hom.unop
        (Functor.LaxMonoidal.right_unitality F.op (op X))
      simpa [Category.assoc] using hr }

private def oplaxEquivOpLax {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (F : C ⥤ D) : F.OplaxMonoidal ≃ F.op.LaxMonoidal where
  toFun := oplaxToOpLax
  invFun := opLaxToOplax
  left_inv h := by cases h; rfl
  right_inv h := by cases h; rfl

private lemma inv_unique {D : Type u₂} [Category.{v₂} D] {A B : D}
    {f : A ⟶ B} {g₁ g₂ : B ⟶ A} (h1 : g₁ ≫ f = 𝟙 B) (h2 : f ≫ g₂ = 𝟙 A) : g₁ = g₂ := by
  calc g₁ = g₁ ≫ (f ≫ g₂) := by rw [h2, Category.comp_id]
    _ = (g₁ ≫ f) ≫ g₂ := (Category.assoc _ _ _).symm
    _ = g₂ := by rw [h1, Category.id_comp]

private lemma monoidal_ext_lax {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} {m₁ m₂ : F.Monoidal} (h : m₁.toLaxMonoidal = m₂.toLaxMonoidal) : m₁ = m₂ := by
  have hε_eq : m₁.toLaxMonoidal.ε = m₂.toLaxMonoidal.ε :=
    congrArg (fun l : F.LaxMonoidal => l.ε) h
  have hμ_eq : ∀ X Y, m₁.toLaxMonoidal.μ X Y = m₂.toLaxMonoidal.μ X Y :=
    fun X Y => congrArg (fun l : F.LaxMonoidal => l.μ X Y) h
  have hη : m₁.toOplaxMonoidal.η = m₂.toOplaxMonoidal.η :=
    inv_unique m₁.η_ε (by rw [hε_eq]; exact m₂.ε_η)
  have hδ : m₁.toOplaxMonoidal.δ = m₂.toOplaxMonoidal.δ :=
    funext fun X => funext fun Y =>
      inv_unique (m₁.δ_μ X Y) (by rw [hμ_eq X Y]; exact m₂.μ_δ X Y)
  have ho : m₁.toOplaxMonoidal = m₂.toOplaxMonoidal := by
    cases h1 : m₁.toOplaxMonoidal; cases h2 : m₂.toOplaxMonoidal
    rw [h1, h2] at hη hδ
    dsimp at hη hδ
    subst hη; subst hδ; rfl
  cases m₁; cases m₂; dsimp at h ho; cases h; cases ho; rfl

private lemma monoidal_ext_oplax {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} {m₁ m₂ : F.Monoidal} (h : m₁.toOplaxMonoidal = m₂.toOplaxMonoidal) : m₁ = m₂ := by
  have hη_eq : m₁.toOplaxMonoidal.η = m₂.toOplaxMonoidal.η :=
    congrArg (fun o : F.OplaxMonoidal => o.η) h
  have hδ_eq : ∀ X Y, m₁.toOplaxMonoidal.δ X Y = m₂.toOplaxMonoidal.δ X Y :=
    fun X Y => congrArg (fun o : F.OplaxMonoidal => o.δ X Y) h
  have hε : m₁.toLaxMonoidal.ε = m₂.toLaxMonoidal.ε :=
    inv_unique m₁.ε_η (by rw [hη_eq]; exact m₂.η_ε)
  have hμ : m₁.toLaxMonoidal.μ = m₂.toLaxMonoidal.μ :=
    funext fun X => funext fun Y =>
      inv_unique (m₁.μ_δ X Y) (by rw [hδ_eq X Y]; exact m₂.δ_μ X Y)
  have hl : m₁.toLaxMonoidal = m₂.toLaxMonoidal := by
    cases h1 : m₁.toLaxMonoidal; cases h2 : m₂.toLaxMonoidal
    rw [h1, h2] at hε hμ
    dsimp at hε hμ
    subst hε; subst hμ; rfl
  cases m₁; cases m₂; dsimp at h hl; cases h; cases hl; rfl

private noncomputable def monoidalToOp {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} (m : F.Monoidal) : F.op.Monoidal :=
  letI : F.Monoidal := m
  let hL : F.op.LaxMonoidal := oplaxToOpLax m.toOplaxMonoidal
  letI : F.op.LaxMonoidal := hL
  haveI : IsIso (Functor.LaxMonoidal.ε F.op) := by
    change IsIso (Functor.OplaxMonoidal.η F).op; infer_instance
  haveI : ∀ X Y : Cᵒᵖ, IsIso (Functor.LaxMonoidal.μ F.op X Y) := fun X Y => by
    change IsIso (Functor.OplaxMonoidal.δ F X.unop Y.unop).op; infer_instance
  Functor.Monoidal.ofLaxMonoidal F.op

private noncomputable def opMonoidalToMonoidal {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    {F : C ⥤ D} (m : F.op.Monoidal) : F.Monoidal :=
  letI : F.op.Monoidal := m
  let hO : F.OplaxMonoidal := opLaxToOplax m.toLaxMonoidal
  letI : F.OplaxMonoidal := hO
  haveI : IsIso (Functor.OplaxMonoidal.η F) := by
    change IsIso (Functor.LaxMonoidal.ε F.op).unop; infer_instance
  haveI : ∀ X Y : C, IsIso (Functor.OplaxMonoidal.δ F X Y) := fun X Y => by
    change IsIso (Functor.LaxMonoidal.μ F.op (op X) (op Y)).unop; infer_instance
  Functor.Monoidal.ofOplaxMonoidal F

private def opProdEquivalence
    (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory.{v₁} C₁]
    (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory.{v₂} C₂] :
    (C₁ × C₂)ᵒᵖ ≌ C₁ᵒᵖ × C₂ᵒᵖ where
  functor :=
    { obj := fun X => (op X.unop.1, op X.unop.2)
      map := fun f => (f.unop.1.op, f.unop.2.op) }
  inverse :=
    { obj := fun X => op (X.1.unop, X.2.unop)
      map := fun f => Quiver.Hom.op (f.1.unop, f.2.unop) }
  unitIso := NatIso.ofComponents (fun X => Iso.refl X)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X)

private def opProdFunctorMonoidal
    (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory.{v₁} C₁]
    (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory.{v₂} C₂] :
    (opProdEquivalence C₁ C₂).functor.Monoidal where
  ε := 𝟙 _
  δ _ _ := 𝟙 _
  η := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  μ_natural_right _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  associativity _ _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  left_unitality _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  right_unitality _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  δ_natural_left _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  δ_natural_right _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  oplax_associativity _ _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  oplax_left_unitality _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  oplax_right_unitality _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  ε_η := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  η_ε := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  μ_δ _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp
  δ_μ _ _ := by apply Prod.ext <;> dsimp [opProdEquivalence] <;> simp

end OMA.S_mo_357958_Aux

theorem OMA.solution : type_of% @OMA.S_mo_357958.main := by
  intro C _ _ D _ _ F
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.S_mo_357958_Aux.oplaxEquivOpLax F, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact ⟨rfl, fun _ _ => rfl⟩
    · intro h
      refine ⟨⟨?_, ?_⟩, fun m₁ m₂ h₁ h₂ =>
        OMA.S_mo_357958_Aux.monoidal_ext_lax (h₁.trans h₂.symm)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨@Functor.Monoidal.εIso _ _ _ _ _ _ F m |>.isIso_hom,
          fun X Y => (@Functor.Monoidal.μIso _ _ _ _ _ _ F m X Y).isIso_hom⟩
      · rintro ⟨hε, hμ⟩
        letI : F.LaxMonoidal := h
        haveI : IsIso (Functor.LaxMonoidal.ε F) := hε
        haveI : ∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y) := hμ
        exact ⟨Functor.Monoidal.ofLaxMonoidal F, rfl⟩
    · intro h
      refine ⟨⟨?_, ?_⟩, fun m₁ m₂ h₁ h₂ =>
        OMA.S_mo_357958_Aux.monoidal_ext_oplax (h₁.trans h₂.symm)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨(@Functor.Monoidal.εIso _ _ _ _ _ _ F m).isIso_inv,
          fun X Y => (@Functor.Monoidal.μIso _ _ _ _ _ _ F m X Y).isIso_inv⟩
      · rintro ⟨hη, hδ⟩
        letI : F.OplaxMonoidal := h
        haveI : IsIso (Functor.OplaxMonoidal.η F) := hη
        haveI : ∀ X Y : C, IsIso (Functor.OplaxMonoidal.δ F X Y) := hδ
        exact ⟨Functor.Monoidal.ofOplaxMonoidal F, rfl⟩
    · refine ⟨{ toFun := OMA.S_mo_357958_Aux.monoidalToOp
                invFun := OMA.S_mo_357958_Aux.opMonoidalToMonoidal
                left_inv := fun m => by
                  apply OMA.S_mo_357958_Aux.monoidal_ext_oplax
                  rfl
                right_inv := fun m => by
                  apply OMA.S_mo_357958_Aux.monoidal_ext_lax
                  rfl }, fun m => rfl⟩
    · intro _ _ h
      constructor
      · intro hbr X Y
        exact Quiver.Hom.unop_inj (hbr Y X)
      · intro hbr X Y
        exact congrArg Quiver.Hom.unop (hbr Y X)
  · intro _ X Y
    exact Quiver.Hom.unop_inj (by simp)
  · intro C₁ _ _ C₂ _ _
    exact ⟨OMA.S_mo_357958_Aux.opProdEquivalence C₁ C₂,
      ⟨OMA.S_mo_357958_Aux.opProdFunctorMonoidal C₁ C₂⟩⟩
  · intro L R adj
    refine ⟨⟨adj.laxMonoidalEquivOplaxMonoidal, fun hR => ?_⟩, ?_, ?_, ?_⟩
    · letI : R.LaxMonoidal := hR
      refine ⟨?_, fun X Y => ?_⟩
      · exact adj.leftAdjointOplaxMonoidal_η
      · exact adj.leftAdjointOplaxMonoidal_δ X Y
    · exact ⟨fun ⟨h⟩ => ⟨adj.op.laxMonoidalEquivOplaxMonoidal.symm h⟩,
             fun ⟨h⟩ => ⟨adj.op.laxMonoidalEquivOplaxMonoidal h⟩⟩
    · intro _ _
      exact ⟨adj.rightAdjointLaxMonoidal⟩
    · intro _ _
      exact ⟨adj.leftAdjointOplaxMonoidal⟩
