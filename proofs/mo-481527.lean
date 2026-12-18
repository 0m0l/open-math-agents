import OMAStatements.S_mo_481527
import Mathlib

namespace OMA.P_mo_481527

open CategoryTheory

/-- Precomposition with the unit is bijective on maps into the essential image. -/
theorem unit_bij {C D : Type*} [Category* C] [Category* D] (i : D ⥤ C) [Reflective i]
    (A : C) {B : C} (hB : i.essImage B) :
    Function.Bijective
      (fun g : i.obj ((reflector i).obj A) ⟶ B => (reflectorAdjunction i).unit.app A ≫ g) := by
  have e := (unitCompPartialBijective A hB).symm.bijective
  have hfun : ⇑(unitCompPartialBijective A hB).symm =
      fun g => (reflectorAdjunction i).unit.app A ≫ g := by
    funext g
    exact unitCompPartialBijective_symm_apply A hB g
  rw [hfun] at e
  exact e

/-- Naturality of a composite of two units. -/
theorem comp_nat {C : Type*} [Category* C] (F G : C ⥤ C) (a : 𝟭 C ⟶ F) (b : 𝟭 C ⟶ G)
    {X Y : C} (f : X ⟶ Y) :
    f ≫ (a.app Y ≫ b.app (F.obj Y)) = (a.app X ≫ b.app (F.obj X)) ≫ (F ⋙ G).map f := by
  have e1 : f ≫ a.app Y = a.app X ≫ F.map f := a.naturality f
  have e2 : F.map f ≫ b.app (F.obj Y) = b.app (F.obj X) ≫ G.map (F.map f) :=
    b.naturality (F.map f)
  calc f ≫ (a.app Y ≫ b.app (F.obj Y)) = (f ≫ a.app Y) ≫ b.app (F.obj Y) :=
        (Category.assoc _ _ _).symm
    _ = (a.app X ≫ F.map f) ≫ b.app (F.obj Y) := by rw [e1]
    _ = a.app X ≫ (F.map f ≫ b.app (F.obj Y)) := Category.assoc _ _ _
    _ = a.app X ≫ (b.app (F.obj X) ≫ G.map (F.map f)) := by rw [e2]
    _ = (a.app X ≫ b.app (F.obj X)) ≫ (F ⋙ G).map f := (Category.assoc _ _ _).symm

/-- The unit is a local equivalence for the local objects. -/
theorem unit_local {C D : Type*} [Category* C] [Category* D] (W : MorphismProperty C)
    (i : D ⥤ C) [Reflective i] (h : i.essImage = W.isLocal) (A : C) :
    W.isLocal.isLocal ((reflectorAdjunction i).unit.app A) := by
  intro Z hZ
  rw [← h] at hZ
  exact unit_bij i A hZ

/-- The second reflection keeps objects that are local for the first class. -/
theorem preserves {C D : Type*} [Category* C] [Category* D] (W₁ W₂ : MorphismProperty C)
    (i₂ : D ⥤ C) [Reflective i₂] (h₂ : i₂.essImage = W₂.isLocal)
    (colocal₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f →
      W₂.isLocal.isLocal.isColocal X ∧ W₂.isLocal.isLocal.isColocal Y)
    (Z : C) (hZ : W₁.isLocal Z) : W₁.isLocal (i₂.obj ((reflector i₂).obj Z)) := by
  intro A B f hf
  have hη := unit_local W₂ i₂ h₂ Z
  have hA := (colocal₁ f hf).1 _ hη
  have hB := (colocal₁ f hf).2 _ hη
  have hcomp :
      (fun g : B ⟶ i₂.obj ((reflector i₂).obj Z) => f ≫ g) ∘
        (fun g : B ⟶ Z => g ≫ (reflectorAdjunction i₂).unit.app Z) =
      (fun g : A ⟶ Z => g ≫ (reflectorAdjunction i₂).unit.app Z) ∘
        (fun g : B ⟶ Z => f ≫ g) := by
    funext g
    simp only [Function.comp_apply, Category.assoc]
  have h2 : Function.Bijective
      ((fun g : A ⟶ Z => g ≫ (reflectorAdjunction i₂).unit.app Z) ∘
        (fun g : B ⟶ Z => f ≫ g)) := hA.comp (hZ f hf)
  rw [← hcomp] at h2
  exact (Function.Bijective.of_comp_iff _ hB).mp h2

/-- Two reflections with the same universal property are isomorphic. -/
theorem iso_of_univ {C : Type*} [Category* C] (P : C → Prop) (F G : C ⥤ C)
    (a : ∀ X, X ⟶ F.obj X) (b : ∀ X, X ⟶ G.obj X)
    (na : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ a Y = a X ≫ F.map f)
    (nb : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ≫ b Y = b X ≫ G.map f)
    (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X))
    (ha : ∀ X T, P T → Function.Bijective (fun g : F.obj X ⟶ T => a X ≫ g))
    (hb : ∀ X T, P T → Function.Bijective (fun g : G.obj X ⟶ T => b X ≫ g)) :
    Nonempty (F ≅ G) := by
  choose φ hφ using fun X => (ha X (G.obj X) (hG X)).2 (b X)
  choose ψ hψ using fun X => (hb X (F.obj X) (hF X)).2 (a X)
  have hφ' : ∀ X, a X ≫ φ X = b X := hφ
  have hψ' : ∀ X, b X ≫ ψ X = a X := hψ
  refine ⟨NatIso.ofComponents (fun X => ⟨φ X, ψ X, ?_, ?_⟩) ?_⟩
  · apply (ha X (F.obj X) (hF X)).1
    show a X ≫ φ X ≫ ψ X = a X ≫ 𝟙 _
    rw [← Category.assoc, hφ', hψ', Category.comp_id]
  · apply (hb X (G.obj X) (hG X)).1
    show b X ≫ ψ X ≫ φ X = b X ≫ 𝟙 _
    rw [← Category.assoc, hψ', hφ', Category.comp_id]
  · intro X Y f
    show F.map f ≫ φ Y = φ X ≫ G.map f
    apply (ha X (G.obj Y) (hG Y)).1
    show a X ≫ F.map f ≫ φ Y = a X ≫ φ X ≫ G.map f
    calc a X ≫ F.map f ≫ φ Y = (a X ≫ F.map f) ≫ φ Y := (Category.assoc _ _ _).symm
      _ = (f ≫ a Y) ≫ φ Y := by rw [na f]
      _ = f ≫ b Y := by rw [Category.assoc, hφ' Y]
      _ = b X ≫ G.map f := nb f
      _ = (a X ≫ φ X) ≫ G.map f := by rw [hφ' X]
      _ = a X ≫ φ X ≫ G.map f := Category.assoc _ _ _

end OMA.P_mo_481527

open CategoryTheory OMA.P_mo_481527 in
theorem OMA.solution : type_of% @OMA.S_mo_481527.main := by
  intro C D₁ D₂ _ _ _ W₁ W₂ i₁ i₂ _ _ h₁ h₂ colocal₁ colocal₂
  have hloc1 : ∀ X, W₁.isLocal (i₁.obj ((reflector i₁).obj X)) := by
    intro X
    rw [← h₁]
    exact i₁.obj_mem_essImage _
  have hloc2 : ∀ X, W₂.isLocal (i₂.obj ((reflector i₂).obj X)) := by
    intro X
    rw [← h₂]
    exact i₂.obj_mem_essImage _
  refine iso_of_univ (fun T => W₁.isLocal T ∧ W₂.isLocal T) _ _
    (fun X => (reflectorAdjunction i₁).unit.app X ≫
      (reflectorAdjunction i₂).unit.app (i₁.obj ((reflector i₁).obj X)))
    (fun X => (reflectorAdjunction i₂).unit.app X ≫
      (reflectorAdjunction i₁).unit.app (i₂.obj ((reflector i₂).obj X)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro X Y f
    exact comp_nat _ _ (reflectorAdjunction i₁).unit (reflectorAdjunction i₂).unit f
  · intro X Y f
    exact comp_nat _ _ (reflectorAdjunction i₂).unit (reflectorAdjunction i₁).unit f
  · intro X
    exact ⟨preserves W₁ W₂ i₂ h₂ colocal₁ _ (hloc1 X), hloc2 _⟩
  · intro X
    exact ⟨hloc1 _, preserves W₂ W₁ i₁ h₁ colocal₂ _ (hloc2 X)⟩
  · rintro X T ⟨hT₁, hT₂⟩
    rw [← h₁] at hT₁
    rw [← h₂] at hT₂
    simp only [Category.assoc]
    exact (unit_bij i₁ X hT₁).comp (unit_bij i₂ (i₁.obj ((reflector i₁).obj X)) hT₂)
  · rintro X T ⟨hT₁, hT₂⟩
    rw [← h₁] at hT₁
    rw [← h₂] at hT₂
    simp only [Category.assoc]
    exact (unit_bij i₂ X hT₂).comp (unit_bij i₁ (i₂.obj ((reflector i₂).obj X)) hT₁)
