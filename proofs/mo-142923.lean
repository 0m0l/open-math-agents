import OMAStatements.S_mo_142923
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_142923

/-- If every morphism killed by `f` is zero and `f` is not mono, then `factorThruCoimage f`
is not mono. -/
theorem not_mono_k {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    [HasKernel f] [HasCokernel (kernel.ι f)]
    (htriv : ∀ {W : C} (g : W ⟶ X), g ≫ f = 0 → g = 0) (hnm : ¬ Mono f)
    (hk : Mono (Abelian.factorThruCoimage f)) : False := by
  apply hnm
  constructor
  intro W u v huv
  have h0 : kernel.ι f = 0 := htriv _ (kernel.condition (f := f))
  have hw : kernel.ι f ≫ 𝟙 X = 0 := by rw [h0, zero_comp]
  have hr : Abelian.coimage.π f ≫ cokernel.desc (kernel.ι f) (𝟙 X) hw = 𝟙 X :=
    cokernel.π_desc (f := kernel.ι f) _ _
  have h1 : (u ≫ Abelian.coimage.π f) ≫ Abelian.factorThruCoimage f =
      (v ≫ Abelian.coimage.π f) ≫ Abelian.factorThruCoimage f := by
    rw [Category.assoc, Category.assoc, Abelian.coimage.fac, huv]
  have h2 := (cancel_mono _).1 h1
  calc u = u ≫ Abelian.coimage.π f ≫ cokernel.desc (kernel.ι f) (𝟙 X) hw := by
        rw [hr, Category.comp_id]
    _ = v ≫ Abelian.coimage.π f ≫ cokernel.desc (kernel.ι f) (𝟙 X) hw := by
        rw [← Category.assoc, h2, Category.assoc]
    _ = v := by rw [hr, Category.comp_id]

/-- Pointed types: types under the one-point type. -/
abbrev PtTy : Type 1 := Under (PUnit.{1} : Type)

instance : WellPowered.{0} PtTy :=
  inferInstanceAs (WellPowered.{0} (StructuredArrow (PUnit.{1} : Type) (𝟭 Type)))

instance : HasColimits PtTy :=
  inferInstanceAs (HasColimitsOfSize.{0, 0} (Under (PUnit.{1} : Type)))

/-- The constant morphism onto the base point. -/
def zeroHom (X Y : PtTy) : X ⟶ Y :=
  Under.homMk (TypeCat.ofHom (fun _ => Y.hom PUnit.unit))
    (ConcreteCategory.hom_ext _ _ (fun p => by cases p; rfl))

instance zm : HasZeroMorphisms PtTy where
  zero X Y := ⟨zeroHom X Y⟩
  comp_zero _ _ := Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ (fun _ => rfl))
  zero_comp _ _ _ f := Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ (fun _ =>
    ConcreteCategory.congr_hom (Under.w f) PUnit.unit))

/-- The one-point pointed type. -/
def Z0 : PtTy := Under.mk (𝟙 (PUnit.{1} : Type))

theorem isZero_Z0 : IsZero Z0 where
  unique_to Y := ⟨{ default := zeroHom Z0 Y
                    uniq := fun g => Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _
                      (fun x => by
                        cases x
                        exact ConcreteCategory.congr_hom (Under.w g) PUnit.unit)) }⟩
  unique_from Y := ⟨{ default := Under.homMk (TypeCat.ofHom (fun _ => PUnit.unit))
                        (ConcreteCategory.hom_ext _ _ (fun p => by cases p; rfl))
                      uniq := fun g => Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _
                        (fun x => PUnit.ext _ _)) }⟩

instance : HasZeroObject PtTy := ⟨⟨Z0, isZero_Z0⟩⟩

/-- `{*, a, b}` with base point `none`. -/
def A : PtTy := Under.mk (TypeCat.ofHom (fun _ : PUnit.{1} => (none : Option Bool)))

/-- `{*, c}` with base point `none`. -/
def B : PtTy := Under.mk (TypeCat.ofHom (fun _ : PUnit.{1} => (none : Option Unit)))

/-- `a, b ↦ c`. -/
def fAB : A ⟶ B :=
  Under.homMk (TypeCat.ofHom (Option.map (fun _ => ()) : Option Bool → Option Unit))
    (ConcreteCategory.hom_ext _ _ (fun _ => rfl))

theorem triv {W : PtTy} (g : W ⟶ A) (hg : g ≫ fAB = 0) : g = 0 := by
  apply Under.UnderMorphism.ext
  apply ConcreteCategory.hom_ext
  intro x
  have h := ConcreteCategory.congr_hom (congrArg CommaMorphism.right hg) x
  change Option.map (fun (_ : Bool) => ()) (g.right x) = none at h
  change g.right x = none
  rcases hx : g.right x with _ | b
  · rfl
  · rw [hx] at h
    simp at h

/-- The maps `c ↦ a` and `c ↦ b`. -/
def u1 (t : Bool) : B ⟶ A :=
  Under.homMk (TypeCat.ofHom (Option.map (fun _ => t) : Option Unit → Option Bool))
    (ConcreteCategory.hom_ext _ _ (fun _ => rfl))

theorem not_mono : ¬ Mono fAB := by
  intro hm
  have h : u1 true ≫ fAB = u1 false ≫ fAB := by
    apply Under.UnderMorphism.ext
    apply ConcreteCategory.hom_ext
    intro x
    change Option.map (fun (_ : Bool) => ()) (Option.map (fun (_ : Unit) => true) x) =
      Option.map (fun (_ : Bool) => ()) (Option.map (fun (_ : Unit) => false) x)
    cases x <;> rfl
  have h2 := ConcreteCategory.congr_hom (congrArg CommaMorphism.right ((cancel_mono fAB).1 h))
    (some () : Option Unit)
  change (some true : Option Bool) = some false at h2
  simp at h2

end OMA.P_mo_142923

open OMA.P_mo_142923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  exact not_mono_k fAB (fun g hg => triv g hg) not_mono (h PtTy fAB)
