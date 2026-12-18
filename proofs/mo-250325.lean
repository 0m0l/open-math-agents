import OMAStatements.S_mo_250325
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe w

structure OMA.K where
  b : Bool

instance OMA.cK : Category.{w} OMA.K where
  Hom _ _ := PUnit.{w+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def OMA.coneAny {J : Type} [Category J] (F : J ⥤ OMA.K) (x : OMA.K) : Cone F where
  pt := x
  π := { app := fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }

def OMA.coneAnyLimit {J : Type} [Category J] (F : J ⥤ OMA.K) (x : OMA.K) :
    IsLimit (OMA.coneAny F x) where
  lift _ := PUnit.unit
  fac _ _ := rfl
  uniq _ _ _ := rfl

instance OMA.hfpK : HasFiniteProducts OMA.K :=
  ⟨fun _ => ⟨fun F => ⟨⟨⟨OMA.coneAny F ⟨true⟩, OMA.coneAnyLimit F ⟨true⟩⟩⟩⟩⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250325.main) := by
  intro h
  obtain ⟨M, -, hM⟩ := h OMA.K (fun _ _ => ⟨true⟩) (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun X Y => ⟨{ lift := fun _ => PUnit.unit, fac := fun _ _ => rfl, uniq := fun _ _ _ => rfl }⟩)
  have e := Discrete.eq_of_hom
    (@MonoidalCategoryStruct.leftUnitor (Discrete OMA.K) _ M.toMonoidalCategoryStruct
      (Discrete.mk ⟨false⟩)).hom
  have e2 := hM (@MonoidalCategoryStruct.tensorUnit (Discrete OMA.K) _ M.toMonoidalCategoryStruct).as ⟨false⟩
  rw [show (@MonoidalCategoryStruct.tensorUnit (Discrete OMA.K) _ M.toMonoidalCategoryStruct)
    = Discrete.mk (@MonoidalCategoryStruct.tensorUnit (Discrete OMA.K) _ M.toMonoidalCategoryStruct).as
    from rfl, e2] at e
  cases e
