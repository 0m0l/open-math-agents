import OMAStatements.S_mo_459416
import Mathlib

universe uu vv

open CategoryTheory

def derSub459416 {A : Type uu} [CommRing A] {R : Type vv} [CommMonoid R] (α : R →* A)
    (U : ModuleCat.{uu} A) : Submodule A (A → U) where
  carrier := {D | OMA.S_mo_459416.IsAlphaDer α D}
  add_mem' := by
    rintro D E ⟨hD1, hD2⟩ ⟨hE1, hE2⟩
    refine ⟨fun r => by simp [hD1, hE1], fun a b => ?_⟩
    simp only [Pi.add_apply, hD2, hE2, smul_add]
    abel
  zero_mem' := ⟨fun r => rfl, fun a b => by simp⟩
  smul_mem' := by
    rintro c D ⟨h1, h2⟩
    refine ⟨fun r => by simp [h1], fun a b => ?_⟩
    simp only [Pi.smul_apply, h2, smul_add]
    rw [smul_comm c a, smul_comm c b]

def mapLin459416 {A : Type uu} [CommRing A] {R : Type vv} [CommMonoid R] (α : R →* A)
    {U V : ModuleCat.{uu} A} (f : U ⟶ V) : derSub459416 α U →ₗ[A] derSub459416 α V :=
  LinearMap.codRestrict (derSub459416 α V)
    ((LinearMap.compLeft f.hom A) ∘ₗ (derSub459416 α U).subtype) (by
      rintro ⟨D, h1, h2⟩
      refine ⟨fun r => ?_, fun a b => ?_⟩
      · show f.hom (D (α r)) = 0
        rw [h1 r, map_zero]
      · show f.hom (D (a * b)) = a • f.hom (D b) + b • f.hom (D a)
        rw [h2 a b, map_add, map_smul, map_smul])

def F459416 {A : Type uu} [CommRing A] {R : Type vv} [CommMonoid R] (α : R →* A) :
    ModuleCat.{uu} A ⥤ ModuleCat.{uu} A where
  obj U := ModuleCat.of A (derSub459416 α U)
  map f := ModuleCat.ofHom (mapLin459416 α f)
  map_id U := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_459416.main := by
  intro A _ R _ α
  refine ⟨F459416 α, fun U => (derSub459416 α U).subtype, fun U => Subtype.val_injective,
    fun U => ?_, fun U V f x => rfl⟩
  ext D
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro h
    exact ⟨⟨D, h⟩, rfl⟩
