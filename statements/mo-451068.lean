import Mathlib

/-! Source: https://mathoverflow.net/questions/451068 -/

open CategoryTheory

namespace OMA.S_mo_451068

variable {C : Type} [Category C] (F : C ⥤ ModuleCat ℂ)

abbrev Components := ∀ X : C, Module.End ℂ (F.obj X)

/-- The algebra of natural endomorphisms, written in coordinates. -/
def natural : Subalgebra ℂ (Components F) where
  carrier := {a | ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : F.obj X),
    a Y ((F.map f).hom x) = (F.map f).hom (a X x)}
  algebraMap_mem' r := by
    intro X Y f x
    change r • (F.map f).hom x = (F.map f).hom (r • x)
    simp
  add_mem' {a b} ha hb := by
    intro X Y f x
    change a Y ((F.map f).hom x) + b Y ((F.map f).hom x) =
      (F.map f).hom (a X x + b X x)
    rw [ha, hb, map_add]
  mul_mem' {a b} ha hb := by
    intro X Y f x
    change a Y (b Y ((F.map f).hom x)) = (F.map f).hom (a X (b X x))
    rw [hb, ha]

/-- Evaluation at any finite list of distinct objects. -/
def evaluate (s : Finset C) : Components F →ₐ[ℂ] (∀ X : s, Module.End ℂ (F.obj X)) where
  toFun a X := a X
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Use the image of evaluation, so every component is finite dimensional
and the transitions are restrictions along inclusions. -/
def image (s : Finset C) := (natural F).map (evaluate F s)

def limit : Subalgebra ℂ (∀ s : Finset C, image F s) where
  carrier := {b | ∀ (s t : Finset C) (h : t ⊆ s) (X : t),
    (b s).val ⟨X.val, h X.property⟩ = (b t).val X}
  algebraMap_mem' _ := fun _ _ _ _ => rfl
  add_mem' {a b} ha hb := by
    intro s t h X
    change (a s).val ⟨X.val, h X.property⟩ + (b s).val ⟨X.val, h X.property⟩ =
      (a t).val X + (b t).val X
    rw [ha, hb]
  mul_mem' {a b} ha hb := by
    intro s t h X
    change (a s).val ⟨X.val, h X.property⟩ * (b s).val ⟨X.val, h X.property⟩ =
      (a t).val X * (b t).val X
    rw [ha, hb]

/-- The natural-endomorphism algebra is the inverse limit of its finite
evaluation images, with the original evaluation maps as projections. -/
theorem main : ∀ (C : Type) [Category C] (F : C ⥤ ModuleCat ℂ),
    (∀ X : C, FiniteDimensional ℂ (F.obj X)) →
    (∀ s : Finset C, FiniteDimensional ℂ (image F s)) ∧
    ∃ e : natural F ≃ₐ[ℂ] limit F, ∀ a (s : Finset C) (X : s), ((e a).val s).val X = a.val X := by sorry

end OMA.S_mo_451068
