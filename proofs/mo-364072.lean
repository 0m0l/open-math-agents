import OMAStatements.S_mo_364072
import Mathlib
open CategoryTheory Limits
universe u
namespace OMA.S_mo_364072

noncomputable def Fsum {D : Type*} [Category D] [Preadditive D] [HasFiniteBiproducts D] (A : D) :
    SimplexCategory ⥤ D where
  obj n := ⨁ (fun _ : Fin (n.len + 1) => A)
  map {m n} f := biproduct.desc (fun i => biproduct.ι (fun _ : Fin (n.len + 1) => A) (f.toOrderHom i))
  map_id n := by
    apply biproduct.hom_ext'
    intro i
    simp
  map_comp f g := by
    apply biproduct.hom_ext'
    intro i
    simp

theorem not_essSurj {D : Type*} [Category D] [Preadditive D] [HasFiniteBiproducts D] (A : D)
    (h : 𝟙 A ≠ 0) : ¬ (Functor.const SimplexCategory : D ⥤ (SimplexCategory ⥤ D)).EssSurj := by
  intro hE
  let e := (Functor.const SimplexCategory : D ⥤ (SimplexCategory ⥤ D)).objObjPreimageIso (Fsum A)
  have nat : ∀ {m n : SimplexCategory} (f : m ⟶ n), (Fsum A).map f = e.inv.app m ≫ e.hom.app n := by
    intro m n f
    have := e.hom.naturality f
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
    rw [this, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have eq : (Fsum A).map (SimplexCategory.δ (0 : Fin 2)) = (Fsum A).map (SimplexCategory.δ (1 : Fin 2)) := by
    rw [nat, nat]
  have := congrArg (fun g => biproduct.ι (fun _ : Fin 1 => A) 0 ≫ g ≫
    biproduct.π (fun _ : Fin 2 => A) 1) eq
  simp [Fsum, biproduct.ι_π] at this
  exact h this

end OMA.S_mo_364072

open OMA.S_mo_364072 in
theorem OMA.solution : type_of% @OMA.S_mo_364072.main := by
  intro C _ J A T x y hxy
  refine @not_essSurj _ _ _ HasFiniteBiproducts.of_hasFiniteProducts A ?_
  intro h
  apply hxy
  have hx : x = 0 := by
    have := congrArg (fun f : A ⟶ A => (Sheaf.homEquiv f).app (Opposite.op T) x) h
    simp at this
    exact this
  have hy : y = 0 := by
    have := congrArg (fun f : A ⟶ A => (Sheaf.homEquiv f).app (Opposite.op T) y) h
    simp at this
    exact this
  rw [hx, hy]
