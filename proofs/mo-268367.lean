import OMAStatements.S_mo_268367
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X268367

open OMA.S_mo_268367

variable {C : Type} [SmallCategory C] (T : Monad C) (T_hat : Monad (Cᵒᵖ ⥤ Type))
      (e : T.toFunctor ⋙ yoneda ≅ yoneda ⋙ T_hat.toFunctor)

theorem eta_inv
    (hη : ∀ A : C, yoneda.map (T.η.app A) ≫ e.hom.app A = T_hat.η.app (yoneda.obj A)) (A : C) :
    T_hat.η.app (yoneda.obj A) ≫ e.inv.app A = yoneda.map (T.η.app A) := by
  rw [← hη A, Category.assoc, Iso.hom_inv_id_app]; exact Category.comp_id _

theorem mu_inv
    (hμ : ∀ A : C, yoneda.map (T.μ.app A) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A)) (A : C) :
    T_hat.μ.app (yoneda.obj A) ≫ e.inv.app A =
      T_hat.map (e.inv.app A) ≫ e.inv.app (T.obj A) ≫ yoneda.map (T.μ.app A) := by
  have h := hμ A
  rw [← cancel_epi (T_hat.map (e.hom.app A))]
  rw [← cancel_epi (e.hom.app (T.obj A))]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (e.hom.app (T.obj A)), ← h]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  rw [← Category.assoc (T_hat.map (e.hom.app A)), ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

theorem inv_nat (A B : C) (a : A ⟶ B) :
    T_hat.map (yoneda.map a) ≫ e.inv.app B = e.inv.app A ≫ yoneda.map (T.map a) := by
  have := e.inv.naturality a
  simpa using this

theorem hom_nat (A B : C) (a : A ⟶ B) :
    yoneda.map (T.map a) ≫ e.hom.app B = e.hom.app A ≫ T_hat.map (yoneda.map a) := by
  have := e.hom.naturality a
  simpa using this

theorem part_a
    (hη : ∀ A : C, yoneda.map (T.η.app A) ≫ e.hom.app A = T_hat.η.app (yoneda.obj A))
    (hμ : ∀ A : C, yoneda.map (T.μ.app A) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A)) (A : C)
    (a : AlgStruct T A) :
    T_hat.η.app (yoneda.obj A) ≫ (e.inv.app A ≫ yoneda.map a.1) = 𝟙 (yoneda.obj A) ∧
          T_hat.μ.app (yoneda.obj A) ≫ (e.inv.app A ≫ yoneda.map a.1) =
            T_hat.map (e.inv.app A ≫ yoneda.map a.1) ≫ (e.inv.app A ≫ yoneda.map a.1) := by
  have ha1 := a.2.1
  have ha2 := a.2.2
  constructor
  · rw [← Category.assoc, eta_inv T T_hat e hη A, ← Functor.map_comp, ha1]
    exact yoneda.map_id A
  · rw [← Category.assoc, mu_inv T T_hat e hμ A, Category.assoc, Category.assoc,
      ← Functor.map_comp, ha2, Functor.map_comp, ← Category.assoc (e.inv.app (T.obj A)),
      ← inv_nat T T_hat e, Functor.map_comp]
    simp only [Category.assoc]

theorem part_b
    (hη : ∀ A : C, yoneda.map (T.η.app A) ≫ e.hom.app A = T_hat.η.app (yoneda.obj A))
    (hμ : ∀ A : C, yoneda.map (T.μ.app A) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A)) (A : C)
    (α : PresheafAlgStruct T_hat (yoneda.obj A)) :
    ∃! a : AlgStruct T A, α.1 = e.inv.app A ≫ yoneda.map a.1 := by
  obtain ⟨α, hα1, hα2⟩ := α
  let a : T.obj A ⟶ A := Yoneda.fullyFaithful.preimage (e.hom.app A ≫ α)
  have hya : yoneda.map a = e.hom.app A ≫ α := Yoneda.fullyFaithful.map_preimage _
  have l1 : T.η.app A ≫ a = 𝟙 A := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hya, ← Category.assoc, hη, hα1]; exact (yoneda.map_id A).symm
  have l2 : T.μ.app A ≫ a = T.map a ≫ a := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hya, ← Category.assoc, hμ,
      ← Category.assoc (yoneda.map (T.map a)), hom_nat T T_hat e, hya]
    simp only [Category.assoc, Functor.map_comp, hα2]
  refine ⟨⟨a, l1, l2⟩, ?_, ?_⟩
  · show α = e.inv.app A ≫ yoneda.map a
    rw [hya, ← Category.assoc, Iso.inv_hom_id_app]
    exact (Category.id_comp _).symm
  · rintro ⟨b, hb1, hb2⟩ hb
    apply Subtype.ext
    apply yoneda.map_injective
    show yoneda.map b = yoneda.map a
    have hb' : α = e.inv.app A ≫ yoneda.map b := hb
    rw [hya, hb']
    simp

end OMA.X268367

theorem OMA.solution : type_of% @OMA.S_mo_268367.main :=
  fun T T_hat e hη hμ A => ⟨OMA.X268367.part_a T T_hat e hη hμ A,
    OMA.X268367.part_b T T_hat e hη hμ A⟩
