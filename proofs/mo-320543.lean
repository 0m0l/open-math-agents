import OMAStatements.S_mo_320543
import Mathlib

open CategoryTheory Limits ModuleCat Algebra.TensorProduct

namespace OMA.S_mo_320543_disproof

universe u

theorem modCat_isZero {R : Type u} [Ring R] [Subsingleton R] (M : ModuleCat.{u} R) : IsZero M := by
  have : Subsingleton M := by
    constructor
    intro a b
    have h1 : ∀ m : M, m = 0 := by
      intro m
      calc m = (1 : R) • m := (one_smul R m).symm
        _ = (0 : R) • m := by rw [Subsingleton.elim (1 : R) 0]
        _ = 0 := zero_smul R m
    rw [h1 a, h1 b]
  exact ModuleCat.isZero_of_subsingleton M

end OMA.S_mo_320543_disproof

open OMA.S_mo_320543_disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320543.main) := by
  intro h
  obtain ⟨W, hW, -⟩ := h (ULift.{u_1} ℚ) PUnit.{u_1 + 1}
    (by
      intro B C _ _ ⟨e⟩
      left
      constructor
      intro a b
      have h2 : ((a, (0 : C)) : B × C) = (b, 0) := e.symm.injective (Subsingleton.elim _ _)
      exact congrArg Prod.fst h2)
    (by
      refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ⟨IsZero.iso (modCat_isZero _) (modCat_isZero _)⟩⟩)
  haveI : Subsingleton (TensorProduct (ULift.{u_1} ℚ) PUnit.{u_1 + 1} (MulOpposite PUnit.{u_1 + 1})) := by
    apply subsingleton_of_zero_eq_one
    rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : PUnit.{u_1 + 1}) 0, TensorProduct.zero_tmul]
  exact hW.1 (modCat_isZero W)
