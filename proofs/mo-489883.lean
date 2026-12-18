import OMAStatements.S_mo_489883
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_489883.main := by
  intro C _ _ ι M _ _ P S
  have hP : ∀ a : P ⟶ P, Pi.lift (fun j => a ≫ Pi.π (fun _ : ι => M) j) = a :=
    fun a => Pi.hom_ext _ _ (fun j => by simp)
  have hS : ∀ b : S ⟶ S, Sigma.desc (fun j => Sigma.ι (fun _ : ι => M) j ≫ b) = b :=
    fun b => Sigma.hom_ext _ _ (fun j => by simp)
  refine ⟨{ toFun := fun a i => a ≫ Pi.π (fun _ : ι => M) i
            invFun := fun f => Pi.lift f
            left_inv := fun a => hP a
            right_inv := fun f => by funext i; simp
            map_add' := fun a b => by funext i; simp [Preadditive.add_comp] },
          { toFun := fun a i => Sigma.ι (fun _ : ι => M) i ≫ a
            invFun := fun f => Sigma.desc f
            left_inv := fun a => hS a
            right_inv := fun f => by funext i; simp
            map_add' := fun a b => by funext i; simp [Preadditive.comp_add] },
          fun a i => rfl, fun a i => rfl, fun a b i => ?_, fun a b i => ?_⟩
  · simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hP, Category.assoc]
  · simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hS, Category.assoc]
