import OMAStatements.S_mo_385059
import Mathlib

-- Problem: mo-385059
-- Upstream: https://mathoverflow.net/questions/385059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


open OMA.S_mo_385059

theorem OMA.solution : type_of% @OMA.S_mo_385059.main := by
  have split_inj (k G : Type) [CommRing k] [Group G] (A B : Rep k G)
      (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) (n : ℕ) :
      Function.Injective ((groupCohomology.functor k G n).map i).hom := by
    let F := groupCohomology.functor k G n
    have e : F.map i ≫ F.map r = 𝟙 (F.obj A) := by
      rw [← F.map_comp, h, F.map_id]
    have left : Function.LeftInverse (F.map r).hom (F.map i).hom := by
      intro x
      exact congrArg (fun f : F.obj A ⟶ F.obj A => f.hom x) e
    exact left.injective
  refine ⟨split_inj, ?_⟩
  intro k G C _ _ _ A x₀ hx n
  let r : funRep (C := C) A ⟶ A := Rep.ofHom
    ({ toFun := fun (f : C → A.V) => f x₀
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       isIntertwining' := fun g => by
         ext f
         change A.ρ g (f (g⁻¹ • x₀)) = A.ρ g (f x₀)
         rw [hx] } : Representation.IntertwiningMap (funRep (C := C) A).ρ A.ρ)
  exact split_inj k G A _ (constHom (C := C) A) r (by rfl) n
