import OMAStatements.S_mo_233845
import Mathlib.LinearAlgebra.StdBasis

open OMA.S_mo_233845

theorem OMA.solution : type_of% @OMA.S_mo_233845.main := by
  intro A T _ _ _
  let R := (Module.End A T)ᵐᵒᵖ
  constructor
  · letI : Module R (T →ₗ[A] T) := homModule A T T
    let e : (T →ₗ[A] T) ≃ₗ[R] R :=
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨⟨e⟩, Module.Projective.of_equiv' e.symm⟩
  · intro m X _ _ i p h
    letI : Module R (T →ₗ[A] X) := homModule A T X
    let s : (T →ₗ[A] X) →ₗ[R] (Fin m → R) :=
      { toFun := fun f k => MulOpposite.op ((LinearMap.proj k).comp (i.comp f))
        map_add' := by
          intro f g
          funext k
          apply MulOpposite.unop_injective
          apply LinearMap.ext
          intro x
          change i (f x + g x) k = i (f x) k + i (g x) k
          rw [map_add]
          rfl
        map_smul' := fun _ _ => rfl }
    let r : (Fin m → R) →ₗ[R] (T →ₗ[A] X) :=
      { toFun := fun g => p.comp (LinearMap.pi fun k => MulOpposite.unop (g k))
        map_add' := by
          intro f g
          apply LinearMap.ext
          intro x
          change p ((fun k => MulOpposite.unop (f k) x) +
            (fun k => MulOpposite.unop (g k) x)) =
            p (fun k => MulOpposite.unop (f k) x) +
            p (fun k => MulOpposite.unop (g k) x)
          exact map_add p _ _
        map_smul' := fun _ _ => rfl }
    have split : r.comp s = LinearMap.id := by
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro x
      change p (i (f x)) = f x
      exact LinearMap.congr_fun h (f x)
    refine ⟨Module.Finite.of_surjective r ?_, Module.Projective.of_split s r split⟩
    exact fun f => ⟨s f, LinearMap.congr_fun split f⟩
