import OMAStatements.S_mo_337506
import Mathlib

-- Problem: mo-337506
-- Upstream: https://mathoverflow.net/questions/337506
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_337506

namespace OMA.Aux_mo_337506

noncomputable def loops (X : Type*) [TopologicalSpace X] :
    HomotopyClasses X FredholmLoops ≃ HomotopyClasses (X × Circle) Fredholm where
  toFun := Quot.lift (fun f : C(X, FredholmLoops) => homotopyClass f.uncurry) (by
    rintro f g ⟨H⟩
    apply Quot.sound
    exact ⟨{
      toFun := fun p => H.toContinuousMap.uncurry ((p.1, p.2.1), p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => congrArg (fun l : FredholmLoops => l p.2) (H.map_zero_left p.1)
      map_one_left := fun p => congrArg (fun l : FredholmLoops => l p.2) (H.map_one_left p.1)
    }⟩)
  invFun := Quot.lift (fun f : C(X × Circle, Fredholm) => homotopyClass f.curry) (by
    rintro f g ⟨H⟩
    apply Quot.sound
    let F : C((unitInterval × X) × Circle, Fredholm) :=
      ⟨fun p => H (p.1.1, (p.1.2, p.2)), by fun_prop⟩
    exact ⟨{
      toContinuousMap := F.curry
      map_zero_left := fun x => ContinuousMap.ext fun z => H.map_zero_left (x, z)
      map_one_left := fun x => ContinuousMap.ext fun z => H.map_one_left (x, z)
    }⟩)
  left_inv := by rintro ⟨f⟩; rfl
  right_inv := by rintro ⟨f⟩; rfl

end OMA.Aux_mo_337506

theorem OMA.solution : type_of% @OMA.S_mo_337506.main := by
  intro aj X _ _ _
  unfold FredholmLoopClasses KOne
  refine ⟨Equiv.subtypeEquiv ((OMA.Aux_mo_337506.loops X).trans (aj.index (X × Circle))) ?_, ?_⟩
  · rintro ⟨f⟩
    rw [Equiv.trans_apply, aj.index_pullback, ← aj.index_identity X, (aj.index X).injective.eq_iff]
    rfl
  · intros
    rfl
