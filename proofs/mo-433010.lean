import OMAStatements.S_mo_433010
import Mathlib

/-!
The range is the set of additive and multiplicative maps, an intersection of closed equalizer sets
(the target ZMod 2 is discrete), hence closed, and compact inside the compact space A → ZMod 2.
In ZMod 2, x = 0 ↔ y = 0 forces x = y, so a homomorphism is determined by its kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _
  dsimp only
  have hS : Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2)) =
      {f : A → ZMod 2 | ∀ a, ∀ b, f (a + b) = f a + f b} ∩
        {f : A → ZMod 2 | ∀ a, ∀ b, f (a * b) = f a * f b} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun a b => map_add g a b, fun a b => map_mul g a b⟩
    · rintro ⟨ha, hm⟩
      have h0 : f 0 = 0 := by simpa using ha 0 0
      exact ⟨{ toFun := f, map_mul' := hm, map_zero' := h0, map_add' := ha }, rfl⟩
  have hcl : IsClosed (Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))) := by
    rw [hS, Set.ofPred_forall, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun a => ?_) (isClosed_iInter fun a => ?_)
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun b => ?_
      have hc : Continuous fun x : A → ZMod 2 => (x (a + b), x a, x b) := by fun_prop
      exact ((isClosed_discrete {p : ZMod 2 × ZMod 2 × ZMod 2 | p.1 = p.2.1 + p.2.2}).preimage hc :)
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun b => ?_
      have hc : Continuous fun x : A → ZMod 2 => (x (a * b), x a, x b) := by fun_prop
      exact ((isClosed_discrete {p : ZMod 2 × ZMod 2 × ZMod 2 | p.1 = p.2.1 * p.2.2}).preimage hc :)
  have key : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  refine ⟨hcl, hcl.isCompact, fun f g h => ?_⟩
  ext a
  exact key _ _ (Set.ext_iff.1 h a)
