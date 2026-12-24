import OMAStatements.S_mo_470315
import Mathlib.Algebra.GroupWithZero.Action.Basic

open AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  let F : G → (AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M) :=
    fun g => domCongr k k (DistribMulAction.toAddEquiv M g)
  have hs (g : G) (m : M) (r : k) :
      F g (single m r) = single (g • m) r := by
    exact mapDomainRingEquiv_single (DistribMulAction.toAddEquiv M g) r m
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_ }, hs⟩
  · apply AlgEquiv.ext
    intro x
    change F 1 x = x
    induction x using AddMonoidAlgebra.induction_linear <;>
      simp_all only [map_zero, map_add, one_smul]
  · intro g h
    apply AlgEquiv.ext
    intro x
    change F (g * h) x = F g (F h x)
    induction x using AddMonoidAlgebra.induction_linear <;>
      simp_all only [map_zero, map_add, mul_smul]
