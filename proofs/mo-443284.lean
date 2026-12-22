import OMAStatements.S_mo_443284
import Mathlib

-- Problem: mo-443284
-- Upstream: https://mathoverflow.net/questions/443284
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A B _ _ _ _ _ _ _
  refine ⟨{
    toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
    map_one' := Algebra.TensorProduct.congr_refl
    map_mul' := fun p q => Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2
  }, ?_, fun _ _ => rfl⟩
  intro p q h
  change Algebra.TensorProduct.congr p.1 p.2 = Algebra.TensorProduct.congr q.1 q.2 at h
  apply Prod.ext
  · apply AlgEquiv.ext
    intro x
    apply Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k B).injective
    simpa using DFunLike.congr_fun h (TensorProduct.tmul k x (1 : B))
  · apply AlgEquiv.ext
    intro y
    apply Algebra.TensorProduct.includeRight_injective (algebraMap k A).injective
    simpa using DFunLike.congr_fun h (TensorProduct.tmul k (1 : A) y)
