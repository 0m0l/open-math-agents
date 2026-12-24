import OMAStatements.S_mo_473687

-- Credit: @pankajarm

open OMA.S_mo_473687
open scoped TensorProduct

namespace OMA.P_mo_473687

variable {k H M N : Type} [CommRing k] [Ring H] [HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

noncomputable def onTensor
    (p : H →ₗ[k] (M →ₗ[k] M)) (q : H →ₗ[k] (N →ₗ[k] N)) :
    H ⊗[k] H →ₗ[k] (M ⊗[k] N →ₗ[k] M ⊗[k] N) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a b => TensorProduct.map (p a) (q b))
      (fun _ _ _ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.add_tmul])
      (fun _ _ _ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.smul_tmul'])
      (fun _ _ _ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_add])
      (fun _ _ _ => by
        apply TensorProduct.ext'
        intro m n
        simp [TensorProduct.tmul_smul]))

@[simp] theorem onTensor_tmul (p : H →ₗ[k] (M →ₗ[k] M)) (q : H →ₗ[k] (N →ₗ[k] N))
    (a b : H) (m : M) (n : N) :
    onTensor p q (a ⊗ₜ[k] b) (m ⊗ₜ[k] n) = p a m ⊗ₜ[k] q b n := by
  simp [onTensor, LinearMap.mk₂_apply]

variable [Module H M] [IsScalarTower k H M]

@[simp] theorem modRep_apply (a : H) (m : M) : modRep k H M a m = a • m := rfl

@[simp] theorem dualRep_apply (a : H) (f : M →ₗ[k] k) (m : M) :
    dualRep k H M a f m = f (HopfAlgebra.antipode k a • m) := rfl

@[simp] theorem eval_tmul (f : M →ₗ[k] k) (m : M) :
    evalMap k M (f ⊗ₜ[k] m) = f m := by
  simp [evalMap, LinearMap.mk₂_apply]

theorem tensor_mul [Module H N] [IsScalarTower k H N] (x y : H ⊗[k] H) :
    onTensor (modRep k H M) (modRep k H N) (x * y) =
      (onTensor (modRep k H M) (modRep k H N) x).comp
        (onTensor (modRep k H M) (modRep k H N) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, LinearMap.add_comp, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, LinearMap.comp_add, hy, hy']
    | tmul c d =>
      apply TensorProduct.ext'
      intro m n
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul]

theorem eval_aux (x : H ⊗[k] H) (f : M →ₗ[k] k) (m : M) :
    evalMap k M (onTensor (dualRep k H M) (modRep k H M) x (f ⊗ₜ[k] m)) =
      f (LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H x) • m) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_smul]
  | add x y hx hy => simp [add_smul, hx, hy]

end OMA.P_mo_473687

open OMA.P_mo_473687

theorem OMA.solution : type_of% @OMA.S_mo_473687.main := by
  intro k H _ _ _ M N _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨by simp, fun a b => by simp⟩, ⟨?_, ?_⟩, ?_⟩
  · change onTensor (modRep k H M) (modRep k H N) (Coalgebra.comul (1 : H)) = _
    apply TensorProduct.ext'
    intro m n
    simp [Algebra.TensorProduct.one_def]
  · intro a b
    change onTensor (modRep k H M) (modRep k H N) (Coalgebra.comul (a * b)) =
      (onTensor (modRep k H M) (modRep k H N) (Coalgebra.comul a)).comp
        (onTensor (modRep k H M) (modRep k H N) (Coalgebra.comul b))
    rw [Bialgebra.comul_mul, tensor_mul]
  · ext f m
    simp
  · intro a b
    ext f m
    simp [HopfAlgebra.antipode_mul_antidistrib, mul_smul]
  · intro h t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f m =>
      change evalMap k M (onTensor (dualRep k H M) (modRep k H M)
        (Coalgebra.comul h) (f ⊗ₜ[k] m)) = _
      rw [eval_aux, HopfAlgebra.mul_antipode_rTensor_comul_apply, algebraMap_smul]
      simp
    | add x y hx hy => simp [mul_add, hx, hy]
