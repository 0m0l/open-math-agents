import Mathlib

namespace OMA.S_mo_187495

open scoped TensorProduct

instance instProdLieRingModule (L M N : Type*) [LieRing L] [AddCommGroup M] [AddCommGroup N]
    [LieRingModule L M] [LieRingModule L N] : LieRingModule L (M × N) where
  bracket x p := (⁅x, p.1⁆, ⁅x, p.2⁆)
  add_lie _ _ _ := Prod.ext (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := Prod.ext (lie_add _ _ _) (lie_add _ _ _)
  leibniz_lie _ _ _ := Prod.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _)

instance instProdLieModule (R L M N : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [LieRingModule L M] [LieRingModule L N] [LieModule R L M] [LieModule R L N] :
    LieModule R L (M × N) where
  smul_lie _ _ _ := Prod.ext (smul_lie _ _ _) (smul_lie _ _ _)
  lie_smul _ _ _ := Prod.ext (lie_smul _ _ _) (lie_smul _ _ _)

noncomputable def skewSubmodule (k g V : Type*) [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V] :
    LieSubmodule k g ((g × V) ⊗[k] (g × V)) :=
  let inl : g →ₗ⁅k,g⁆ g × V :=
    { LinearMap.inl k g V with map_lie' := fun {x y} => Prod.ext rfl (lie_zero x).symm }
  let inr : V →ₗ⁅k,g⁆ g × V :=
    { LinearMap.inr k g V with map_lie' := fun {x y} => Prod.ext (lie_zero x).symm rfl }
  let skew : LieSubmodule k g ((g × V) ⊗[k] (g × V)) :=
    { LinearMap.ker ((TensorProduct.comm k (g × V) (g × V) : _ →ₗ[k] _) + LinearMap.id) with
      lie_mem := fun {a x} hx => by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, LinearMap.mem_ker, LinearMap.add_apply,
          LinearMap.id_apply, LinearEquiv.coe_coe] at hx ⊢
        have hcomm : ∀ y : (g × V) ⊗[k] (g × V),
            TensorProduct.comm k (g × V) (g × V) ⁅a, y⁆ =
              ⁅a, TensorProduct.comm k (g × V) (g × V) y⁆ := by
          intro y
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul u v => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
          | add u v hu hv => simp [lie_add, hu, hv]
        rw [hcomm, add_eq_zero_iff_eq_neg.mp hx, lie_neg, neg_add_cancel] }
  ((TensorProduct.LieModule.map inl inr).range ⊔
    (TensorProduct.LieModule.map inr inl).range) ⊓ skew

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (g : Type) (_ : LieRing g) (_ : LieAlgebra k g)
      (_ : Module.Finite k g) (_ : LieAlgebra.IsSimple k g)
      (V : Type) (_ : AddCommGroup V) (_ : Module k V)
      (_ : LieRingModule g V) (_ : LieModule k g V)
      (_ : Module.Finite k V) (_ : LieModule.IsIrreducible k g V),
      ∃ M : LieSubmodule k g (skewSubmodule k g V), Module.finrank k M = 1 := by
  sorry

end OMA.S_mo_187495
