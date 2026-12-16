import OMAStatements.S_mo_470315
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

private noncomputable def actAlgEquiv {G k M : Type} [Group G] [CommRing k] [AddCommGroup M]
    [DistribMulAction G M] (g : G) :
    AddMonoidAlgebra k M ≃ₐ[k] AddMonoidAlgebra k M :=
  AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)

private lemma actAlgEquiv_single {G k M : Type} [Group G] [CommRing k] [AddCommGroup M]
    [DistribMulAction G M] (g : G) (m : M) (r : k) :
    actAlgEquiv (k := k) g (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (g • m) r := by
  simp [actAlgEquiv, AddMonoidAlgebra.domCongr_single]

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  refine ⟨{
    toFun := actAlgEquiv (k := k)
    map_one' := by
      apply AlgEquiv.coe_toAlgHom_injective
      apply AddMonoidAlgebra.algHom_ext
      · intro r; simp [actAlgEquiv_single]
      · ext
    map_mul' := fun g h => by
      apply AlgEquiv.coe_toAlgHom_injective
      apply AddMonoidAlgebra.algHom_ext
      · intro r; simp [actAlgEquiv_single, mul_smul]
      · ext
  }, fun g m r => actAlgEquiv_single g m r⟩
