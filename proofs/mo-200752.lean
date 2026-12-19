import OMAStatements.S_mo_200752
import Mathlib

namespace OMA.H2_mo_200752
open TensorProduct

lemma coev_basis {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : Module.Basis ι K U) (c : Module.Basis κ K U) :
    ∑ i, b i ⊗ₜ[K] b.coord i = ∑ j, c j ⊗ₜ[K] c.coord j := by
  have h1 : ∀ i, b i ⊗ₜ[K] b.coord i = ∑ j, c j ⊗ₜ[K] (c.coord j (b i) • b.coord i) := by
    intro i
    conv_lhs => rw [← c.sum_repr (b i)]
    rw [TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.smul_tmul]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← TensorProduct.tmul_sum, b.sum_dual_apply_smul_coord]

lemma contract {K Y U : Type} [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    (t : Y ⊗[K] U) (φ : Module.Dual K U) :
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (t ⊗ₜ[K] φ))) =
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp [contractRight_apply]
  | add t1 t2 h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, map_add, h1, h2, map_add, map_add]

end OMA.H2_mo_200752

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [coevaluation_apply_one]
  simp only
  rw [OMA.H2_mo_200752.coev_basis (Module.Basis.ofVectorSpace K U) b]
  rw [TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact OMA.H2_mo_200752.contract _ _
