import OMAStatements.S_mo_200752

open OMA.S_mo_200752
open TensorProduct in
theorem OMA.aux_E (K U : Type) [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (ι : Type) [Fintype ι] (b : Module.Basis ι K U) :
    ∑ i, b i ⊗ₜ[K] b.coord i = coevaluation K U 1 := by
  classical
  rw [coevaluation_apply_one]
  apply (TensorProduct.comm K U (Module.Dual K U)).injective
  apply (dualTensorHomEquiv K U U).injective
  ext v
  simp [map_sum, Module.Basis.sum_repr]
  simpa using ((Module.Basis.ofVectorSpace K U).sum_repr v).symm

open TensorProduct in
theorem OMA.aux_w (K Y U : Type) [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    (w : Y ⊗[K] U) (φ : Module.Dual K U) :
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (w ⊗ₜ[K] φ))) =
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp [contractRight_apply]
  | add a c ha hc => simp [add_tmul, ha, hc]

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [← OMA.aux_E K U ι b]
  simp only [TensorProduct.tmul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  have := OMA.aux_w K Y U (f (x ⊗ₜ[K] b i)) (b.coord i)
  simpa using this
