import OMAStatements.S_mo_486692

open OMA.S_mo_486692 Coalgebra TensorProduct WithConv
open scoped TensorProduct

namespace OMA.Mo486692Proof

section Coefficients
variable {k H D : Type*} [Field k] [AddCommGroup H] [Module k H]
  [Module.Finite k H] [CommRing D] [Algebra k D]

private lemma coeffEquiv_tmul (x : D) (r : Coord k H) (h : H) :
    (coeffEquiv (x ⊗ₜ[k] r)) h = r h • x := rfl

private lemma coeff_alphaSharp (f : H ⊗[k] D →ₗ[k] D) (x : D) (h : H) :
    coeff (alphaSharp f) x h = f (h ⊗ₜ[k] x) := by
  simp only [coeff, alphaSharp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.flip_apply, TensorProduct.curry_apply]

variable [Coalgebra k H]

private lemma coeffEquiv_mul_tmul (x y : D) (r s : Coord k H) :
    toConv (coeffEquiv ((x ⊗ₜ[k] r) * (y ⊗ₜ[k] s))) =
      toConv (coeffEquiv (x ⊗ₜ[k] r)) * toConv (coeffEquiv (y ⊗ₜ[k] s)) := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro h
  change coeffEquiv ((x ⊗ₜ[k] r) * (y ⊗ₜ[k] s)) h =
    LinearMap.mul' k D
      (TensorProduct.map (coeffEquiv (x ⊗ₜ[k] r)) (coeffEquiv (y ⊗ₜ[k] s)) (comul h))
  rw [Algebra.TensorProduct.tmul_mul_tmul, coeffEquiv_tmul, LinearMap.convMul_apply]
  generalize (comul (R := k) h) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [coeffEquiv_tmul]
    rw [mul_smul, smul_comm]
  | add t u ht hu =>
    simp only [map_add, add_smul]
    rw [ht, hu]

private lemma coeffEquiv_mul (u v : D ⊗[k] Coord k H) :
    toConv (coeffEquiv (u * v)) =
      toConv (coeffEquiv u) * toConv (coeffEquiv v) := by
  have hproduct (x y : D ⊗[k] Coord k H) :
      x * y = Algebra.TensorProduct.mul x y := rfl
  induction u using TensorProduct.induction_on with
  | zero =>
    simp only [hproduct, map_zero, LinearMap.zero_apply, toConv_zero, zero_mul]
  | tmul x r =>
    induction v using TensorProduct.induction_on with
    | zero =>
      simp only [hproduct, map_zero, toConv_zero, mul_zero]
    | tmul y s => exact coeffEquiv_mul_tmul x y r s
    | add v w hv hw =>
      rw [hproduct, map_add, map_add, toConv_add, ← hproduct, ← hproduct, hv, hw]
      simp only [map_add, toConv_add, mul_add]
  | add u w hu hw =>
    rw [hproduct, map_add, LinearMap.add_apply, map_add, toConv_add,
      ← hproduct, ← hproduct, hu, hw]
    simp only [map_add, toConv_add, add_mul]

private lemma coeffEquiv_one :
    toConv (coeffEquiv (1 : D ⊗[k] Coord k H)) = 1 := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro h
  change coeffEquiv ((1 : D) ⊗ₜ[k] (1 : Coord k H)) h = (1 : WithConv (H →ₗ[k] D)) h
  simp [coeffEquiv_tmul, Algebra.algebraMap_eq_smul_one]

end Coefficients

end OMA.Mo486692Proof

open OMA.Mo486692Proof

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_486692.main := by
  intro k H D _ _ _ _ _ _ _ _ f hf
  let b := alphaSharp f.toLinearMap
  have heval (x : D) (h : H) : coeff b x h = f (h ⊗ₜ[k] x) :=
    coeff_alphaSharp f.toLinearMap x h
  have h₁ : b 1 = 1 := by
    apply coeffEquiv.injective
    apply WithConv.toConv_injective
    rw [coeffEquiv_one]
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro h
    change coeff b 1 h = (1 : WithConv (H →ₗ[k] D)) h
    rw [heval, hf.preserves_one]
    simp [Algebra.algebraMap_eq_smul_one]
  have hmul (x y : D) : b (x * y) = b x * b y := by
    apply coeffEquiv.injective
    apply WithConv.toConv_injective
    rw [coeffEquiv_mul]
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro h
    change coeff b (x * y) h =
      LinearMap.mul' k D (TensorProduct.map (coeff b x) (coeff b y) (comul h))
    rw [heval, hf.preserves_mul]
    have hc (z : D) : coeff b z = (TensorProduct.curry f.toLinearMap).flip z :=
      LinearMap.ext (heval z)
    rw [hc x, hc y]
  refine ⟨AlgHom.ofLinearMap b h₁ hmul, rfl, ?_⟩
  change IsRightModule (AlgHom.ofLinearMap b h₁ hmul)
  constructor
  · intro x
    change coeff b x 1 = x
    rw [heval, hf.action_one]
  · intro h j x
    change coeff b (coeff b x j) h = coeff b x (h * j)
    simp only [heval, hf.action_mul]
  · intro h x
    change counit (R := k) (coeff b x h) = counit (R := k) x * counit (R := k) h
    rw [heval, CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul]
    rfl
  · intro h x
    change comul (R := k) (coeff b x h) =
      TensorProduct.map (TensorProduct.lift (coeff b).flip)
        (TensorProduct.lift (coeff b).flip) (comul (h ⊗ₜ[k] x))
    have hlift : TensorProduct.lift (coeff b).flip = f.toLinearMap := by
      apply TensorProduct.ext'
      intro j y
      exact heval y j
    rw [heval, hlift]
    exact (CoalgHomClass.map_comp_comul_apply f _).symm
