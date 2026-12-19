import OMAStatements.S_mo_242143
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank

open OMA.S_mo_242143
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := by
  intro k _ V _ _ _
  let b := Module.finBasis k V
  let E : Fin (Module.finrank k V) → Fin (Module.finrank k V) → Module.End k V :=
    fun i j => (b.dualBasis j).smulRight (b i)
  let bil : Module.Dual k V →ₗ[k] V →ₗ[k] Module.Dual k (Module.End k V) :=
    { toFun := fun f =>
        { toFun := fun v =>
            { toFun := fun T => f (T v)
              map_add' := fun T₁ T₂ => by simp
              map_smul' := fun c T => by simp }
          map_add' := fun v₁ v₂ => by ext T; simp
          map_smul' := fun c v => by ext T; simp }
      map_add' := fun f₁ f₂ => by ext v T; simp
      map_smul' := fun c f => by ext v T; simp }
  let φ : Module.Dual k V ⊗[k] V →ₗ[k] Module.Dual k (Module.End k V) :=
    TensorProduct.lift bil
  let ψ : Module.Dual k (Module.End k V) →ₗ[k] Module.Dual k V ⊗[k] V :=
    { toFun := fun α => ∑ i, ∑ j, α (E i j) • (b.dualBasis i ⊗ₜ[k] b j)
      map_add' := fun α₁ α₂ => by
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hleft : ψ.comp φ = LinearMap.id := by
    apply TensorProduct.ext'
    intro f v
    change ∑ i, ∑ j, f (E i j v) • (b.dualBasis i ⊗ₜ[k] b j) = f ⊗ₜ[k] v
    have h1 : ∀ i j, f (E i j v) • (b.dualBasis i ⊗ₜ[k] b j) =
        (f (b i) • b.dualBasis i) ⊗ₜ[k] (b.dualBasis j v • b j) := by
      intro i j
      simp only [E, LinearMap.smulRight_apply, map_smul, smul_eq_mul,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
    simp_rw [h1, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
    have hf : ∑ i, f (b i) • b.dualBasis i = f := by
      apply b.ext
      intro l
      simp
    have hv : ∑ j, b.dualBasis j v • b j = v := by
      simp [Module.Basis.dualBasis_apply, b.sum_repr]
    rw [hf, hv]
  have hright : φ.comp ψ = LinearMap.id := by
    apply LinearMap.ext
    intro α
    apply LinearMap.ext
    intro T
    change φ (∑ i, ∑ j, α (E i j) • (b.dualBasis i ⊗ₜ[k] b j)) T = α T
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hφE : ∀ i j, φ (b.dualBasis i ⊗ₜ[k] b j) T = b.dualBasis i (T (b j)) := fun i j => rfl
    simp_rw [hφE]
    have hT : ∑ i, ∑ j, b.dualBasis i (T (b j)) • E i j = T := by
      apply b.ext
      intro l
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, E, LinearMap.smulRight_apply,
        Module.Basis.dualBasis_apply_self, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [Module.Basis.dualBasis_apply, b.sum_repr]
    conv_rhs => rw [← hT]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  refine ⟨LinearEquiv.ofLinearMap φ ψ hright hleft, fun f v T => rfl⟩
