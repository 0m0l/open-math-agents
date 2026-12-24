import OMAStatements.S_mo_86419
import Mathlib

open scoped TensorProduct

namespace OMA.L86419

universe u v

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Evaluation of a linear functional as a function. -/
def evL : Module.Dual ℝ V →ₗ[ℝ] (V → ℝ) where
  toFun f a := f a
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

/-- Evaluation of the symmetric algebra as an algebra of functions. -/
noncomputable def evA : SymmetricAlgebra ℝ (Module.Dual ℝ V) →ₐ[ℝ] (V → ℝ) :=
  SymmetricAlgebra.lift evL

/-- Scalar function times a vector. -/
noncomputable def mulB : (V → ℝ) →ₗ[ℝ] W →ₗ[ℝ] (V → W) :=
  LinearMap.mk₂ ℝ (fun φ ω a => φ a • ω)
    (fun φ ψ ω => by ext; simp [add_smul])
    (fun c φ ω => by ext; simp [mul_smul])
    (fun φ ω η => by ext; simp [smul_add])
    (fun c φ ω => by ext; simp [smul_comm c])

/-- The evaluation map. -/
noncomputable def evE : (SymmetricAlgebra ℝ (Module.Dual ℝ V) ⊗[ℝ] W) →ₗ[ℝ] (V → W) :=
  TensorProduct.lift (mulB ∘ₗ (evA (V := V)).toLinearMap)

lemma evE_tmul (s : SymmetricAlgebra ℝ (Module.Dual ℝ V)) (ω : W) (a : V) :
    evE (s ⊗ₜ[ℝ] ω) a = evA s a • ω := by
  simp [evE, mulB]

lemma evA_ι (f : Module.Dual ℝ V) (a : V) :
    evA (SymmetricAlgebra.ι ℝ (Module.Dual ℝ V) f) a = f a := by
  simp [evA, evL]

/-- In coordinates given by a basis, evaluation is polynomial evaluation. -/
lemma evA_eq_eval {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (s : SymmetricAlgebra ℝ (Module.Dual ℝ V)) (a : V) :
    evA s a = MvPolynomial.eval (fun j => b.repr a j)
      (SymmetricAlgebra.equivMvPolynomial b.dualBasis s) := by
  have key : (Pi.evalAlgHom ℝ (fun _ : V => ℝ) a).comp (evA (V := V)) =
      (MvPolynomial.aeval (fun j => b.repr a j)).comp
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    refine b.dualBasis.ext fun i => ?_
    have h1 : SymmetricAlgebra.equivMvPolynomial b.dualBasis
        (SymmetricAlgebra.ι ℝ (Module.Dual ℝ V) (b.coord i)) = MvPolynomial.X i := by
      have := SymmetricAlgebra.equivMvPolynomial_ι_apply b.dualBasis i
      rwa [Module.Basis.coe_dualBasis] at this
    simp [evA, evL, h1]
  have := congrArg (fun F => F s) key
  simpa using this

lemma evE_injective [FiniteDimensional ℝ V] :
    Function.Injective (evE (V := V) (W := W)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.finBasis ℝ V
  let bS := b.dualBasis.symmetricAlgebra
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft bS).symm.surjective t
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at ht ⊢
  have hS : ∀ m, SymmetricAlgebra.equivMvPolynomial b.dualBasis (bS m) =
      MvPolynomial.monomial m 1 := by
    intro m
    simp [bS, Module.Basis.symmetricAlgebra, MvPolynomial.coe_basisMonomials]
  have hc : c = 0 := by
    refine Finsupp.ext fun m => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro φ
    let P : MvPolynomial (Fin (Module.finrank ℝ V)) ℝ :=
      c.sum fun m' w => MvPolynomial.monomial m' (φ w)
    have hP : P = 0 := by
      apply MvPolynomial.funext
      intro y
      let a : V := b.equivFun.symm y
      have hy : (fun j => b.repr a j) = y := by
        funext j
        rw [← b.equivFun_apply]
        exact congrFun (b.equivFun.apply_symm_apply y) j
      have h0 : φ (evE (c.sum fun i n => bS i ⊗ₜ[ℝ] n) a) = 0 := by
        rw [ht]; simp
      rw [map_finsuppSum, Finsupp.sum, Finset.sum_apply, map_sum] at h0
      simp only [evE_tmul, map_smul, smul_eq_mul, evA_eq_eval b, hS, hy] at h0
      simp only [P, Finsupp.sum, map_sum, MvPolynomial.eval_monomial, map_zero]
      rw [← h0]
      refine Finset.sum_congr rfl fun m' _ => ?_
      simp [MvPolynomial.eval_monomial, mul_comm]
    have h2 := congrArg (MvPolynomial.coeff m) hP
    simp only [P, Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_zero] at h2
    rw [Finset.sum_ite_eq' (c.support) m (fun m' => φ (c m'))] at h2
    by_cases hm : m ∈ c.support
    · simpa [hm] using h2
    · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
  simp [hc]

end OMA.L86419

open OMA.L86419

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _ _
  refine ⟨evE, evE_injective, fun i x ω a => ?_⟩
  rw [evE_tmul, map_prod]
  simp only [Finset.prod_apply, evA_ι]
