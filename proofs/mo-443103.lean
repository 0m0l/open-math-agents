import OMAStatements.S_mo_443103
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.TensorProduct.Basis

open OMA.S_mo_443103
open scoped BigOperators TensorProduct

namespace OMA.P_mo_443103

lemma coefficients_zero {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {b : ι → L} (hb : LinearIndependent K b) (s : Finset ι)
    (c : ι → L) (h : ∀ σ : L ≃ₐ[K] L, ∑ i ∈ s, c i * σ (b i) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    by_cases h_j : c j = 0
    · have hs : ∀ σ : L ≃ₐ[K] L, ∑ i ∈ s, c i * σ (b i) = 0 := by
        intro σ
        simpa [Finset.sum_insert hj, h_j] using h σ
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h_j
      · exact ih c hs i hi
    · let d : ι → L := fun i => (c j)⁻¹ * c i
      have hdj : d j = 1 := inv_mul_cancel₀ h_j
      have hd (σ : L ≃ₐ[K] L) : ∑ i ∈ insert j s, d i * σ (b i) = 0 := by
        simp only [d, mul_assoc, ← Finset.mul_sum, h σ, mul_zero]
      have hfix (τ : L ≃ₐ[K] L) (i : ι) (hi : i ∈ insert j s) : τ (d i) = d i := by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [hdj]
        · have h_conj (σ : L ≃ₐ[K] L) :
              ∑ k ∈ insert j s, τ (d k) * σ (b k) = 0 := by
            simpa only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
              AlgEquiv.apply_symm_apply] using congrArg τ (hd (σ.trans τ.symm))
          have h_diff (σ : L ≃ₐ[K] L) :
              ∑ k ∈ s, (τ (d k) - d k) * σ (b k) = 0 := by
            have he : ∑ k ∈ insert j s, (τ (d k) - d k) * σ (b k) = 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib, h_conj σ, hd σ, sub_zero]
            simpa [Finset.sum_insert hj, hdj] using he
          exact sub_eq_zero.mp (ih (fun k => τ (d k) - d k) h_diff i hi)
      have hr (i : ι) (hi : i ∈ insert j s) : ∃ a : K, algebraMap K L a = d i :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (d i)).2 (fun τ => hfix τ i hi)
      let a (i : ι) : K := if hi : i ∈ insert j s then (hr i hi).choose else 0
      have ha (i : ι) (hi : i ∈ insert j s) : algebraMap K L (a i) = d i := by
        simpa only [a, dif_pos hi] using (hr i hi).choose_spec
      have h_sum : ∑ i ∈ insert j s, a i • b i = 0 := by
        rw [← hd (AlgEquiv.refl : L ≃ₐ[K] L)]
        exact Finset.sum_congr rfl (fun i hi => by rw [Algebra.smul_def, ha i hi]; rfl)
      have haz := linearIndependent_iff'.mp hb _ a h_sum j (Finset.mem_insert_self j s)
      have h_one := ha j (Finset.mem_insert_self j s)
      rw [haz, map_zero, hdj] at h_one
      exact (zero_ne_one h_one).elim

end OMA.P_mo_443103

theorem OMA.solution : type_of% @OMA.S_mo_443103.main := by
  intro K L _ _ _ _
  classical
  let b := Module.Free.chooseBasis K L
  let e : (L ⊗[K] L) ≃ₗ[K] (Module.Free.ChooseBasisIndex K L →₀ L) :=
    TensorProduct.equivFinsuppOfBasisRight b
  apply (injective_iff_map_eq_zero (galoisTensorMap K L)).2
  intro x hx
  let c := e x
  have hx' : c.sum (fun i m => m ⊗ₜ[K] b i) = x := by
    simpa only [TensorProduct.equivFinsuppOfBasisRight_symm_apply, e] using
      e.symm_apply_apply x
  have h (σ : L ≃ₐ[K] L) : ∑ i ∈ c.support, c i * σ (b i) = 0 := by
    rw [← hx', Finsupp.sum, map_sum] at hx
    have hσ := congrFun hx σ
    simp only [Finset.sum_apply, Pi.zero_apply] at hσ
    rw [← hσ]
    exact Finset.sum_congr rfl (fun i _ => rfl)
  have hc := OMA.P_mo_443103.coefficients_zero b.linearIndependent c.support c h
  apply e.injective
  rw [map_zero]
  exact Finsupp.ext fun i => by
    by_cases hi : i ∈ c.support
    · exact hc i hi
    · exact Finsupp.notMem_support_iff.mp hi
