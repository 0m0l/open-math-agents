import OMAStatements.S_mo_443103
import Mathlib

-- Problem: mo-443103
-- Upstream: https://mathoverflow.net/questions/443103
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_443103

lemma independent {K L ι : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (b : Module.Basis ι K L) (s : Finset ι) (a : ι → L)
    (h : ∀ σ : L ≃ₐ[K] L, ∑ j ∈ s, a j * σ (b j) = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h
    by_cases ha : a i = 0
    · simp only [ha, zero_mul, zero_add] at h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha
      · exact ih a h j hj
    let d := fun j => (a i)⁻¹ * a j
    have e (σ : L ≃ₐ[K] L) : σ (b i) + ∑ j ∈ s, d j * σ (b j) = 0 := by
      simpa only [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha,
        one_mul, mul_zero, d] using congrArg ((a i)⁻¹ * ·) (h σ)
    have fixed (τ : L ≃ₐ[K] L) : ∀ j ∈ s, τ (d j) - d j = 0 := by
      apply ih
      intro σ
      have g := congrArg τ (e (σ.trans τ.symm))
      simp only [map_add, map_sum, map_mul, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply, map_zero] at g
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (add_left_cancel (g.trans (e σ).symm))
    have lift (j : ι) : ∃ c : K, j ∈ s → algebraMap K L c = d j := by
      by_cases hj : j ∈ s
      · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
          ((InfiniteGalois.mem_bot_iff_fixed (k := K) (d j)).mpr
            fun τ => sub_eq_zero.mp (fixed τ j hj))
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun hjs => (hj hjs).elim⟩
    choose c hc using lift
    have rel : b i + ∑ j ∈ s, c j • b j = 0 := by
      refine Eq.trans ?_ (e (AlgEquiv.refl))
      apply congrArg (b i + ·)
      exact Finset.sum_congr rfl fun j hj => by rw [Algebra.smul_def, hc j hj]; rfl
    have bad := congrArg (b.coord i) rel
    simp [map_sum, Module.Basis.coord_apply, Finsupp.single_apply, hi, Ne.symm] at bad

end OMA.Aux_mo_443103

theorem OMA.solution : type_of% @OMA.S_mo_443103.main := by
  intro K L _ _ _ _
  rw [injective_iff_map_eq_zero]
  intro x hx
  let b := Module.Free.chooseBasis K L
  let a := (b.baseChange L).repr x
  have eq : ∑ j ∈ a.support, a j ⊗ₜ[K] b j = x := by
    have t := (b.baseChange L).linearCombination_repr x
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, a] using t
  have h (σ : L ≃ₐ[K] L) : ∑ j ∈ a.support, a j * σ (b j) = 0 := by
    rw [← eq, map_sum] at hx
    have t := congrFun hx σ
    rw [Finset.sum_apply] at t
    exact t
  rw [← eq]
  exact Finset.sum_eq_zero fun j hj => by
    rw [OMA.Aux_mo_443103.independent b a.support a h j hj, TensorProduct.zero_tmul]
