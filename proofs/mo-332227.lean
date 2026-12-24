import OMAStatements.S_mo_332227
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_332227 MvPolynomial
open scoped BigOperators

namespace OMA.Mo332227Proof

private theorem splitDual {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (T : A →ₗ[K] B) (hT : Function.Injective T) :
    (∃ R : B →ₗ[K] A, R.comp T = LinearMap.id) ∧
    Function.Surjective (fun α : B →ₗ[K] K => α.comp T) := by
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  refine ⟨⟨R, hR⟩, ?_⟩
  intro α
  refine ⟨α.comp R, ?_⟩
  change (α.comp R).comp T = α
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id]

private noncomputable def formMap {K : Type} [Field K] {J : ℕ → Type} (d : ℕ) :
    (J d →₀ K) →ₗ[K] MvPolynomial (Σ d, J d) K :=
  Finsupp.linearCombination K (fun j => X ⟨d, j⟩)

private theorem formMap_apply {K : Type} [Field K] {J : ℕ → Type} (d : ℕ)
    (v : J d →₀ K) : formMap d v = linearForm d v := by
  simp only [formMap, Finsupp.linearCombination_apply, smul_eq_C_mul, linearForm]

private theorem symMap_form {K : Type} [Field K] {I J : ℕ → Type}
    (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)) (d : ℕ) (v : I d →₀ K) :
    symMap f (linearForm d v) = linearForm d (f d v) := by
  have h : (symMap f).toLinearMap.comp (formMap d) = (formMap d).comp (f d) := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hs : (Finsupp.single i c : I d →₀ K) = c • Finsupp.single i 1 := by simp
    rw [hs, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [show formMap d (Finsupp.single i 1 : I d →₀ K) = X ⟨d, i⟩ by
      simp [formMap, Finsupp.linearCombination_single]]
    rw [formMap_apply]
    simp only [symMap, aeval_X]
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, formMap_apply] using
    LinearMap.congr_fun h v

private theorem form_mem {K : Type} [Field K] {J : ℕ → Type} (d : ℕ)
    (v : J d →₀ K) :
    linearForm d v ∈ weightedHomogeneousSubmodule K (fun x : Σ d, J d => x.1) d := by
  rw [← formMap_apply, formMap, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (isWeightedHomogeneous_X K (fun x : Σ d, J d => x.1) ⟨d, j⟩))

private theorem symMap_homog {K : Type} [Field K] {I J : ℕ → Type}
    (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)) (n : ℕ)
    (p : MvPolynomial (Σ d, I d) K) (hp : p ∈ weightedHomogSubmodule K I n) :
    symMap f p ∈ weightedHomogSubmodule K J n := by
  classical
  let w : (Σ d, J d) → ℕ := fun x => x.1
  let := WeightedHomogeneousSubmodule.gradedMonoid (R := K) (w := w)
  change IsWeightedHomog n p at hp
  change IsWeightedHomog n (symMap f p)
  suffices hh : symMap f p ∈ weightedHomogeneousSubmodule K w n by
    intro m hm
    simpa only [Finsupp.weight_apply, Nat.nsmul_eq_mul, w] using
      (show (symMap f p).IsWeightedHomogeneous w n from hh) (mem_support_iff.mp hm)
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hc : symMap f (C (coeff m p)) ∈ weightedHomogeneousSubmodule K w 0 := by
    rw [symMap, aeval_C, algebraMap_eq]
    exact isWeightedHomogeneous_C w (coeff m p)
  have hprod : (∏ x ∈ m.support, symMap f (X x) ^ m x) ∈
      weightedHomogeneousSubmodule K w (∑ x ∈ m.support, m x * x.1) := by
    apply SetLike.prod_mem_graded
    intro x _
    have hx : symMap f (X x) ∈ weightedHomogeneousSubmodule K w x.1 := by
      rw [symMap, aeval_X]
      exact form_mem x.1 _
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded (m x) hx
  have hn : (∑ x ∈ m.support, m x * x.1) = n := hp m hm
  rw [hn] at hprod
  simpa only [zero_add, map_pow] using SetLike.mul_mem_graded hc hprod

private theorem splitSym {K : Type} [Field K] {I J : ℕ → Type}
    (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (hf : ∀ d, Function.Injective (f d)) :
    (∃ Ψ : MvPolynomial (Σ d, J d) K →ₐ[K] MvPolynomial (Σ d, I d) K,
      Ψ.comp (symMap f) = AlgHom.id K _) ∧ Function.Injective (symMap f) ∧
    (∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
      (∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1) ∧
      Function.Injective Φ ∧
      Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ)) := by
  classical
  choose g hg using fun d => (splitDual (f d) (hf d)).1
  have h : (symMap g).comp (symMap f) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro x
    change symMap g (symMap f (X x)) = X x
    rw [show symMap f (X x) = linearForm x.1 (f x.1 (Finsupp.single x.2 1)) by
      simp only [symMap, aeval_X], symMap_form]
    have hx : g x.1 (f x.1 (Finsupp.single x.2 1)) = Finsupp.single x.2 1 :=
      LinearMap.congr_fun (hg x.1) _
    rw [hx, ← formMap_apply]
    cases x
    simp [formMap, Finsupp.linearCombination_single]
  have hi : Function.Injective (symMap f) :=
    (show Function.LeftInverse (symMap g) (symMap f) from
      fun p => DFunLike.congr_fun h p).injective
  refine ⟨⟨symMap g, h⟩, hi, ?_⟩
  intro n
  let Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n :=
    (symMap f).toLinearMap.restrict (symMap_homog f n)
  have hΦ : Function.Injective Φ := fun p q hpq =>
    Subtype.ext (hi (congrArg Subtype.val hpq))
  exact ⟨Φ, fun _ => rfl, hΦ, (splitDual Φ hΦ).2⟩

end OMA.Mo332227Proof

theorem OMA.solution : type_of% @OMA.S_mo_332227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A B _ _ _ _ _ T hT
    exact OMA.Mo332227Proof.splitDual T hT
  · intro K _ I J f hf
    exact OMA.Mo332227Proof.splitSym f hf
  · intro K _ J f hf
    exact (OMA.Mo332227Proof.splitSym f hf).2.2
