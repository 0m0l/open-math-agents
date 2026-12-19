import OMAStatements.S_mo_471538
import Mathlib

open scoped BigOperators
open OMA.S_mo_471538

namespace OMA.P_mo_471538

private theorem preactivation_along
    (W : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ)
    (i j a : Fin 2) (t : ℝ) :
    (∑ k, ((W + t • Matrix.single i j 1) : Matrix (Fin 2) (Fin 2) ℝ) a k * x k) =
      (∑ k, W a k * x k) + t * (if a = i then x j else 0) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc]
  congr 1
  rw [← Finset.mul_sum]
  by_cases h : a = i
  · subst a
    simp [Matrix.single_apply, ite_mul]
  · simp [Matrix.single_apply, Ne.symm h, h]

private theorem residual_sq_deriv
    (σ : ℝ → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ)
    (y : ℝ) (i j a : Fin 2)
    (hσ : DifferentiableAt ℝ σ (∑ k, W a k * x k)) :
    HasDerivAt (fun t : ℝ => (network σ (W + t • Matrix.single i j 1) x a - y) ^ 2)
      (if a = i then
        2 * (network σ W x a - y) * deriv σ (∑ k, W a k * x k) * x j else 0) 0 := by
  let p : ℝ := ∑ k, W a k * x k
  let v : ℝ := if a = i then x j else 0
  have hline : HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add p
  have hactivation : HasDerivAt σ (deriv σ p) (p + (0 : ℝ) * v) := by
    simpa [p] using hσ.hasDerivAt
  have hsq := ((hactivation.comp 0 hline).sub_const y).fun_pow 2
  simp only [network, preactivation_along]
  change HasDerivAt (fun t : ℝ => (σ (p + t * v) - y) ^ 2)
    (if a = i then 2 * (σ p - y) * deriv σ p * x j else 0) 0
  by_cases h : a = i <;> simpa [Function.comp_apply, v, h, mul_assoc] using hsq

theorem lossGradient_apply {n : ℕ} (σ : ℝ → ℝ) (x y : Fin n → Fin 2 → ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hσ : ∀ r i, DifferentiableAt ℝ σ (∑ j, W i j * x r j)) (i j : Fin 2) :
    lossGradient σ x y W i j =
      ∑ r, 2 * (network σ W (x r) i - y r i) * deriv σ (∑ k, W i k * x r k) * x r j := by
  have h : HasDerivAt (fun t : ℝ => loss σ x y (W + t • Matrix.single i j 1))
      (∑ r : Fin n, ∑ a : Fin 2, if a = i then
        2 * (network σ W (x r) a - y r a) * deriv σ (∑ k, W a k * x r k) * x r j
        else 0) 0 := by
    unfold loss
    apply HasDerivAt.fun_sum
    intro r _
    apply HasDerivAt.fun_sum
    intro a _
    exact residual_sq_deriv σ W (x r) (y r a) i j a (hσ r a)
  simpa [lossGradient] using h.deriv

end OMA.P_mo_471538

theorem OMA.solution : type_of% @OMA.S_mo_471538.main := by
  intro n σ x y W η hσ z i
  simp only [OMA.S_mo_471538.network, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [OMA.P_mo_471538.lossGradient_apply σ x y W hσ i j]
  rfl
