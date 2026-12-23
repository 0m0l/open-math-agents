import OMAStatements.S_mo_471538
import Mathlib

open OMA.S_mo_471538 in
theorem OMA.mo471538_grad {n : ℕ} (σ : ℝ → ℝ) (x y : Fin n → Fin 2 → ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : ∀ r i, DifferentiableAt ℝ σ (∑ j, W i j * x r j)) (i j : Fin 2) :
    lossGradient σ x y W i j = ∑ r, 2 * (network σ W (x r) i - y r i) *
        deriv σ (∑ k, W i k * x r k) * x r j := by
  unfold lossGradient
  apply HasDerivAt.deriv
  have hp : ∀ r i', HasDerivAt
      (fun t : ℝ => ∑ j', (W + t • Matrix.single i j (1:ℝ)) i' j' * x r j')
      (∑ j', Matrix.single i j (1:ℝ) i' j' * x r j') 0 := by
    intro r i'
    have he : (fun t : ℝ => ∑ j', (W + t • Matrix.single i j (1:ℝ)) i' j' * x r j') =
        fun t => ∑ j', W i' j' * x r j' + t * ∑ j', Matrix.single i j (1:ℝ) i' j' * x r j' := by
      funext t
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [he]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const
      (∑ j', Matrix.single i j (1:ℝ) i' j' * x r j')).const_add (∑ j', W i' j' * x r j')
  have hterm : ∀ r i', HasDerivAt
      (fun t : ℝ => (network σ (W + t • Matrix.single i j 1) (x r) i' - y r i') ^ 2)
      (2 * (network σ W (x r) i' - y r i') *
        (deriv σ (∑ k, W i' k * x r k) * ∑ j', Matrix.single i j (1:ℝ) i' j' * x r j')) 0 := by
    intro r i'
    have h2 : HasDerivAt σ (deriv σ (∑ k, W i' k * x r k))
        ((fun t : ℝ => ∑ j', (W + t • Matrix.single i j (1:ℝ)) i' j' * x r j') 0) := by
      simpa using (hd r i').hasDerivAt
    have hs := h2.comp (0:ℝ) (hp r i')
    have h3 := (hs.sub_const (y r i')).mul (hs.sub_const (y r i'))
    unfold network
    simp only [pow_two]
    exact h3.congr_deriv (by simp; ring)
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun r _ =>
    HasDerivAt.sum (u := Finset.univ) (fun i' _ => hterm r i'))
  convert hsum using 1
  · funext t
    simp [loss]
  · apply Finset.sum_congr rfl
    intro r _
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.single_apply] <;> ring

open OMA.S_mo_471538 in
theorem OMA.solution : type_of% @OMA.S_mo_471538.main := by
  intro n σ x y W η hd z i
  unfold network
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.sub_apply, Matrix.smul_apply, OMA.mo471538_grad σ x y W hd i j, smul_eq_mul]
  rfl
