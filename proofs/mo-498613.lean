import OMAStatements.S_mo_498613
import Mathlib

open OMA.S_mo_498613 Real Finset

private lemma q {K : Type*} [RCLike K] (a b : K) :
    sqrt ‖a + b‖ ≤ sqrt ‖a‖ + sqrt ‖b‖ := by
  apply sqrt_le_iff.mpr
  constructor
  · positivity
  · have h := norm_add_le a b
    nlinarith [sq_sqrt (norm_nonneg a), sq_sqrt (norm_nonneg b),
      mul_nonneg (sqrt_nonneg ‖a‖) (sqrt_nonneg ‖b‖)]

private lemma s {K ι : Type*} [RCLike K] (s : Finset ι) (f : ι → K) :
    sqrt ‖∑ k ∈ s, f k‖ ≤ ∑ k ∈ s, sqrt ‖f k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact (q _ _).trans (add_le_add le_rfl ih)

private lemma p {K : Type*} [RCLike K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Z (A * B) ≤ Z A * Z B := by
  unfold Z
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, ∑ k, sqrt ‖A i k‖ * sqrt ‖B k j‖ := by
      apply sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, norm_mul, sqrt_mul (norm_nonneg _)] using
        (s univ (fun k => A i k * B k j))
    _ = ∑ k, sqrt ‖A i k‖ * (∑ j, sqrt ‖B k j‖) := by
      rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      exact single_le_sum (fun l _ => sum_nonneg (fun j _ => sqrt_nonneg ‖B l j‖)) (mem_univ k)

theorem OMA.solution : type_of% @OMA.S_mo_498613.main := by
  intro K _ n _ A B c
  refine ⟨?_, ?_, ?_, p A B, ?_⟩
  · unfold entryLp Z
    norm_num only [one_div_div, div_one, Real.rpow_two]
    simp only [sqrt_eq_rpow] at *
    rw [← sqrt_eq_rpow, sqrt_sq]
    positivity
  · unfold Z
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib]
    exact sum_le_sum (fun j _ => q (A i j) (B i j))
  · simp only [Z, Matrix.smul_apply, smul_eq_mul, norm_mul, sqrt_mul (norm_nonneg _), mul_sum]
  · intro h
    have b := p A A⁻¹
    rw [Matrix.mul_nonsing_inv A h] at b
    simpa [Z, Matrix.one_apply, apply_ite] using b

