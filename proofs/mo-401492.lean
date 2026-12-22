import OMAStatements.S_mo_401492
import Mathlib

-- Problem: mo-401492
-- Upstream: https://mathoverflow.net/questions/401492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux401492
open OMA.S_mo_401492

theorem pow_affine (w : ℂ) (k : ℕ) (hk : k ≤ 1) :
    w ^ k = (0 : ℂ) ^ k + w * ((1 : ℂ) ^ k - (0 : ℂ) ^ k) := by
  interval_cases k <;> simp

theorem eval_update_affine {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : IsMultilinear P)
    (z : Fin n → ℂ) (i : Fin n) (w : ℂ) :
    MvPolynomial.eval (Function.update z i w) P =
      MvPolynomial.eval (Function.update z i 0) P +
        w * (MvPolynomial.eval (Function.update z i 1) P -
          MvPolynomial.eval (Function.update z i 0) P) := by
  simp only [MvPolynomial.eval_eq']
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have key : ∀ v : ℂ, ∏ j, Function.update z i v j ^ m j =
      v ^ m i * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
    intro v
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [key w, key 0, key 1, pow_affine w (m i) (hP m hm i)]
  ring

end OMA.Aux401492

open OMA.Aux401492 OMA.S_mo_401492 in
theorem OMA.solution : type_of% @OMA.S_mo_401492.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n P hP z i c r hr
    set A := MvPolynomial.eval (Function.update z i 0) P
    set B := MvPolynomial.eval (Function.update z i 1) P - A
    have hA : ∀ w, MvPolynomial.eval (Function.update z i w) P = A + w * B :=
      fun w => eval_update_affine P hP z i w
    rw [hA c]
    constructor
    · rintro ⟨w, hw, h0⟩
      rw [hA w] at h0
      have : A + c * B = (c - w) * B := by linear_combination h0
      rw [this, norm_mul]
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    · intro h
      by_cases hB : B = 0
      · refine ⟨c, Metric.mem_closedBall_self hr, ?_⟩
        rw [hA c]
        simp only [hB, mul_zero, add_zero, norm_zero] at h
        have := norm_le_zero_iff.1 h
        simp [hB, this]
      · refine ⟨-A / B, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have : -A / B - c = -(A + c * B) / B := by field_simp; ring
          rw [this, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hB)]
          exact h
        · rw [hA]; field_simp; ring
  · intro n P r hr hlt z hz h0
    rw [MvPolynomial.eval_eq'] at h0
    have hbound : ∀ m ∈ P.support.erase 0,
        ‖P.coeff m * ∏ i, z i ^ m i‖ ≤ ‖P.coeff m‖ * r ^ (∑ i, m i) := by
      intro m _
      rw [norm_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
      intro i _
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have := hz i
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this
    by_cases h0s : (0 : Fin n →₀ ℕ) ∈ P.support
    · rw [← Finset.add_sum_erase _ _ h0s] at h0
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        mul_one] at h0
      have h1 : P.coeff 0 = -∑ m ∈ P.support.erase 0, P.coeff m * ∏ i, z i ^ m i := by
        linear_combination h0
      have h2 : ‖P.coeff 0‖ ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i, m i) := by
        rw [h1, norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hbound)
      linarith
    · have : P.coeff 0 = 0 := by simpa using h0s
      rw [this, norm_zero] at hlt
      have : (0 : ℝ) ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i, m i) :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _))
      linarith
  · refine ⟨?_, ![1, 0], ?_, ?_⟩
    · intro m hm i
      rw [MvPolynomial.mem_support_iff] at hm
      by_contra hi
      apply hm
      unfold examplePoly
      have hX : ∀ j : Fin 2, MvPolynomial.coeff m (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) = 0 := by
        intro j
        rw [MvPolynomial.coeff_X']
        rw [if_neg]
        intro e
        rw [← e] at hi
        simp only [Finsupp.single_apply] at hi
        split_ifs at hi <;> omega
      have hXX : MvPolynomial.coeff m
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
        rw [MvPolynomial.coeff_mul_X']
        split_ifs with h1
        · rw [MvPolynomial.coeff_X']
          split_ifs with h2
          · exfalso
            have e := congrArg (fun f => f i) h2
            have h1' : 1 ≤ m 1 := by
              simp only [Finsupp.mem_support_iff] at h1; omega
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at e
            fin_cases i <;> simp at e hi <;> omega
          · rfl
        · rfl
      have h1 : MvPolynomial.coeff m (1 : MvPolynomial (Fin 2) ℂ) = 0 := by
        rw [MvPolynomial.coeff_one, if_neg]
        intro e; rw [← e] at hi; simp at hi
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hXX, hX, h1]
      ring
    · intro i; fin_cases i <;> simp
    · simp [examplePoly]
