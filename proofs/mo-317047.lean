import OMAStatements.S_mo_317047

-- Credit: @BulletproofXXII

namespace OMA

private theorem inner_grad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient φ x) v = fderiv ℝ φ x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

private theorem norm_grad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient φ y - gradient φ x‖ = ‖fderiv ℝ φ y - fderiv ℝ φ x‖ := by
  simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_317047.main := by
  intro d _ β hβ _
  ext φ
  have hpow {r : ℝ} (hr : 0 ≤ r) : r ^ β = r ^ (β - 1) * r := by
    rw [← Real.rpow_add_one' hr (by linarith), sub_add_cancel]
  let D := fderiv ℝ φ
  constructor
  · rintro ⟨hφ, L, hL, hH⟩
    refine ⟨hφ, L, hL, fun x y => ?_⟩
    let r := ‖y - x‖
    have hd := hφ.differentiable one_ne_zero
    have hb (z) (hz : z ∈ Metric.closedBall x r) : ‖D z - D x‖ ≤ L * r ^ (β - 1) := by
      change ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ _
      rw [← norm_grad]
      have hz' : ‖z - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      exact (hH x z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz' (by linarith)) hL.le)
    have key := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le' (y := y)
      (fun z _ => hd z) hb (Metric.mem_closedBall_self (norm_nonneg _))
      (by simp [Metric.mem_closedBall, dist_eq_norm, r])
    rw [Real.norm_eq_abs, mul_assoc, ← hpow (norm_nonneg _)] at key
    simpa [inner_grad, r] using key
  · rintro ⟨hφ, L, hL, hT⟩
    refine ⟨hφ, (2 ^ β + 2) * L, by positivity, fun x y => ?_⟩
    rw [norm_grad]
    by_cases hxy : y = x
    · rw [hxy, sub_self, norm_zero]; positivity
    let r := ‖y - x‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let R := fun a b => φ b - φ a - D a (b - a)
    have hR (a b) : |R a b| ≤ L * ‖b - a‖ ^ β := by simpa [R, inner_grad, D] using hT a b
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
    let v := r • w
    have hv : ‖v‖ = r := by simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw]
    have hsub : x + v - y = (x - y) + v := by abel
    have hrev : ‖x - y‖ = r := norm_sub_rev _ _
    have hdist : ‖x + v - y‖ ≤ 2 * r := by
      simpa [hsub, hrev, hv, two_mul] using norm_add_le (x - y) v
    have hmul : |R y (x + v)| ≤ L * (2 ^ β * r ^ β) := by
      rw [← Real.mul_rpow (by norm_num) hr.le]
      exact (hR y (x + v)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hdist (by linarith)) hL.le)
    have heq : (D y - D x) v = R x (x + v) - R y (x + v) + R y x := by
      simp [R, map_add]
      ring
    have hsum : |(D y - D x) v| ≤ (2 ^ β + 2) * L * r ^ β := by
      rw [heq]
      have h₁ : |R x (x + v)| ≤ L * r ^ β := by simpa [hv] using hR x (x + v)
      have h₂ : |R y x| ≤ L * r ^ β := by simpa [hrev] using hR y x
      have h₃ := abs_add_le (R x (x + v)) (-R y (x + v))
      have h₄ := abs_add_le (R x (x + v) - R y (x + v)) (R y x)
      rw [← sub_eq_add_neg, abs_neg] at h₃
      nlinarith
    change |(D y - D x) (r • w)| ≤ _ at hsum
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hr, hpow hr.le] at hsum
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left (by nlinarith) hr

