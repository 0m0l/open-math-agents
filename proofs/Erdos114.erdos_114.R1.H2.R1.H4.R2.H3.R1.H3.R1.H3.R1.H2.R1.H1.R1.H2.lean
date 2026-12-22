import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

/-! A two-critical-point certificate, in the setting of Zhang, arXiv:2611.12830.
For critical points z and tz, the equation F'(tz) - t^m F'(z) = 0 has
no leading term. We use it twice, first to bound |z|, then to bound the
difference of the critical values. -/

open Polynomial Finset

private lemma radius {A : ℕ → ℝ} {m : ℕ} {R x : ℝ} (hR : 0 < R)
    (hA : ∀ j ∈ range m, 0 ≤ A j)
    (h₁ : ∑ j ∈ range m, A j * R^j < ↑(m+1:ℕ) * R^m)
    (h₂ : ↑(m+1:ℕ) * x^m ≤ ∑ j ∈ range m, A j * x^j) : x < R := by
  by_contra! h
  let u := x / R
  have hu : 1 ≤ u := (one_le_div hR).mpr h
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have he : R*u = x := mul_div_cancel₀ _ hR.ne'
  have hlt : ∑ j ∈ range m, A j * x^j < ↑(m+1:ℕ) * x^m := by
    rw [← he, mul_pow, ← mul_assoc]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h₁ (pow_pos hu' m))
    rw [Finset.sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (mem_range.mp hj).le)
      (mul_nonneg (hA j hj) (pow_nonneg hR.le _))
  exact hlt.not_ge h₂

section Identities

variable {m : ℕ} {F : ℂ[X]}

private lemma eval_lower (hm : F.Monic) (hd : F.natDegree = m+1) (z : ℂ) :
    (∑ j ∈ range m, F.coeff (j+1) * z^(j+1)) = F.eval z - F.coeff 0 - z^(m+1) := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  rw [eval_eq_sum_range, hd, sum_range_succ, sum_range_succ', ht, one_mul, pow_zero, mul_one]
  ring

private lemma eval_critical (hm : F.Monic) (hd : F.natDegree = m+1) {z : ℂ}
    (hz : F.derivative.IsRoot z) :
    (∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * z^j) = -(↑(m+1:ℕ) * z^m) := by
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  have hl : F.derivative.natDegree < m+1 := by
    have := natDegree_derivative_le F
    omega
  change F.derivative.eval z = 0 at hz
  rw [eval_eq_sum_range' hl, sum_range_succ, coeff_derivative, ht, one_mul] at hz
  rw [Nat.cast_add_one]
  apply Eq.trans _ (eq_neg_of_add_eq_zero_left hz)
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_derivative, Nat.cast_add_one, mul_comm (F.coeff _)]

private lemma weighted_critical (hm : F.Monic) (hd : F.natDegree = m+1) {z t : ℂ}
    (hz : F.derivative.IsRoot z) (hw : F.derivative.IsRoot (t*z)) (b : ℂ) :
    (∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * (1+b*(t^j-t^m)) * z^j) =
      -(↑(m+1:ℕ) * z^m) := by
  calc
    _ = (1 - b*t^m) * (∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * z^j) +
          b * (∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * (t*z)^j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    _ = _ := by rw [eval_critical hm hd hz, eval_critical hm hd hw, mul_pow]; ring

private lemma weighted_difference (hm : F.Monic) (hd : F.natDegree = m+1) {z t : ℂ}
    (hz : F.derivative.IsRoot z) (hw : F.derivative.IsRoot (t*z)) (a : ℂ) :
    (∑ j ∈ range m, F.coeff (j+1) * (↑(m+1:ℕ)*(1-t^(j+1)) -
      ↑(j+1:ℕ)*(1-t^(m+1)+a*(t^j-t^m))) * z^(j+1)) =
      ↑(m+1:ℕ) * (F.eval z - F.eval (t*z)) := by
  calc
    _ = ↑(m+1:ℕ) * ((∑ j ∈ range m, F.coeff (j+1) * z^(j+1)) -
          (∑ j ∈ range m, F.coeff (j+1) * (t*z)^(j+1))) -
          z * ((∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * (1+a*(t^j-t^m)) * z^j) -
          t^(m+1) * (∑ j ∈ range m, ↑(j+1:ℕ) * F.coeff (j+1) * z^j)) := by
      simp only [← sum_sub_distrib, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, pow_succ z]
      ring
    _ = _ := by
      rw [eval_lower hm hd, eval_lower hm hd, weighted_critical hm hd hz hw,
        eval_critical hm hd hz, mul_pow, pow_succ z]
      ring

private lemma certificate {A : ℕ → ℝ} {R d : ℝ} {z t a b : ℂ}
    (hm : F.Monic) (hd : F.natDegree = m+1) (hA : ∀ j ∈ range m, ‖F.coeff (j+1)‖ ≤ A (j+1))
    (hz : F.derivative.IsRoot z) (hw : F.derivative.IsRoot (t*z)) (hR : 0 < R)
    (hr : ∑ j ∈ range m, ↑(j+1:ℕ) * A (j+1) * ‖1+b*(t^j-t^m)‖ * R^j < ↑(m+1:ℕ) * R^m)
    (hv : ∑ j ∈ range m, A (j+1) * ‖↑(m+1:ℕ)*(1-t^(j+1)) -
      ↑(j+1:ℕ)*(1-t^(m+1)+a*(t^j-t^m))‖ * R^(j+1) ≤ ↑(m+1:ℕ) * d) :
    dist (F.eval z) (F.eval (t*z)) ≤ d := by
  have hp (j) (hj : j ∈ range m) : 0 ≤ A (j+1) := (norm_nonneg _).trans (hA j hj)
  have hsmall : ‖z‖ < R := by
    refine radius hR (fun j hj => ?_) hr ?_
    · have := hp j hj
      positivity
    · have hsum := norm_sum_le (range m)
        (fun j => ↑(j+1:ℕ) * F.coeff (j+1) * (1+b*(t^j-t^m)) * z^j)
      rw [weighted_critical hm hd hz hw, norm_neg, norm_mul, Complex.norm_natCast, norm_pow] at hsum
      apply hsum.trans
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      gcongr
      exact hA j hj
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(m+1:ℕ) by positivity)
  have hsum := norm_sum_le (range m)
    (fun j => F.coeff (j+1) * (↑(m+1:ℕ)*(1-t^(j+1)) -
      ↑(j+1:ℕ)*(1-t^(m+1)+a*(t^j-t^m))) * z^(j+1))
  rw [weighted_difference hm hd hz hw, norm_mul, Complex.norm_natCast] at hsum
  apply hsum.trans (le_trans _ hv)
  refine sum_le_sum fun j hj => ?_
  rw [norm_mul, norm_mul, norm_pow]
  have := hp j hj
  gcongr
  exact hA j hj

end Identities

private noncomputable def bounds (k : ℕ) : ℝ :=
  if k = 1 then 670/1000 else if k = 2 then 715/1000 else if k = 3 then 3/5 else
  if k = 4 then 3/5 else 0

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro test F hm hd h₅ hdiam h₂ h₃ h₄
  by_contra! h₁
  have hA : ∀ j ∈ range 5, ‖F.coeff (j+1)‖ ≤ bounds (j+1) := by
    intro j hj
    have := mem_range.mp hj
    interval_cases j <;> norm_num [bounds, h₅] <;> linarith
  have ordered (z w : ℂ) (hz : F.derivative.IsRoot z) (hw : F.derivative.IsRoot w)
      (hle : ‖w‖ ≤ ‖z‖) : dist (F.eval z) (F.eval w) ≤ 1999/1000 := by
    by_cases he : z = 0
    · have hw0 : w = 0 := norm_le_zero_iff.mp (by simpa [he] using hle)
      rw [he, hw0, dist_self]
      norm_num
    have ht : ‖w/z‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr he)]
      exact hle
    obtain ⟨R,b,a,hR,hr,hv⟩ := test (w/z) ht
    have hw' : F.derivative.IsRoot (w/z*z) := by rwa [div_mul_cancel₀ _ he]
    have h := certificate (m := 5) (a := a) (b := b) (d := 1999/1000)
      hm hd hA hz hw' hR hr hv
    rwa [div_mul_cancel₀ _ he] at h
  have hbound : Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) ≤ 1999/1000 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rcases le_total ‖w‖ ‖z‖ with h | h
    · exact ordered z w hz hw h
    · rw [dist_comm]
      exact ordered w z hw hz h
  linarith
