import OMAStatements.S_mo_259373
import Mathlib

namespace OMA_H_S
open MeasureTheory Real

lemma d2 (f g : ℝ → ℝ) (y g' : ℝ) (hy : 0 < y) (h1 : ∀ r, 0 < r → HasDerivAt f (g r) r)
    (h2 : HasDerivAt g g' y) : deriv f y = g y ∧ deriv (deriv f) y = g' := by
  refine ⟨(h1 y hy).deriv, ?_⟩
  have : deriv f =ᶠ[nhds y] g := by
    filter_upwards [Ioi_mem_nhds hy] with r hr
    exact (h1 r hr).deriv
  rw [this.deriv_eq]
  exact h2.deriv

lemma pw (y a : ℝ) (hy : 0 < y) : y ^ (a - 1) * y = y ^ a ∧ y ^ (a - 2) * y ^ 2 = y ^ a := by
  constructor
  · rw [rpow_sub_one hy.ne']; field_simp
  · rw [rpow_sub hy, rpow_two]; field_simp

end OMA_H_S

open MeasureTheory Real in
theorem OMA.solution : type_of% @OMA.S_mo_259373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s t y hy
    refine ⟨?_, by ring, ?_, by nlinarith [sq_nonneg (s - 1/2)], ?_⟩
    · have h := OMA_H_S.d2 (fun r => r ^ s) (fun r => s * r ^ (s-1)) y (s * ((s-1) * y ^ (s-1-1))) hy
        (fun r hr => hasDerivAt_rpow_const (Or.inl hr.ne'))
        ((hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul s)
      unfold OMA.S_mo_259373.hypLap
      rw [h.1, h.2, show s - 1 - 1 = s - 2 by ring]
      obtain ⟨p1, p2⟩ := OMA_H_S.pw y s hy
      linear_combination (-(s*(s-1))) * p2 + (((n:ℝ)-2) * s) * p1
    · generalize ha : ((n:ℝ)-1)/2 = a
      have hn : (n:ℝ) = 2*a+1 := by rw [← ha]; ring
      have hc : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => Real.cos (t * Real.log r)) (-Real.sin (t * Real.log r) * (t * r⁻¹)) r :=
        fun r hr => ((Real.hasDerivAt_log hr.ne').const_mul t).cos
      have hs : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => Real.sin (t * Real.log r)) (Real.cos (t * Real.log r) * (t * r⁻¹)) r :=
        fun r hr => ((Real.hasDerivAt_log hr.ne').const_mul t).sin
      have h := OMA_H_S.d2 (fun r => r ^ a * Real.cos (t * Real.log r))
        (fun r => r ^ (a-1) * (a * Real.cos (t * Real.log r) - t * Real.sin (t * Real.log r))) y
        ((a-1) * y ^ (a-1-1) * (a * Real.cos (t * Real.log y) - t * Real.sin (t * Real.log y))
          + y ^ (a-1) * (a * (-Real.sin (t * Real.log y) * (t * y⁻¹)) - t * (Real.cos (t * Real.log y) * (t * y⁻¹)))) hy
        (fun r hr => by
          refine ((hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')).mul (hc r hr)).congr_deriv ?_
          rw [rpow_sub_one hr.ne']; field_simp; ring)
        ((hasDerivAt_rpow_const (p := a-1) (Or.inl hy.ne')).mul (((hc y hy).const_mul a).sub ((hs y hy).const_mul t)))
      unfold OMA.S_mo_259373.hypLap
      rw [h.1, h.2, hn, rpow_sub_one hy.ne' (a-1), rpow_sub_one hy.ne' a]
      field_simp
      ring
    · constructor
      · intro h e; subst e; norm_num at h
      · intro h
        have : 0 < (s - 1/2)^2 := by
          have := sub_ne_zero.2 h
          positivity
        nlinarith
  · intro n s T hT
    have e : Set.EqOn (fun y : ℝ => y ^ (-(n : ℝ)) * (y ^ s) ^ 2) (fun y => y ^ (2*s - (n:ℝ))) (Set.Ioi T) := by
      intro y hy
      have hy0 : 0 < y := hT.trans hy
      simp only
      rw [sq, ← rpow_add hy0, ← rpow_add hy0]
      congr 1; ring
    refine ⟨?_, fun h => ?_⟩
    · rw [integrableOn_congr_fun e measurableSet_Ioi, integrableOn_Ioi_rpow_iff hT]
      constructor <;> intro h <;> linarith
    · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by linarith) hT,
        show (n:ℝ) - 1 - 2*s = -(2*s - n + 1) by ring, div_neg, neg_div]
  · intro n u a b hn hu ha hab hua
    have hpos : ∀ y ∈ Set.uIcc a b, 0 < y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact ha.trans_le hy.1
    have hcu : Continuous u := hu.continuous
    have hcd : Continuous (deriv u) := hu.continuous_deriv le_rfl
    have hp : ∀ p : ℝ, ContinuousOn (fun y : ℝ => y ^ p) (Set.uIcc a b) := fun p =>
      continuousOn_id.rpow_const (fun y hy => Or.inl (hpos y hy).ne')
    have i1 : IntervalIntegrable (fun y => y ^ (-(n : ℝ)) * (u y) ^ 2) volume a b :=
      ((hp _).mul (hcu.pow 2).continuousOn).intervalIntegrable
    have i2 : IntervalIntegrable (fun y => y ^ (1 - (n : ℝ)) * u y * deriv u y) volume a b :=
      (((hp _).mul hcu.continuousOn).mul hcd.continuousOn).intervalIntegrable
    have i3 : IntervalIntegrable (fun y => y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2) volume a b :=
      ((hp _).mul (hcd.pow 2).continuousOn).intervalIntegrable
    have key : ∫ y in a..b, ((1 - (n:ℝ)) * (y ^ (-(n : ℝ)) * (u y) ^ 2) + 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y))
        = b ^ (1 - (n:ℝ)) * (u b)^2 - a ^ (1 - (n:ℝ)) * (u a)^2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => y ^ (1 - (n:ℝ)) * (u y)^2)
      · intro y hy
        have h1 := hasDerivAt_rpow_const (p := 1 - (n:ℝ)) (Or.inl (hpos y hy).ne')
        have h2 := ((hu.differentiable one_ne_zero) y).hasDerivAt.pow 2
        refine (h1.mul h2).congr_deriv ?_
        rw [show 1 - (n:ℝ) - 1 = -(n:ℝ) by ring]
        simp only [Pi.pow_apply]
        push_cast
        ring
      · exact (i1.const_mul _).add (i2.const_mul _)
    rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hua] at key
    have id1 : ((n : ℝ) - 1) * ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 = -b ^ (1 - (n : ℝ)) * (u b) ^ 2 + 2 * ∫ y in a..b, y ^ (1 - (n : ℝ)) * u y * deriv u y := by
      linear_combination (-1 : ℝ) * key
    refine ⟨id1, ?_⟩
    have hk : (0:ℝ) < (n:ℝ) - 1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    generalize hkd : (n:ℝ) - 1 = k at hk id1 ⊢
    have mono : ∫ y in a..b, 2 * (y ^ (1 - (n : ℝ)) * u y * deriv u y) ≤
        ∫ y in a..b, ((k/2) * (y ^ (-(n : ℝ)) * (u y) ^ 2) + (2/k) * (y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2)) := by
      apply intervalIntegral.integral_mono_on hab (i2.const_mul _) ((i1.const_mul _).add (i3.const_mul _))
      intro y hy
      have hy0 : 0 < y := ha.trans_le hy.1
      have e1 : y ^ (1 - (n:ℝ)) = y ^ (-(n:ℝ)) * y := by
        rw [← rpow_add_one hy0.ne']; congr 1; ring
      have e2 : y ^ (2 - (n:ℝ)) = y ^ (-(n:ℝ)) * y^2 := by
        rw [← rpow_two, ← rpow_add hy0]; congr 1; ring
      rw [e1, e2]
      have hw : 0 < y ^ (-(n:ℝ)) := rpow_pos_of_pos hy0 _
      have : 2 * (u y * (y * deriv u y)) ≤ k/2 * (u y)^2 + 2/k * (y * deriv u y)^2 := by
        have h0 : 0 ≤ (k * u y - 2 * (y * deriv u y))^2 / (2*k) := by positivity
        have : (k * u y - 2 * (y * deriv u y))^2 / (2*k) = k/2 * (u y)^2 + 2/k * (y * deriv u y)^2 - 2 * (u y * (y * deriv u y)) := by
          field_simp; ring
        linarith
      have := mul_le_mul_of_nonneg_left this hw.le
      linear_combination this
    rw [intervalIntegral.integral_add (i1.const_mul _) (i3.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
    have hb : 0 ≤ b ^ (1 - (n : ℝ)) * (u b) ^ 2 :=
      mul_nonneg (rpow_nonneg (ha.le.trans hab) _) (sq_nonneg _)
    generalize ∫ y in a..b, y ^ (-(n : ℝ)) * (u y) ^ 2 = I at *
    generalize ∫ y in a..b, y ^ (2 - (n : ℝ)) * (deriv u y) ^ 2 = J at *
    have h3 : k/2 * I ≤ 2/k * J := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ k/2)
    have h5 : k/2 * (2/k * J) = J := by field_simp
    linear_combination h4 + h5.le
