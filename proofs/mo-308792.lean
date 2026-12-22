import OMAStatements.S_mo_308792
import Mathlib

-- Problem: mo-308792
-- Upstream: https://mathoverflow.net/questions/308792
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux308792

open Filter Topology

lemma core (a b c d : ℤ) (hdet : a * d - b * c = 1) (htr : 2 < |a + d|) (hc : c ≠ 0)
    (z0 : ℂ) (ε : ℝ)
    (hclose : |((a:ℝ) - d) / (2 * c) - z0.re| +
      |Real.sqrt (((a:ℝ) + d)^2 - 4) / (2 * |(c:ℝ)|) - z0.im| < ε) :
    ∃ p q : ℝ, p ≠ q ∧ (c : ℝ) * p ^ 2 + ((d : ℝ) - a) * p - b = 0 ∧
          (c : ℝ) * q ^ 2 + ((d : ℝ) - a) * q - b = 0 ∧
          ∃ z : ℂ, 0 < z.im ∧ dist z z0 < ε ∧
            (z.re - (p + q) / 2) ^ 2 + z.im ^ 2 = ((p - q) / 2) ^ 2 := by
  have hcR : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have hD : 0 < ((a:ℝ) + d)^2 - 4 := by
    have h2 : (2:ℝ) < |(a:ℝ) + d| := by exact_mod_cast htr
    nlinarith [sq_abs ((a:ℝ)+d), abs_nonneg ((a:ℝ)+d)]
  have hs0 : 0 < Real.sqrt (((a:ℝ) + d)^2 - 4) := Real.sqrt_pos.mpr hD
  have hss : (Real.sqrt (((a:ℝ) + d)^2 - 4)) ^ 2 = ((a:ℝ) + d)^2 - 4 := Real.sq_sqrt hD.le
  generalize Real.sqrt (((a:ℝ) + d)^2 - 4) = s at hs0 hss hclose
  have hdetR : (a:ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have key : ∀ σ : ℝ, σ ^ 2 = ((a:ℝ) + d)^2 - 4 →
      (c:ℝ) * ((((a:ℝ) - d) + σ) / (2 * c)) ^ 2 + ((d : ℝ) - a) * ((((a:ℝ) - d) + σ) / (2 * c))
        - b = 0 := by
    intro σ hσ
    have e : (c:ℝ) * ((((a:ℝ) - d) + σ) / (2 * c)) ^ 2
        + ((d : ℝ) - a) * ((((a:ℝ) - d) + σ) / (2 * c)) - b
        = (σ ^ 2 - (((a:ℝ) + d)^2 - 4) + 4 * ((a:ℝ) * d - b * c - 1)) / (4 * c) := by
      field_simp
      ring
    rw [e, hσ, hdetR]
    simp
  refine ⟨(((a:ℝ) - d) + s) / (2 * c), (((a:ℝ) - d) + (-s)) / (2 * c), ?_, key s hss,
    key (-s) (by rw [neg_sq]; exact hss),
    ⟨((a:ℝ) - d) / (2 * c), s / (2 * |(c:ℝ)|)⟩, ?_, ?_, ?_⟩
  · intro h
    field_simp at h
    linarith
  · exact div_pos hs0 (by positivity)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simpa using hclose
  · change (((a:ℝ) - d) / (2 * c) - _) ^ 2 + (s / (2 * |(c:ℝ)|)) ^ 2 = _
    rw [div_pow s, mul_pow, sq_abs]
    field_simp
    ring

lemma big (e0 e1 : ℤ) (h : e1 ≠ 0) : ∀ᶠ k : ℕ in atTop, 2 < |e0 + k * e1| := by
  filter_upwards [eventually_ge_atTop (|e0| + 3).toNat] with k hk
  have hk' : |e0| + 3 ≤ (k:ℤ) := by
    have := Int.toNat_le.mp hk
    exact this
  have h1 := neg_abs_le e0
  have h2 := le_abs_self e0
  have hk0 : (0:ℤ) ≤ k := by positivity
  rw [lt_abs]
  rcases lt_or_gt_of_ne h with h' | h'
  · right
    have : (k:ℤ) * e1 ≤ (k:ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hk0
    linarith
  · left
    have : (k:ℤ) * 1 ≤ (k:ℤ) * e1 := mul_le_mul_of_nonneg_left (by omega) hk0
    linarith

lemma limx (a0 a1 c0 c1 d0 d1 : ℤ) (hc1 : c1 ≠ 0) :
    Tendsto (fun k : ℕ => (((a0 + k * a1 : ℤ) : ℝ) - ((d0 + k * d1 : ℤ) : ℝ))
      / (2 * ((c0 + k * c1 : ℤ) : ℝ))) atTop (𝓝 (((a1:ℝ) - d1) / (2 * c1))) := by
  have hcR : (c1:ℝ) ≠ 0 := by exact_mod_cast hc1
  have hcont : ContinuousAt (fun h : ℝ => (((a0:ℝ) - d0) * h + ((a1:ℝ) - d1))
      / (2 * ((c0:ℝ) * h + c1))) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hcR
  have ht := hcont.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simp only [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkR : (k:ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  push_cast
  rw [show ((a0:ℝ) - d0) * (1 / (k:ℝ)) + ((a1:ℝ) - d1)
        = ((a0:ℝ) + k * a1 - (d0 + k * d1)) / k by field_simp; ring,
    show 2 * ((c0:ℝ) * (1 / (k:ℝ)) + c1) = (2 * ((c0:ℝ) + k * c1)) / k by field_simp,
    div_div_div_cancel_right₀ hkR]

lemma limy (a0 a1 c0 c1 d0 d1 : ℤ) (hc1 : c1 ≠ 0) :
    Tendsto (fun k : ℕ => Real.sqrt ((((a0 + k * a1 : ℤ) : ℝ) + ((d0 + k * d1 : ℤ) : ℝ)) ^ 2 - 4)
      / (2 * |((c0 + k * c1 : ℤ) : ℝ)|)) atTop (𝓝 (|(a1:ℝ) + d1| / (2 * |(c1:ℝ)|))) := by
  have hcR : (c1:ℝ) ≠ 0 := by exact_mod_cast hc1
  have hcont : ContinuousAt (fun h : ℝ =>
      Real.sqrt ((((a0:ℝ) + d0) * h + ((a1:ℝ) + d1)) ^ 2 - 4 * h ^ 2)
      / (2 * |(c0:ℝ) * h + c1|)) 0 := by
    apply ContinuousAt.div
    · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
    · exact (Continuous.mul continuous_const (Continuous.abs (by fun_prop))).continuousAt
    · simpa using hcR
  have ht := hcont.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, Real.sqrt_sq_eq_abs] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0:ℝ) < k := by positivity
  have hkR : (k:ℝ) ≠ 0 := hk0.ne'
  simp only [Function.comp]
  push_cast
  rw [show (((a0:ℝ) + d0) * (1 / (k:ℝ)) + ((a1:ℝ) + d1)) ^ 2 - 4 * (1 / (k:ℝ)) ^ 2
        = (((a0:ℝ) + k * a1 + (d0 + k * d1)) ^ 2 - 4) / (k:ℝ) ^ 2 by field_simp; ring,
    show (c0:ℝ) * (1 / (k:ℝ)) + c1 = ((c0:ℝ) + k * c1) / k by field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hk0.le, abs_div, abs_of_pos hk0,
    ← mul_div_assoc, div_div_div_cancel_right₀ hkR]

end OMA.Aux308792

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_308792.main := by
  intro z0 hz ε hε
  have hδ : 0 < min (ε / 4) (z0.im / 2) := lt_min (by positivity) (by positivity)
  obtain ⟨r1, hr1a, hr1b⟩ := exists_rat_btwn
    (show z0.re + z0.im - min (ε / 4) (z0.im / 2) < z0.re + z0.im + min (ε / 4) (z0.im / 2)
      by linarith)
  obtain ⟨r2, hr2a, hr2b⟩ := exists_rat_btwn
    (show z0.re - z0.im - min (ε / 4) (z0.im / 2) < z0.re - z0.im + min (ε / 4) (z0.im / 2)
      by linarith)
  have hm1 := min_le_left (ε / 4) (z0.im / 2)
  have hm2 := min_le_right (ε / 4) (z0.im / 2)
  obtain ⟨u, v, huv⟩ := Rat.isCoprime_num_den r1
  obtain ⟨u', v', huv'⟩ := Rat.isCoprime_num_den r2
  have hQ : (0:ℝ) < ((r1.den : ℤ) : ℝ) := by exact_mod_cast r1.den_pos
  have hQ' : (0:ℝ) < ((r2.den : ℤ) : ℝ) := by exact_mod_cast r2.den_pos
  have hr1 : (r1:ℝ) = ((r1.num : ℤ) : ℝ) / ((r1.den : ℤ) : ℝ) := by
    rw [Rat.cast_def]; simp
  have hr2 : (r2:ℝ) = ((r2.num : ℤ) : ℝ) / ((r2.den : ℤ) : ℝ) := by
    rw [Rat.cast_def]; simp
  generalize r1.num = P at huv hr1
  generalize (r1.den : ℤ) = Q at huv hr1 hQ
  generalize r2.num = P' at huv' hr2
  generalize (r2.den : ℤ) = Q' at huv' hr2 hQ'
  have hQz : Q ≠ 0 := by rintro rfl; simp at hQ
  have hQz' : Q' ≠ 0 := by rintro rfl; simp at hQ'
  have hc1 : -(Q * Q') ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hQz hQz')
  have hX : (((-(P * Q') : ℤ) : ℝ) - ((Q * P' : ℤ) : ℝ)) / (2 * ((-(Q * Q') : ℤ) : ℝ))
      = ((r1:ℝ) + r2) / 2 := by
    rw [hr1, hr2]; push_cast; field_simp; ring
  have hY' : (((-(P * Q') : ℤ) : ℝ) + ((Q * P' : ℤ) : ℝ)) / (2 * ((-(Q * Q') : ℤ) : ℝ))
      = ((r1:ℝ) - r2) / 2 := by
    rw [hr1, hr2]; push_cast; field_simp; ring
  have hYpos : 0 < ((r1:ℝ) - r2) / 2 := by linarith
  have hY : |((-(P * Q') : ℤ) : ℝ) + ((Q * P' : ℤ) : ℝ)| / (2 * |((-(Q * Q') : ℤ) : ℝ)|)
      = ((r1:ℝ) - r2) / 2 := by
    rw [← abs_of_pos hYpos, ← hY', abs_div, abs_mul, abs_two]
  have he1 : -(P * Q') + Q * P' ≠ 0 := by
    intro h0
    have : (((-(P * Q') : ℤ) : ℝ) + ((Q * P' : ℤ) : ℝ)) = 0 := by exact_mod_cast h0
    rw [this, zero_div] at hY'
    linarith
  have tx := OMA.Aux308792.limx (P * u' + v * Q') (-(P * Q')) (Q * u' - u * Q') (-(Q * Q'))
    (Q * v' + u * P') (Q * P') hc1
  have ty := OMA.Aux308792.limy (P * u' + v * Q') (-(P * Q')) (Q * u' - u * Q') (-(Q * Q'))
    (Q * v' + u * P') (Q * P') hc1
  rw [hX] at tx
  rw [hY] at ty
  have ex := tx.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < ε / 4 by positivity))
  have ey := ty.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < ε / 4 by positivity))
  have eb1 := OMA.Aux308792.big ((P * u' + v * Q') + (Q * v' + u * P')) (-(P * Q') + Q * P') he1
  have eb2 := OMA.Aux308792.big (Q * u' - u * Q') (-(Q * Q')) hc1
  obtain ⟨k, hkx, hky, hk1, hk2⟩ := (ex.and (ey.and (eb1.and eb2))).exists
  rw [Real.dist_eq] at hkx hky
  refine ⟨(P * u' + v * Q') + k * (-(P * Q')), (P * v' - v * P') + k * (P * P'),
    (Q * u' - u * Q') + k * (-(Q * Q')), (Q * v' + u * P') + k * (Q * P'), ?_, ?_, ?_⟩
  · have : ((P * u' + v * Q') + k * (-(P * Q'))) * ((Q * v' + u * P') + k * (Q * P'))
        - ((P * v' - v * P') + k * (P * P')) * ((Q * u' - u * Q') + k * (-(Q * Q')))
        = (u * P + v * Q) * (u' * P' + v' * Q') := by ring
    rw [this, huv, huv']; rfl
  · have : (P * u' + v * Q') + k * (-(P * Q')) + ((Q * v' + u * P') + k * (Q * P'))
        = ((P * u' + v * Q') + (Q * v' + u * P')) + k * (-(P * Q') + Q * P') := by ring
    rw [this]; exact hk1
  · apply OMA.Aux308792.core _ _ _ _ ?_ ?_ ?_ z0 ε ?_
    · have : ((P * u' + v * Q') + k * (-(P * Q'))) * ((Q * v' + u * P') + k * (Q * P'))
          - ((P * v' - v * P') + k * (P * P')) * ((Q * u' - u * Q') + k * (-(Q * Q')))
          = (u * P + v * Q) * (u' * P' + v' * Q') := by ring
      rw [this, huv, huv']; rfl
    · have : (P * u' + v * Q') + k * (-(P * Q')) + ((Q * v' + u * P') + k * (Q * P'))
          = ((P * u' + v * Q') + (Q * v' + u * P')) + k * (-(P * Q') + Q * P') := by ring
      rw [this]; exact hk1
    · intro h0
      rw [h0] at hk2
      simp at hk2
    · have a1 := abs_lt.mp hkx
      have a2 := abs_lt.mp hky
      have b1 : |(((P * u' + v * Q' + (k:ℤ) * (-(P * Q')) : ℤ) : ℝ)
          - ((Q * v' + u * P' + (k:ℤ) * (Q * P') : ℤ) : ℝ))
          / (2 * ((Q * u' - u * Q' + (k:ℤ) * (-(Q * Q')) : ℤ) : ℝ)) - z0.re| < ε / 2 := by
        rw [abs_lt]; constructor <;> linarith [a1.1, a1.2]
      have b2 : |Real.sqrt ((((P * u' + v * Q' + (k:ℤ) * (-(P * Q')) : ℤ) : ℝ)
          + ((Q * v' + u * P' + (k:ℤ) * (Q * P') : ℤ) : ℝ)) ^ 2 - 4)
          / (2 * |((Q * u' - u * Q' + (k:ℤ) * (-(Q * Q')) : ℤ) : ℝ)|) - z0.im| < ε / 2 := by
        rw [abs_lt]; constructor <;> linarith [a2.1, a2.2]
      linarith
