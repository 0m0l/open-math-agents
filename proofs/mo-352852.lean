import OMAStatements.S_mo_352852

namespace OMA.S_mo_352852.Helpers

private lemma acute_exponent {θ : ℝ} (hθ : 0 < θ) (h : θ ≤ Real.pi / 2) :
    optimalExponent θ = 2 := by
  apply min_eq_left
  apply (le_div_iff₀ hθ).2
  linarith

private lemma index_lt_two {θ : ℝ} (h : Real.pi / 2 < θ) :
    Real.pi / θ < 2 := by
  have hθ : 0 < θ := by linarith [Real.pi_pos]
  apply (div_lt_iff₀ hθ).2
  linarith

private lemma ray_quotient {θ lam c₀ c₁ α r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    |cornerLeadingModel θ lam c₀ c₁ r 0 - cornerLeadingModel θ lam c₀ c₁ 0 0| / r ^ α =
      |-(c₀ * (lam / 4)) * r ^ (2 - α) + c₁ * r ^ (Real.pi / θ - α)| := by
  have hν : Real.pi / θ ≠ 0 := (div_pos Real.pi_pos hθ).ne'
  have hdiff :
      cornerLeadingModel θ lam c₀ c₁ r 0 - cornerLeadingModel θ lam c₀ c₁ 0 0 =
        -(c₀ * (lam / 4)) * r ^ (2 : ℝ) + c₁ * r ^ (Real.pi / θ) := by
    rw [Real.rpow_two]
    simp [cornerLeadingModel, radialHelmholtzQuad, angularMode, neumannIndex, Real.zero_rpow hν]
    ring
  rw [hdiff, ← abs_of_pos (Real.rpow_pos_of_pos hr α), ← abs_div]
  simp only [add_div, mul_div_assoc, ← Real.rpow_sub hr]

private lemma ray_limit {θ lam c₀ c₁ α : ℝ} (hθ : 0 < θ)
    (h₂ : α ≤ 2) (hν : α ≤ Real.pi / θ) :
    Filter.Tendsto
      (fun r => |cornerLeadingModel θ lam c₀ c₁ r 0 - cornerLeadingModel θ lam c₀ c₁ 0 0| /
        r ^ α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (|-(c₀ * (lam / 4)) * (0 : ℝ) ^ (2 - α) +
        c₁ * (0 : ℝ) ^ (Real.pi / θ - α)|)) := by
  have hc : Continuous (fun r : ℝ =>
      |-(c₀ * (lam / 4)) * r ^ (2 - α) + c₁ * r ^ (Real.pi / θ - α)|) :=
    ((continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr h₂))).add
      (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hν)))).abs
  refine hc.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (ray_quotient hθ hr).symm

end OMA.S_mo_352852.Helpers

open OMA.S_mo_352852 OMA.S_mo_352852.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_352852.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ v₁ v₂ hθ hπ hv₂ h
    subst v₂
    simp only [mul_zero, add_zero, mul_eq_zero] at h
    exact ⟨h.resolve_left (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ hπ).ne'), rfl⟩
  · intro θ k hθ
    have hlin (t : ℝ) : HasDerivAt (fun s => neumannIndex θ k * s) (neumannIndex θ k) t := by
      simpa using (hasDerivAt_id t).const_mul (neumannIndex θ k)
    refine ⟨?_, by simp, ?_, ?_⟩
    · intro t
      have he : -Real.sin (neumannIndex θ k * t) * neumannIndex θ k =
          -neumannIndex θ k * Real.sin (neumannIndex θ k * t) := by ring
      rw [← he]
      exact (Real.hasDerivAt_cos (neumannIndex θ k * t)).comp t (hlin t)
    · have h : neumannIndex θ k * θ = (k : ℝ) * Real.pi := by
        simp [neumannIndex, hθ.ne']
      rw [h, Real.sin_nat_mul_pi, mul_zero]
    · intro t
      have hs : HasDerivAt (fun s => Real.sin (neumannIndex θ k * s))
          (Real.cos (neumannIndex θ k * t) * neumannIndex θ k) t :=
        (Real.hasDerivAt_sin (neumannIndex θ k * t)).comp t (hlin t)
      have he : -neumannIndex θ k * (Real.cos (neumannIndex θ k * t) * neumannIndex θ k) =
          -(neumannIndex θ k) ^ 2 * angularMode θ k t := by
        unfold angularMode
        ring
      rw [← he]
      exact hs.const_mul (-neumannIndex θ k)
  · intro θ lam r k _ hr
    let ν := neumannIndex θ k
    have hr₀ := hr.ne'
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr₀), ?_, ?_, ?_, ?_, ?_⟩
    · have he : ν - 1 - 1 = ν - 2 := by ring
      have hd := (Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hr₀)).const_mul ν
      rw [he, ← mul_assoc] at hd
      exact hd
    · change ν * (ν - 1) * r ^ (ν - 2) + r⁻¹ * (ν * r ^ (ν - 1)) -
        r⁻¹ ^ 2 * (ν ^ 2 * r ^ ν) = 0
      rw [Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_one, Real.rpow_two]
      field_simp [hr₀] <;> ring
    · have hs : HasDerivAt (fun s : ℝ => s ^ (2 : ℕ)) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have he : (0 : ℝ) - lam / 4 * (2 * r) = -(lam / 2) * r := by ring
      rw [← he]
      exact (hasDerivAt_const r (1 : ℝ)).sub (hs.const_mul (lam / 4))
    · simpa using (hasDerivAt_id r).const_mul (-(lam / 2))
    · field_simp [hr₀] <;> ring
  · refine ⟨acute_exponent (by positivity) (by linarith [Real.pi_pos]),
        fun _ => acute_exponent, ?_, ?_⟩
    · intro θ h₁ h₂
      have hθ : 0 < θ := by linarith [Real.pi_pos]
      have hlt := index_lt_two h₁
      have he : optimalExponent θ = Real.pi / θ := min_eq_right hlt.le
      refine ⟨he, ?_, he ▸ hlt⟩
      rw [he, lt_div_iff₀ hθ, one_mul]
      exact h₂
    · intro θ h₁ h₂
      have hθ : 0 < θ := by linarith [Real.pi_pos]
      have hlt : Real.pi / θ < 1 := (div_lt_iff₀ hθ).2 (by simpa using h₁)
      have he : optimalExponent θ = Real.pi / θ := min_eq_right (by linarith)
      refine ⟨he, ?_, he ▸ hlt⟩
      rw [he, lt_div_iff₀ hθ]
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro θ lam c₀ c₁ α hθ hα
      have h₂ : α < 2 := hα.trans_le (min_le_left _ _)
      have hν : α < Real.pi / θ := hα.trans_le (min_le_right _ _)
      simpa [Real.zero_rpow (sub_pos.mpr h₂).ne', Real.zero_rpow (sub_pos.mpr hν).ne'] using
        (ray_limit (lam := lam) (c₀ := c₀) (c₁ := c₁) hθ h₂.le hν.le)
    · intro lam c₀ c₁ hlam hc₀
      refine ⟨?_, by positivity⟩
      have hθ : 0 < Real.pi / 3 := by positivity
      have hν : Real.pi / (Real.pi / 3) = 3 := by
        field_simp [Real.pi_pos.ne']
      have h₂ : (2 : ℝ) < Real.pi / (Real.pi / 3) := by rw [hν]; norm_num
      simpa only [sub_self, Real.rpow_zero, mul_one, Real.zero_rpow (sub_pos.mpr h₂).ne',
        mul_zero, add_zero, abs_neg, abs_mul, abs_of_pos (show 0 < lam / 4 by positivity),
        mul_div_assoc] using
        (ray_limit (lam := lam) (c₀ := c₀) (c₁ := c₁) hθ le_rfl h₂.le)
    · intro θ lam c₀ c₁ h hc₁
      have hθ : 0 < θ := by linarith [Real.pi_pos]
      have h₂ := index_lt_two h
      refine ⟨?_, abs_pos.mpr hc₁⟩
      simpa [Real.zero_rpow (sub_pos.mpr h₂).ne'] using
        (ray_limit (lam := lam) (c₀ := c₀) (c₁ := c₁) hθ h₂.le le_rfl)
