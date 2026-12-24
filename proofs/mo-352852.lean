import OMAStatements.S_mo_352852

open OMA.S_mo_352852 Filter

namespace OMA.P_mo_352852

theorem index_one (a : ℝ) : neumannIndex a 1 = Real.pi / a := by
  simp [neumannIndex]

theorem ray_limit (a lam c₀ c₁ b : ℝ) (ha : 0 < a)
    (h₂ : 0 ≤ 2 - b) (h₁ : 0 ≤ Real.pi / a - b) :
    Tendsto
      (fun r => |cornerLeadingModel a lam c₀ c₁ r 0 - cornerLeadingModel a lam c₀ c₁ 0 0| /
        r ^ b)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (|-(c₀ * (lam / 4)) * (0 : ℝ) ^ (2 - b) +
        c₁ * (0 : ℝ) ^ (Real.pi / a - b)|)) := by
  have hν : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hc : Continuous (fun r : ℝ =>
      |-(c₀ * (lam / 4)) * r ^ (2 - b) + c₁ * r ^ (Real.pi / a - b)|) :=
    (((Real.continuous_rpow_const h₂).const_mul _).add
      ((Real.continuous_rpow_const h₁).const_mul _)).abs
  refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with r hr
  have hr' : 0 < r := hr
  have hp : 0 < r ^ b := Real.rpow_pos_of_pos hr' _
  simp only [cornerLeadingModel, angularMode, mul_zero, Real.cos_zero, mul_one,
    index_one, radialHelmholtzQuad, Real.zero_rpow hν.ne', zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, mul_one, zero_add, add_zero]
  rw [Real.rpow_sub hr', Real.rpow_sub hr', Real.rpow_two]
  simp only [← mul_div_assoc, ← add_div, abs_div, abs_of_pos hp]
  congr 2 <;> ring

end OMA.P_mo_352852

open OMA.P_mo_352852

theorem OMA.solution : type_of% @OMA.S_mo_352852.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a x y ha hap hy he
    refine ⟨?_, hy⟩
    simp only [hy, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ha hap).ne')
  · intro a k ha
    refine ⟨?_, by simp, ?_, ?_⟩
    · intro θ
      convert (hasDerivAt_const_mul (x := θ) (neumannIndex a k)).cos using 1 <;> first | rfl | ring
    · have h : neumannIndex a k * a = (k : ℝ) * Real.pi := by
        unfold neumannIndex
        field_simp [ha.ne']
      rw [h, Real.sin_nat_mul_pi, mul_zero]
    · intro θ
      have h := ((hasDerivAt_const_mul (x := θ) (neumannIndex a k)).sin).const_mul
        (-neumannIndex a k)
      unfold angularMode
      convert h using 1 <;> first | rfl | ring
  · intro a lam r k ha hr
    let v := neumannIndex a k
    change HasDerivAt (fun s => s ^ v) (v * r ^ (v - 1)) r ∧
      HasDerivAt (fun s => v * s ^ (v - 1)) (v * (v - 1) * r ^ (v - 2)) r ∧
      v * (v - 1) * r ^ (v - 2) + r⁻¹ * (v * r ^ (v - 1)) -
        r⁻¹ ^ 2 * (v ^ 2 * r ^ v) = 0 ∧
      HasDerivAt (radialHelmholtzQuad lam) (-(lam / 2) * r) r ∧
      HasDerivAt (fun s => -(lam / 2) * s) (-(lam / 2)) r ∧
      -(lam / 2) + r⁻¹ * (-(lam / 2) * r) = -lam
    refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'), ?_, ?_, ?_,
      hasDerivAt_const_mul _, ?_⟩
    · have h := (Real.hasDerivAt_rpow_const (x := r) (p := v - 1)
        (Or.inl hr.ne')).const_mul v
      rw [show v - 1 - 1 = v - 2 by ring, ← mul_assoc] at h
      exact h
    · rw [Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_two, Real.rpow_one]
      field_simp [hr.ne']
      <;> ring
    · have h := (((hasDerivAt_id' r).fun_pow 2).const_mul (lam / 4)).const_sub 1
      unfold radialHelmholtzQuad
      convert h using 1 <;> first | rfl | (norm_num <;> ring)
    · field_simp [hr.ne']
      <;> ring
  · have hp := Real.pi_pos
    have hacute : ∀ a : ℝ, 0 < a → a ≤ Real.pi / 2 → optimalExponent a = 2 := by
      intro a ha h
      exact min_eq_left ((le_div_iff₀ ha).2 (by linarith))
    refine ⟨hacute _ (by positivity) (by linarith), hacute, ?_, ?_⟩
    · intro a ha hb
      have hpos : 0 < a := by linarith
      have hlt : Real.pi / a < 2 := (div_lt_iff₀ hpos).2 (by linarith)
      have he : optimalExponent a = Real.pi / a := min_eq_right hlt.le
      exact ⟨he, he ▸ (lt_div_iff₀ hpos).2 (by linarith), he ▸ hlt⟩
    · intro a ha hb
      have hpos : 0 < a := by linarith
      have hlt : Real.pi / a < 1 := (div_lt_iff₀ hpos).2 (by linarith)
      have he : optimalExponent a = Real.pi / a := min_eq_right (by linarith)
      exact ⟨he, he ▸ (lt_div_iff₀ hpos).2 (by linarith), he ▸ hlt⟩
  · have hp := Real.pi_pos
    refine ⟨?_, ?_, ?_⟩
    · intro a lam c₀ c₁ b ha hb
      have h₂ : 0 < 2 - b := sub_pos.mpr (lt_of_lt_of_le hb (min_le_left _ _))
      have h₁ : 0 < Real.pi / a - b := sub_pos.mpr (lt_of_lt_of_le hb (min_le_right _ _))
      simpa only [Real.zero_rpow h₂.ne', Real.zero_rpow h₁.ne', mul_zero, add_zero, abs_zero]
        using ray_limit a lam c₀ c₁ b ha h₂.le h₁.le
    · intro lam c₀ c₁ hlam hc₀
      have ha : 0 < Real.pi / 3 := by positivity
      have h : Real.pi / (Real.pi / 3) = 3 := by field_simp [hp.ne']
      refine ⟨?_, by positivity⟩
      have hl := ray_limit (Real.pi / 3) lam c₀ c₁ 2 ha (by norm_num)
        (by rw [h]; norm_num)
      simpa [h, Real.zero_rpow (by norm_num : (3 : ℝ) - 2 ≠ 0), abs_mul, abs_div,
        abs_of_pos hlam, mul_div_assoc] using hl
    · intro a lam c₀ c₁ ha hc₁
      have hpos : 0 < a := by linarith
      have h₂ : 0 < 2 - Real.pi / a := sub_pos.mpr ((div_lt_iff₀ hpos).2 (by linarith))
      refine ⟨?_, abs_pos.mpr hc₁⟩
      simpa [Real.zero_rpow h₂.ne'] using
        ray_limit a lam c₀ c₁ (Real.pi / a) hpos h₂.le (by simp)
