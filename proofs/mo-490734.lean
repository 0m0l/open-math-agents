import OMAStatements.S_mo_490734
import Mathlib

-- Credit: @pankajarm
open OMA.S_mo_490734 in
theorem OMA.solution : type_of% @OMA.S_mo_490734.main := by
  refine ⟨?_, ?_⟩
  · have hdt : ∀ t x : ℝ, deriv (fun s => Real.sin s * Real.sin x) t = Real.cos t * Real.sin x := by
      intro t x
      exact ((Real.hasDerivAt_sin t).mul_const (Real.sin x)).deriv
    have hdx : ∀ t : ℝ, deriv (fun y => Real.sin t * Real.sin y) = fun y => Real.sin t * Real.cos y := by
      intro t; funext y
      exact ((Real.hasDerivAt_sin y).const_mul (Real.sin t)).deriv
    have hdxx : ∀ t y : ℝ, deriv (fun y => Real.sin t * Real.cos y) y = -(Real.sin t * Real.sin y) := by
      intro t y
      have := ((Real.hasDerivAt_cos y).const_mul (Real.sin t)).deriv
      rw [this]; ring
    refine ⟨1, fun t x => Real.sin t * Real.sin x, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      fun t x => Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x), one_pos, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, fun t x => ?_⟩
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one t, Real.abs_sin_le_one x, abs_nonneg (Real.sin t),
        abs_nonneg (Real.sin x)]
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · exact ⟨0, fun _ _ => by simp⟩
    · refine ⟨2, fun t x => ?_⟩
      have h1 := Real.abs_cos_le_one t
      have h2 := Real.abs_sin_le_one x
      have h3 := Real.abs_sin_le_one t
      calc |Real.cos t * Real.sin x + 1 / 2 * (Real.sin t * Real.sin x)|
          ≤ |Real.cos t * Real.sin x| + |1 / 2 * (Real.sin t * Real.sin x)| := abs_add_le _ _
        _ ≤ 2 := by
          rw [abs_mul, abs_mul, abs_mul]
          norm_num
          nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · exact ((Real.hasDerivAt_sin t).mul_const (Real.sin x)).differentiableAt
      · exact ((Real.hasDerivAt_sin x).const_mul (Real.sin t)).differentiableAt
      · rw [hdx t]
        exact ((Real.hasDerivAt_cos x).const_mul (Real.sin t)).differentiableAt
    · intro t x
      simp only
      rw [hdt, hdx t, hdxx]
      ring
    · intro t x
      simp [Real.sin_neg]
      try ring
    · intro t x
      refine ⟨differentiableAt_const _, ?_⟩
      simp only [zero_mul, deriv_const]
      rw [hdt, hdx t, hdxx]
      ring
    · intro h
      have := h 0 (Real.pi / 2) le_rfl (by positivity) 1
        ⟨![-(Real.pi / 2), Real.pi / 2], by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all <;> linarith [Real.pi_pos],
          by
            intro i
            fin_cases i
            simp [Real.sin_neg]⟩
      obtain ⟨y, _, hy⟩ := this
      have := hy 0
      simp at this
  · intro σ u a b c hσ ha hb hcl heq ⟨K, hK⟩ hhom
    obtain ⟨M, hM⟩ := hb
    apply hhom (fun t x => if u t x = 0 then b t x else b t x + c t x / u t x)
    · refine ⟨M + |K|, fun t x => ?_⟩
      show |(if u t x = 0 then b t x else b t x + c t x / u t x)| ≤ M + |K|
      split_ifs with h0
      · have := hM t x
        linarith [abs_nonneg K]
      · have hu : 0 < |u t x| := abs_pos.mpr h0
        have hcu : |c t x / u t x| ≤ |K| := by
          rw [abs_div, div_le_iff₀ hu]
          exact (hK t x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) hu.le)
        calc |b t x + c t x / u t x| ≤ |b t x| + |c t x / u t x| := abs_add_le _ _
          _ ≤ M + |K| := add_le_add (hM t x) hcu
    · intro t x
      rw [heq t x]
      show _ = _ + (if u t x = 0 then b t x else b t x + c t x / u t x) * u t x + 0
      split_ifs with h0
      · have : c t x = 0 := by
          have := hK t x
          rw [h0, abs_zero, mul_zero] at this
          exact abs_nonpos_iff.mp this
        rw [this, h0]
      · field_simp
        ring
