import OMAStatements.S_mo_496984

-- Take a circle of radius `R` around `0` that misses `F`. On it, `h t = g(R e^{it}) / (√R e^{it/2})`
-- is continuous with `h² = 1`, so `Re h` is `±1` everywhere; but `h (2π) = - h 0`, and the
-- intermediate value theorem then gives a point where `Re h = 0`.

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_496984.main := by
  rintro ⟨F, g, hg, hsq⟩
  set R : ℝ := 1 + ∑ z ∈ F, ‖z‖ with hRdef
  have hsum : 0 ≤ ∑ z ∈ F, ‖z‖ := Finset.sum_nonneg (fun z _ => norm_nonneg z)
  have hR : 0 < R := by linarith
  let p : ℝ → ℂ := fun t => (R : ℂ) * exp ((t : ℂ) * I)
  have hpn : ∀ t : ℝ, ‖p t‖ = R := by
    intro t
    simp only [p, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_of_pos hR
  have hp : ∀ t : ℝ, p t ∈ (↑F : Set ℂ)ᶜ := by
    intro t hmem
    have hle : ‖p t‖ ≤ ∑ z ∈ F, ‖z‖ :=
      Finset.single_le_sum (f := fun z => ‖z‖) (fun z _ => norm_nonneg z) hmem
    rw [hpn] at hle
    linarith
  have hpc : Continuous p := by fun_prop
  let d : ℝ → ℂ := fun t => ((Real.sqrt R : ℝ) : ℂ) * exp (((t / 2 : ℝ) : ℂ) * I)
  have hdc : Continuous d := by fun_prop
  have hsqrt : ((Real.sqrt R : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 hR).ne'
  have hd0 : ∀ t, d t ≠ 0 := fun t => mul_ne_zero hsqrt (Complex.exp_ne_zero _)
  have hdsq : ∀ t, d t ^ 2 = p t := by
    intro t
    simp only [d, p, mul_pow]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  let h : ℝ → ℂ := fun t => g (p t) / d t
  have hgc : Continuous (fun t => g (p t)) :=
    hg.continuousOn.comp_continuous hpc hp
  have hc : Continuous h := hgc.div hdc hd0
  have hh1 : ∀ t, h t = 1 ∨ h t = -1 := by
    intro t
    have hp0 : p t ≠ 0 := by
      intro h0
      have := hpn t
      rw [h0, norm_zero] at this
      linarith
    have e : h t ^ 2 = 1 := by
      simp only [h, div_pow, hsq _ (hp t), hdsq]
      exact div_self hp0
    have e2 : (h t - 1) * (h t + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e2 with e3 | e3
    · left; linear_combination e3
    · right; linear_combination e3
  have hre : ∀ t, (h t).re = 1 ∨ (h t).re = -1 := by
    intro t
    rcases hh1 t with e | e <;> simp [e]
  have hp2 : p (2 * Real.pi) = p 0 := by
    simp only [p]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  have hd2 : d (2 * Real.pi) = - d 0 := by
    simp only [d]
    have : ((2 * Real.pi / 2 : ℝ) : ℂ) * I = Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    simp
  have hh2 : h (2 * Real.pi) = - h 0 := by
    simp only [h]
    rw [hp2, hd2, div_neg]
  have hrc : Continuous (fun t => (h t).re) := Complex.continuous_re.comp hc
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hzero : ∃ t, (h t).re = 0 := by
    rcases hre 0 with e | e
    · have e' : (h (2 * Real.pi)).re = -1 := by rw [hh2, Complex.neg_re, e]
      have hmem : (0 : ℝ) ∈ Set.Icc ((h (2 * Real.pi)).re) ((h 0).re) := by
        rw [e, e']; constructor <;> norm_num
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' h2pi hrc.continuousOn hmem
      exact ⟨t, ht⟩
    · have e' : (h (2 * Real.pi)).re = 1 := by rw [hh2, Complex.neg_re, e]; norm_num
      have hmem : (0 : ℝ) ∈ Set.Icc ((h 0).re) ((h (2 * Real.pi)).re) := by
        rw [e, e']; constructor <;> norm_num
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc h2pi hrc.continuousOn hmem
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hzero
  rcases hre t with e | e <;> rw [e] at ht <;> norm_num at ht
