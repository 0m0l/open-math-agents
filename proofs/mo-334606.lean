import OMAStatements.S_mo_334606

open OMA.S_mo_334606 Complex Filter Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334606.main) := by
  intro h
  obtain ⟨A, hA⟩ := h 1 zero_lt_one
  have hAx (x : ℝ) : numerator 1 x = combination (thetaAtZero 1) A 1 x := by simpa using hA (x : ℂ)
  let fac (z : ℂ) := exp (-(Real.pi : ℂ) * I * (I + 2 * z))
  have hθ1 (z : ℂ) : theta (z + 1) = theta z := jacobiTheta₂_add_left z I
  have hθI (z : ℂ) : theta (z + I) = fac z * theta z := jacobiTheta₂_add_left' z I
  have hφI (z : ℂ) : phi (z + I) = -fac z * phi z := by
    unfold phi; rw [show z + I + (1 + I) / 2 = (z + (1 + I) / 2) + I by ring, hθI]
    dsimp [fac]; rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; congr 1
    rw [show -I * exp (-(Real.pi : ℂ) / 4 + I * Real.pi * (z + I)) * exp (-(Real.pi : ℂ) * I * (I + 2 * (z + (1 + I) / 2))) =
      -I * (exp (-(Real.pi : ℂ) / 4 + I * Real.pi * (z + I)) * exp (-(Real.pi : ℂ) * I * (I + 2 * (z + (1 + I) / 2)))) by ring,
      ← exp_add, show -(Real.pi : ℂ) / 4 + I * Real.pi * (z + I) + -(Real.pi : ℂ) * I * (I + 2 * (z + (1 + I) / 2)) =
      -(Real.pi : ℂ) * I * (I + 2 * z) + (-(Real.pi : ℂ) / 4 + I * Real.pi * z) + -(Real.pi * I) by ring,
      exp_add, exp_add, exp_neg, exp_pi_mul_I]; ring
  have hnr (z : ℝ) : numerator 1 z = numerator 1 0 := by
    let f (x : ℝ) := Complex.log (theta x)
    have hp : Function.Periodic f 1 := fun x => by simp [f, ofReal_add, hθ1]
    have he : (∫ x in (0 : ℝ)..1, f (z + x)) = ∫ x in (0 : ℝ)..1, f x := by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
      simpa only [zero_add] using hp.intervalIntegral_add_eq z 0
    unfold numerator; simp only [zero_add, ← ofReal_add]; exact congrArg (fun u => exp (2 / 1 * u)) he
  have hdiff : Differentiable ℂ (combination (thetaAtZero 1) A 1) := by
    have hθ : Differentiable ℂ theta := fun z => differentiableAt_jacobiTheta₂_fst z (by simp)
    have hφ : Differentiable ℂ phi := by unfold phi; fun_prop (disch := assumption)
    unfold combination; fun_prop (disch := assumption)
  have heq : combination (thetaAtZero 1) A 1 = fun _ => numerator 1 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hdiff.analyticAt z) analyticOnNhd_const (z₀ := (0 : ℂ)) ?_
    have hs : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Function.comp_def] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]; positivity)
    exact hs.frequently (Eventually.of_forall fun n => (hAx _).symm.trans (hnr _)).frequently
  have hfac1 : fac 1 = fac 0 := by
    dsimp [fac]; rw [show -(Real.pi : ℂ) * I * (I + 2 * 1) = -(Real.pi : ℂ) * I * (I + 2 * 0) + -(2 * Real.pi * I) by ring,
      exp_add, exp_neg, exp_two_pi_mul_I]; ring
  have hI : combination (thetaAtZero 1) A 1 I = fac 0 ^ 2 * combination (thetaAtZero 1) A 1 0 := by
    unfold combination; rw [show I = 0 + I by ring, show 0 + I + (1 : ℂ) = 1 + I by ring,
      hθI, hθI, hφI, hφI, hfac1, show (0 : ℂ) + 1 = 1 by ring]; ring
  rw [heq] at hI
  have hn : numerator 1 0 ≠ 0 := exp_ne_zero _; have hf : fac 0 ^ 2 = 1 := mul_right_cancel₀ hn (by simpa only [one_mul] using hI.symm)
  have hg : fac 0 = exp (Real.pi : ℂ) := by dsimp [fac]; rw [mul_zero, add_zero, mul_assoc, I_mul_I]; ring_nf
  rw [hg, ← exp_nat_mul] at hf
  have hre : exp (2 * (Real.pi : ℂ)) = ((Real.exp (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_exp]
  rw [show (↑(2 : ℕ) : ℂ) * Real.pi = 2 * (Real.pi : ℂ) by norm_num, hre, ← ofReal_one] at hf
  exact (Real.one_lt_exp_iff.2 (by positivity : 0 < 2 * Real.pi)).ne' (ofReal_injective hf)
