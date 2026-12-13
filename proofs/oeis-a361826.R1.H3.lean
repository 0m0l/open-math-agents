import OMAReductions.R_oeis_a361826_R1

-- Step oeis-a361826.R1.H3: on [0, π/2] the equation n cos x = √x has exactly one root.
-- f x = n cos x - √x is continuous and strictly decreasing there, with f 0 = n > 0 and
-- f (π/2) = -√(π/2) ≤ 0, so the intermediate value theorem gives one root and monotonicity
-- rules out a second.

open Real in
theorem OMA.solution : OMA.R_oeis_a361826_R1.H3 := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun x => (n : ℝ) * Real.cos x - Real.sqrt x with hf
  have hcont : ContinuousOn f (Set.Icc 0 (π / 2)) := by
    apply Continuous.continuousOn
    fun_prop
  have hanti : StrictAntiOn f (Set.Icc 0 (π / 2)) := by
    intro a ha b hb hab
    have h1 : Real.cos b < Real.cos a :=
      Real.cos_lt_cos_of_nonneg_of_le_pi ha.1 (by linarith [hb.2]) hab
    have h2 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab.le
    simp only [hf]
    nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc (f (π / 2)) (f 0) := by
    simp only [hf, Real.cos_pi_div_two, Real.cos_zero, Real.sqrt_zero, mul_zero, mul_one, zero_sub,
      sub_zero, Set.mem_Icc]
    exact ⟨by linarith [Real.sqrt_nonneg (π / 2)], hn'.le⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by linarith) hcont h0
  have hset : {x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc 0 (π / 2) = {c} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, hx⟩, hxI⟩
      have hfx : f x = f c := by
        simp only [hf] at hfc ⊢
        linarith
      exact hanti.injOn hxI hc hfx
    · rintro rfl
      refine ⟨⟨hc.1, ?_⟩, hc⟩
      simp only [hf] at hfc
      linarith
  rw [hset, Set.ncard_singleton]
