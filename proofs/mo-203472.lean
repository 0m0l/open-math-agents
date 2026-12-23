import OMAStatements.S_mo_203472

private lemma guillemin_radial_dist (lam a b : ℝ) (ha : lam < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.sqrt (1 / (2 * (x - lam))) =
      Real.sqrt (2 * (b - lam)) - Real.sqrt (2 * (a - lam)) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.sqrt (2 * (t - lam))) (Real.sqrt (1 / (2 * (x - lam)))) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x - lam := by linarith [hx.1]
    have h2pos : 0 < 2 * (x - lam) := by linarith
    have hinner : HasDerivAt (fun t => 2 * (t - lam)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const lam).const_mul 2
    have hsqrt : HasDerivAt (fun t => Real.sqrt (2 * (t - lam)))
        (2 / (2 * Real.sqrt (2 * (x - lam)))) x :=
      hinner.sqrt (ne_of_gt h2pos)
    convert hsqrt using 1
    rw [Real.sqrt_div (by positivity), Real.sqrt_one]
    field_simp
  have hcont : ContinuousOn (fun x => Real.sqrt (1 / (2 * (x - lam)))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.sqrt ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_id.sub continuousOn_const).const_mul 2
    · intro x hx
      have : 0 < x - lam := by linarith [hx.1]
      positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

theorem OMA.solution : type_of% @OMA.S_mo_203472.main := by
  intro lam a ha
  refine ⟨fun b hab => guillemin_radial_dist lam a b ha hab, fun M => ?_⟩
  let C : ℝ := max (M + Real.sqrt (2 * (a - lam)) + 1) (Real.sqrt (2 * (a - lam)) + 1)
  have hCpos : 0 < C := by
    have : 0 ≤ Real.sqrt (2 * (a - lam)) := Real.sqrt_nonneg _
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let b : ℝ := lam + C ^ 2 / 2
  have hab : a ≤ b := by
    have h1 : Real.sqrt (2 * (a - lam)) < C :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : 2 * (a - lam) < C ^ 2 := by
      have hsq : Real.sqrt (2 * (a - lam)) ^ 2 < C ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (a - lam))]) h1
      rwa [Real.sq_sqrt (by linarith)] at hsq
    dsimp only [b]
    linarith
  refine ⟨b, hab, ?_⟩
  rw [guillemin_radial_dist lam a b ha hab]
  have hb : 2 * (b - lam) = C ^ 2 := by dsimp only [b]; ring
  rw [hb, Real.sqrt_sq (le_of_lt hCpos)]
  have hMC : M + Real.sqrt (2 * (a - lam)) + 1 ≤ C := le_max_left _ _
  linarith
