import OMAStatements.S_mo_181878

-- Credit: @labachevskij
/-! A rare upper tail carries a fixed fraction of the exponential martingale mass. -/
open Real in
open MeasureTheory in
open ProbabilityTheory in
open Filter in
open scoped NNReal ENNReal Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181878.main) := by
  have a (r : ℝ≥0) (c : ℝ) :
      HasSum (fun n : ℕ => exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * exp (c * n))
        (exp ((r : ℝ) * (exp c - 1))) := by
    have h := (hasSum_one_poissonMeasure (r * (exp c).toNNReal)).mul_left
      (exp ((r : ℝ) * (exp c - 1)))
    rw [mul_one] at h
    have hc : (((exp c).toNNReal : ℝ≥0) : ℝ) = exp c :=
      coe_toNNReal _ (exp_pos c).le
    have hfun : (fun n : ℕ => exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * exp (c * n)) =
        fun n : ℕ => exp ((r : ℝ) * (exp c - 1)) *
          (exp (-((r * (exp c).toNNReal : ℝ≥0) : ℝ)) *
            ((r * (exp c).toNNReal : ℝ≥0) : ℝ) ^ n / (n ! : ℝ)) := by
      funext n
      have h1 : exp (-(r : ℝ)) =
          exp ((r : ℝ) * (exp c - 1)) * exp (-((r : ℝ) * exp c)) := by
        rw [← exp_add]; congr 1; ring
      have h2 : exp (c * (n : ℝ)) = exp c ^ n := by
        rw [mul_comm, exp_nat_mul]
      rw [NNReal.coe_mul, hc, mul_pow, h1, h2]
      ring
    rw [hfun]
    exact h
  have b (r : ℝ≥0) (c : ℝ) :
      Integrable (fun n : ℕ => exp (c * n)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine (a r c).summable.congr fun n => ?_
    rw [norm_of_nonneg (exp_pos _).le]
  have d (r : ℝ≥0) (c : ℝ) :
      ∫ n : ℕ, exp (c * n) ∂(poissonMeasure r) = exp ((r : ℝ) * (exp c - 1)) := by
    rw [integral_poissonMeasure' (b r c)]
    simpa only [smul_eq_mul] using (a r c).tsum_eq
  have e {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x := by
    rw [exp_neg, one_div]
    exact inv_anti₀ hx (by linarith [add_one_le_exp x])
  have i : exp (1 / 2 : ℝ) < 33 / 20 := by
    have h1 := exp_one_lt_d9
    have h2 : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by
      rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  let g (r : ℝ≥0) (k : ℕ) : ℝ :=
    exp ((k : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (exp 1 - 1))
  let A (r : ℝ≥0) : Set ℕ := {k | exp (3 / 4 * (r : ℝ)) ≤ exp (1 / 2 * (k : ℝ))}
  have j (r : ℝ≥0) :
      g r = fun k : ℕ => exp (-((r : ℝ) * (exp 1 - 1))) * exp (1 * (k : ℝ)) := by
    ext k
    unfold g; rw [← exp_add]; congr 1; push_cast; ring
  have l (r : ℝ≥0) : Integrable (g r) (poissonMeasure r) := by
    rw [j]; exact (b r 1).const_mul _
  have m (r : ℝ≥0) : ∫ k, g r k ∂(poissonMeasure r) = 1 := by
    rw [j, integral_const_mul, d, ← exp_add]
    simp
  have o (r : ℝ≥0) (hr : 0 < (r : ℝ)) : (poissonMeasure r).real (A r) ≤ 10 / (r : ℝ) := by
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := poissonMeasure r)
      (f := fun k : ℕ => exp (1 / 2 * (k : ℝ)))
      (Eventually.of_forall fun k => (exp_pos _).le) (b r (1 / 2))
      (exp (3 / 4 * (r : ℝ)))
    rw [d] at hm
    have hA : (poissonMeasure r).real (A r) ≤
        exp ((r : ℝ) * (exp (1 / 2) - 1)) * exp (-(3 / 4 * (r : ℝ))) := by
      have hpos := exp_pos (3 / 4 * (r : ℝ))
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hm
    rw [← exp_add] at hA
    refine hA.trans (le_trans (exp_le_exp.mpr ?_) ((e (x := (r : ℝ) / 10) (by positivity)).trans (by rw [one_div_div])))
    nlinarith [i]
  have p (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
      ∫ k in (A r)ᶜ, g r k ∂(poissonMeasure r) ≤ 5 / (r : ℝ) := by
    have hA : MeasurableSet (A r) := .of_discrete
    have h1 : ∫ k in (A r)ᶜ, g r k ∂(poissonMeasure r) ≤
        ∫ _k in (A r)ᶜ, exp (-((r : ℝ) / 5)) ∂(poissonMeasure r) := by
      refine setIntegral_mono_on (l r).integrableOn
        (integrableOn_const (measure_ne_top _ _)) hA.compl fun k hk => ?_
      have hk' : (1 / 2 * (k : ℝ)) < 3 / 4 * (r : ℝ) := by
        have : ¬ exp (3 / 4 * (r : ℝ)) ≤ exp (1 / 2 * (k : ℝ)) := hk
        rwa [not_le, exp_lt_exp] at this
      unfold g
      apply exp_le_exp.mpr
      have he := exp_one_gt_d9
      push_cast
      nlinarith
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : (poissonMeasure r).real (A r)ᶜ ≤ 1 := measureReal_le_one
    have h3 : exp (-((r : ℝ) / 5)) ≤ 5 / (r : ℝ) :=
      (e (x := (r : ℝ) / 5) (by positivity)).trans (by rw [one_div_div])
    have h4 : 0 ≤ exp (-((r : ℝ) / 5)) := (exp_pos _).le
    have h5 : 0 ≤ (poissonMeasure r).real (A r)ᶜ := measureReal_nonneg
    nlinarith
  have q (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
      1 - 5 / (r : ℝ) ≤ ∫ k in A r, g r k ∂(poissonMeasure r) := by
    have hA : MeasurableSet (A r) := .of_discrete
    have h := integral_add_compl hA (l r)
    rw [m] at h
    linarith [p r hr]

  intro hmain
  have hUI := hmain (ℝ≥0 → ℕ) (Measure.infinitePi (poissonMeasure)) 1 one_pos
    (fun t ω => ω t) (fun t => measurable_pi_apply t)
    (fun t => by rw [one_mul]; exact Measure.infinitePi_map_eval (poissonMeasure) t)
  obtain ⟨δ, hδ, hδs⟩ := hUI.2.1 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr0 : (0 : ℝ) ≤ 10 / δ + 20 := by positivity
  set r : ℝ≥0 := ⟨10 / δ + 20, hr0⟩ with hrdef
  have hrval : (r : ℝ) = 10 / δ + 20 := rfl
  have hrpos : 0 < (r : ℝ) := by rw [hrval]; positivity
  have hA : MeasurableSet (A r) := .of_discrete
  have hNr : Measurable (fun ω : ℝ≥0 → ℕ => ω r) := measurable_pi_apply r
  have hmap : (Measure.infinitePi (poissonMeasure)).map (fun ω => ω r) =
      poissonMeasure r := Measure.infinitePi_map_eval (poissonMeasure) r

  have hsmall : (Measure.infinitePi (poissonMeasure)) ((fun ω => ω r) ⁻¹' A r) ≤
      ENNReal.ofReal δ := by
    rw [← Measure.map_apply hNr hA, hmap, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((o r hrpos).trans ?_)
    rw [hrval, div_le_iff₀ (by positivity)]
    have : δ * (10 / δ) = 10 := by field_simp
    nlinarith
  have hle := hδs r _ (hNr hA) hsmall

  have hind : ((fun ω : ℝ≥0 → ℕ => ω r) ⁻¹' A r).indicator
      (fun ω : ℝ≥0 → ℕ => exp (((ω r : ℕ) : ℝ) - ((1 : ℝ≥0) : ℝ) * (r : ℝ) * (exp 1 - 1))) =
      (A r).indicator (g r) ∘ (fun ω : ℝ≥0 → ℕ => ω r) := by
    funext ω
    change ((fun ω : ℝ≥0 → ℕ => ω r) ⁻¹' A r).indicator (g r ∘ fun ω : ℝ≥0 → ℕ => ω r) ω = _
    rw [Set.indicator_comp_right]
    rfl
  have hgi : Integrable ((A r).indicator (g r)) (poissonMeasure r) :=
    (l r).indicator hA
  rw [hind, ← eLpNorm_map_measure (by rw [hmap]; exact hgi.aestronglyMeasurable) hNr.aemeasurable,
    hmap, eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hgi] at hle
  have hnorm : (fun k => ‖(A r).indicator (g r) k‖) = (A r).indicator (g r) := by
    funext k
    exact norm_of_nonneg (Set.indicator_nonneg (fun k _ => (exp_pos _).le) k)
  rw [hnorm, integral_indicator hA, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  have hge := q r hrpos
  have h5 : 5 / (r : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hrpos, hrval]
    have : 0 < 10 / δ := by positivity
    linarith
  linarith
