import OMAStatements.S_arxiv_1803_01082
import Mathlib

-- Problem: Large deviations analysis for the $M/H_2/n + M$ queue in the Halfin-Whitt regime
-- Upstream: formal-conjectures statements/arxiv-1803.01082.lean:0 (declaration OMA.S_arxiv_1803_01082.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082.main := by
  intro a b p c d q θ
  set s : ℝ := Real.sqrt 2 with hs
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hslo : 1.414 < s := by
    rw [hs, Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : s < 1.4143 := by
    rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  -- integral of x^k e^{-rx}
  have hI : ∀ r : ℝ, 0 < r → ∀ k : ℕ,
      (∫ x in Set.Ioi (0:ℝ), x ^ k * Real.exp (-(r * x))) = k.factorial / r ^ (k + 1) := by
    intro r hr k
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ) + 1) (by positivity) hr
    rw [show ((k:ℝ) + 1) - 1 = (k:ℝ) by ring] at h
    have hc : (∫ x in Set.Ioi (0:ℝ), x ^ k * Real.exp (-(r * x))) =
        ∫ x in Set.Ioi (0:ℝ), x ^ (k:ℝ) * Real.exp (-(r * x)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      simp only [Real.rpow_natCast]
    rw [hc, h, Real.Gamma_nat_eq_factorial, show ((k:ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    rw [one_div, inv_pow]
    field_simp
  have hInt : ∀ r : ℝ, 0 < r → ∀ k : ℕ,
      MeasureTheory.Integrable (fun x => x ^ k * Real.exp (-(r * x)))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    intro r hr k
    apply MeasureTheory.Integrable.of_integral_ne_zero
    rw [hI r hr k]
    positivity
  have hM : ∀ (pp r t : ℝ) (k : ℕ), 0 < r → 0 < t →
      OMA.S_arxiv_1803_01082.moment pp r t k =
        pp * r * (k.factorial / r ^ (k + 1)) + (1 - pp) * t * (k.factorial / t ^ (k + 1)) := by
    intro pp r t k hr ht
    unfold OMA.S_arxiv_1803_01082.moment OMA.S_arxiv_1803_01082.momentDensity
    have hf : (fun x : ℝ => pp * (r * (x ^ k * Real.exp (-(r * x)))) +
        (1 - pp) * (t * (x ^ k * Real.exp (-(t * x))))) =
        fun x => (pp * r) * (x ^ k * Real.exp (-(r * x))) +
          ((1 - pp) * t) * (x ^ k * Real.exp (-(t * x))) := by
      funext x; ring
    rw [hf, MeasureTheory.integral_add ((hInt r hr k).const_mul _) ((hInt t ht k).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hI r hr k, hI t ht k]
  have ha : a = (15 - 2 * s) / 31 := rfl
  have hb : b = 2 * s := rfl
  have hp : p = (121 - 32 * s) / 257 := rfl
  have hc : c = (3 - s) / 7 := rfl
  have hd : d = s := rfl
  have hq : q = (7 - 4 * s) / 17 := rfl
  have hθ : θ = 1 / 5 := rfl
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hd0 : 0 < d := by rw [hd]; linarith
  have hia : 1 / a = (15 + 2 * s) / 7 := by
    rw [ha, div_div_eq_mul_div, one_mul, div_eq_div_iff (by linarith) (by norm_num)]
    nlinarith [hs2]
  have hib : 1 / b = s / 4 := by
    rw [hb, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [hs2]
  have hic : 1 / c = 3 + s := by
    rw [hc, div_div_eq_mul_div, one_mul, div_eq_iff (by linarith)]; nlinarith [hs2]
  have hid : 1 / d = s / 2 := by
    rw [hd, div_eq_div_iff (by linarith) (by norm_num)]; nlinarith [hs2]
  have m1 : ∀ (pp r t : ℝ), 0 < r → 0 < t →
      OMA.S_arxiv_1803_01082.moment pp r t 1 = pp * (1 / r) + (1 - pp) * (1 / t) := by
    intro pp r t hr ht
    rw [hM pp r t 1 hr ht]
    have hr' := hr.ne'
    have ht' := ht.ne'
    simp only [Nat.factorial_one, Nat.cast_one]
    field_simp
    all_goals ring
  have m2 : ∀ (pp r t : ℝ), 0 < r → 0 < t →
      OMA.S_arxiv_1803_01082.moment pp r t 2 = 2 * pp * (1 / r) ^ 2 + 2 * (1 - pp) * (1 / t) ^ 2 := by
    intro pp r t hr ht
    rw [hM pp r t 2 hr ht]
    have hr' := hr.ne'
    have ht' := ht.ne'
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    field_simp
    all_goals ring
  refine ⟨by rw [hθ]; norm_num, by rw [hθ, ha]; linarith, by rw [hθ, hb]; linarith,
    by rw [hθ, hc]; linarith, by rw [hθ, hd]; linarith, by rw [hp]; linarith,
    by rw [hp]; linarith, by rw [hq]; linarith, by rw [hq]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m1 p a b ha0 hb0, hia, hib, hp]; linear_combination (-8/1799 : ℝ) * hs2
  · rw [m1 q c d hc0 hd0, hic, hid, hq]; linear_combination (-2/17 : ℝ) * hs2
  · rw [m2 p a b ha0 hb0, hia, hib, hp]
    linear_combination ((-60/12593 : ℝ) * s + (-2039/12593 : ℝ)) * hs2
  · rw [m2 q c d hc0 hd0, hic, hid, hq]
    linear_combination ((-6/17 : ℝ) * s + (-29/17 : ℝ)) * hs2
  · unfold OMA.S_arxiv_1803_01082.rateFormula
    have hab : a * b = (30 * s - 8) / 31 := by rw [ha, hb]; nlinarith [hs2]
    have hcd : c * d = (3 * s - 2) / 7 := by rw [hc, hd]; nlinarith [hs2]
    rw [hab, hcd, ha, hb, hc, hd, hθ]
    intro heq
    have hD1 : 0 < 2 * (1 / 5 + (15 - 2 * s) / 31 + 2 * s - 1) := by linarith
    have hD2 : 0 < 2 * (1 / 5 + (3 - s) / 7 + s - 1) := by linarith
    rw [div_eq_div_iff hD1.ne' hD2.ne'] at heq
    have hlin : (-12 - 234 * s) / 5425 = 0 := by linear_combination heq
    linarith

