import OMAStatements.S_mo_284192

open OMA.S_mo_284192
open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Topology

namespace OMA.P_mo_284192

noncomputable local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

lemma section_ok (b : S2) (hb : -1 < b.1.2) : hopf (hopfSection b) = b := by
  unfold hopfSection
  apply Classical.epsilon_spec (p := fun p : S3 => hopf p = b)
  let a := Real.sqrt ((1 + b.1.2) / 2)
  have ha : a ^ 2 = (1 + b.1.2) / 2 := Real.sq_sqrt (by linarith)
  have ha0 : a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  let z : ℂ := ⟨a, 0⟩
  let w : ℂ := ⟨b.1.1.re / (2*a), -b.1.1.im / (2*a)⟩
  have hs := b.property
  rw [Complex.normSq_apply] at hs
  have hz : Complex.normSq z = a^2 := by simp [z, Complex.normSq_apply, pow_two]
  have hw : Complex.normSq w = (1 - b.1.2) / 2 := by
    simp only [w, Complex.normSq_apply]
    field_simp
    nlinarith [ha, hs, congrArg (fun t : ℝ => t * (1-b.1.2)) ha]
  let p : S3 := ⟨(z,w), by dsimp; rw [hz, hw, ha]; ring⟩
  refine ⟨p, Subtype.ext (?_ : (hopf p).val = b.val)⟩
  apply Prod.ext
  · apply Complex.ext <;>
      simp [hopf, p, z, w, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
      field_simp
  · change Complex.normSq z - Complex.normSq w = b.1.2
    rw [hz, hw, ha]
    ring

lemma hopf_rotate (x : Circle) (p : S3) : hopf (rotate x p) = hopf p := by
  apply Subtype.ext
  apply Prod.ext
  · change 2 * ((x : ℂ) * p.1.1) * star ((x : ℂ) * p.1.2) =
      2 * p.1.1 * star p.1.2
    have hx : (x : ℂ) * star (x : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [star_mul]
    calc
      _ = ((x : ℂ) * star (x : ℂ)) * (2 * p.1.1 * star p.1.2) := by ring
      _ = _ := by rw [hx, one_mul]
  · change Complex.normSq ((x : ℂ) * p.1.1) - Complex.normSq ((x : ℂ) * p.1.2) = _
    change Complex.normSq ((x : ℂ) * p.1.1) - Complex.normSq ((x : ℂ) * p.1.2) = Complex.normSq p.1.1 - Complex.normSq p.1.2
    simp [Complex.normSq_mul]

lemma avg_pull (k : S2 → ℝ) (b : S2) (hb : -1 < b.1.2) :
    fiberAverage (k ∘ hopf) b = k b := by
  unfold fiberAverage
  simp only [Function.comp_apply, hopf_rotate, section_ok b hb, integral_const]
  have hm : circleProbability Set.univ = 1 := by
    simpa only [circleProbability, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Circle)))
  simp [Measure.real, hm]

lemma avg_odd (k : S2 → ℝ) :
    fiberAverage (fun p => k (hopf p) * p.1.1.re) = fun _ => 0 := by
  funext b
  unfold fiberAverage
  letI : circleProbability.IsMulLeftInvariant := by unfold circleProbability; infer_instance
  apply integral_eq_zero_of_mul_left_eq_neg (g := -(1 : Circle))
  intro x
  simp only [hopf_rotate]
  simp only [rotate, Circle.coe_mul, Circle.coe_neg, Circle.coe_one,
    neg_one_mul, one_mul, neg_mul, Complex.neg_re, mul_neg]

lemma chart_near : ∀ᶠ u : ℝ × ℝ in 𝓝 0, u.1 ^ 2 + u.2 ^ 2 < 1 := by
  have hc : Continuous (fun u : ℝ × ℝ => u.1^2 + u.2^2) := by fun_prop
  exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num)

lemma chart_re : (fun u => (northChart u).1.1.re) =ᶠ[𝓝 0] (@Prod.fst ℝ ℝ) :=
  chart_near.mono fun u hu => by simp [northChart, le_of_lt hu, northChartOn]

lemma chart_im : (fun u => (northChart u).1.1.im) =ᶠ[𝓝 0] (@Prod.snd ℝ ℝ) :=
  chart_near.mono fun u hu => by simp [northChart, le_of_lt hu, northChartOn]

lemma area_one : northAreaCoefficient = 1 := by
  have hd : DifferentiableAt ℝ (fun u => (northChart u).1) 0 := by
    have he : (fun u => (northChart u).1) =ᶠ[𝓝 0]
        (fun u : ℝ × ℝ => ((u.1 : ℂ) + (u.2 : ℂ) * Complex.I,
          Real.sqrt (1 - (u.1^2 + u.2^2)))) := by
      filter_upwards [chart_near] with u hu
      simp only [northChart, dif_pos (le_of_lt hu), northChartOn]
      congr 1
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    apply DifferentiableAt.congr_of_eventuallyEq _ he
    fun_prop (disch := norm_num)
  let re : (ℂ × ℝ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let im : (ℂ × ℝ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hr : re.comp northTangent = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have h := re.hasFDerivAt.comp (0 : ℝ × ℝ) hd.hasFDerivAt
    unfold northTangent
    rw [← h.fderiv, ← fderiv_fst, ← chart_re.fderiv_eq]
    rfl
  have hi : im.comp northTangent = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h := im.hasFDerivAt.comp (0 : ℝ × ℝ) hd.hasFDerivAt
    unfold northTangent
    rw [← h.fderiv, ← fderiv_snd, ← chart_im.fderiv_eq]
    rfl
  have hr1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hr
  have hr2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hr
  have hi1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hi
  have hi2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hi
  simp [re] at hr1 hr2
  simp [im] at hi1 hi2
  simp [northAreaCoefficient, sphereArea, north, hr1, hr2, hi1, hi2]

end OMA.P_mo_284192

open OMA.P_mo_284192

theorem OMA.solution : type_of% @OMA.S_mo_284192.main := by
  let k : S2 → ℝ := fun b => b.1.1.re
  let l : S2 → ℝ := fun b => b.1.1.im
  refine ⟨k ∘ hopf, l ∘ hopf, fun p => p.1.1.re, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun z => 2*(Complex.reCLM z.1 * Complex.reCLM z.2 + Complex.imCLM z.1 * Complex.imCLM z.2), by fun_prop, ?_⟩
    intro p
    simp [k, hopf, Complex.star_def, Complex.mul_re, Complex.mul_im]
    ring
  · refine ⟨fun z => 2*(Complex.imCLM z.1 * Complex.reCLM z.2 - Complex.reCLM z.1 * Complex.imCLM z.2), by fun_prop, ?_⟩
    intro p
    simp [l, hopf, Complex.star_def, Complex.mul_re, Complex.mul_im]
    ring
  · exact ⟨fun z => Complex.reCLM z.1, by fun_prop, fun _ => rfl⟩
  have hr : northPartial (fiberAverage (k ∘ hopf)) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    unfold northPartial
    rw [← fderiv_fst]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [chart_near] with u hu
    simp only [Function.comp_apply]
    rw [avg_pull k _ (by simp [northChart, dif_pos (le_of_lt hu), northChartOn]
                         linarith [Real.sqrt_nonneg (1-(u.1^2+u.2^2))])]
    simp [k, northChart, dif_pos (le_of_lt hu), northChartOn]
  have hi : northPartial (fiberAverage (l ∘ hopf)) = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    unfold northPartial
    rw [← fderiv_snd]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [chart_near] with u hu
    simp only [Function.comp_apply]
    rw [avg_pull l _ (by simp [northChart, dif_pos (le_of_lt hu), northChartOn]
                         linarith [Real.sqrt_nonneg (1-(u.1^2+u.2^2))])]
    simp [l, northChart, dif_pos (le_of_lt hu), northChartOn]
  have hodd := avg_odd l
  have hh : northPartial (fun _ => 0) = 0 := by
    unfold northPartial
    exact fderiv_const_apply _
  have hp : (l ∘ hopf) sourcePole = 0 := by
    simp [l, hopf, sourcePole]
  have hp' : sourcePole.1.1.re = 1 := by norm_num [sourcePole]
  change liftedBracketAtPole (k ∘ hopf) (fun p => l (hopf p) * p.1.1.re) ≠
    liftedBracketAtPole (k ∘ hopf) (l ∘ hopf) * sourcePole.1.1.re +
      (l ∘ hopf) sourcePole * liftedBracketAtPole (k ∘ hopf) (fun p => p.1.1.re)
  rw [hp, hp', zero_mul, add_zero, mul_one]
  unfold liftedBracketAtPole areaPoissonAtNorth northJacobian
  rw [hodd, hh, hr, hi, area_one]
  norm_num
