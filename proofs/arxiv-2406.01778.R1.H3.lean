import OMAReductions.R_arxiv_2406_01778_R1

-- Step arxiv-2406.01778.R1.H3
-- Credit: @mikkolaaks0
-- Smooth the positive part in the value variable of the torsion parabola.
-- The derivative multiplier stays in [0,1] and the pointwise loss is at most 2δ.

open MeasureTheory Set
open scoped ContDiff

namespace TorsionCutoff

private theorem smooth_ramp {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, t ≤ δ → F t = 0) ∧
      (∀ t, t - 2 * δ ≤ F t) ∧ (∀ t, 0 ≤ deriv F t ∧ deriv F t ≤ 1) ∧
      (∀ t, 2 * δ ≤ t → deriv F t = 1) := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ) / δ)
  let F : ℝ → ℝ := fun t => ∫ x in δ..t, s x
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp
    ((contDiff_fun_id.sub contDiff_const).div_const δ)
  have hD (t : ℝ) : HasDerivAt F (s t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have hF : deriv F = s := funext fun t => (hD t).deriv
  have hzero (t : ℝ) (ht : t ≤ δ) : F t = 0 := by
    calc
      F t = ∫ _ in δ..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_ge ht] at hx
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hδ.le)
      _ = 0 := intervalIntegral.integral_zero
  have hone (t : ℝ) (ht : 2 * δ ≤ t) : s t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, hF.symm ▸ hs⟩,
    hzero, ?_, ?_, ?_⟩
  · intro t
    have hnn (u : ℝ) (hu : δ ≤ u) : 0 ≤ F u :=
      intervalIntegral.integral_nonneg_of_forall hu (fun _ => Real.smoothTransition.nonneg _)
    by_cases h : t ≤ δ
    · rw [hzero t h]
      linarith
    by_cases h' : t ≤ 2 * δ
    · linarith [hnn t (by linarith)]
    have hlast : (∫ x in (2 * δ)..t, s x) = t - 2 * δ := by
      calc
        _ = ∫ _ in (2 * δ)..t, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le (le_of_not_ge h')] at hx
          exact hone x hx.1
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hadd : F (2 * δ) + (∫ x in (2 * δ)..t, s x) = F t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hs.continuous.intervalIntegrable _ _) (hs.continuous.intervalIntegrable _ _)
    linarith [hnn (2 * δ) (by linarith)]
  · rw [hF]
    exact fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rwa [hF]

private theorem mass_model (δ : ℝ) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) - 2 * δ) = 1 / 6 - 2 * δ := by
  let A : ℝ → ℝ := fun x => x ^ 2 / 2 - x ^ 3 / 3 - 2 * δ * x
  have h (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt A (x * (1 - x) - 2 * δ) x := by
    have dx := hasDerivAt_id' x
    refine ((((dx.pow 2).div_const 2).sub ((dx.pow 3).div_const 3)).sub
      (dx.const_mul (2 * δ))).congr_deriv ?_
    ring
  have hc : Continuous (fun x : ℝ => x * (1 - x) - 2 * δ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  dsimp [A]
  ring

private theorem energy_model :
    (∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ 2) = 1 / 3 := by
  let B : ℝ → ℝ := fun x => x - 2 * x ^ 2 + 4 / 3 * x ^ 3
  have h (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt B ((1 - 2 * x) ^ 2) x := by
    have dx := hasDerivAt_id' x
    refine ((dx.sub ((dx.pow 2).const_mul 2)).add
      ((dx.pow 3).const_mul (4 / 3))).congr_deriv ?_
    ring
  have hc : Continuous (fun x : ℝ => (1 - 2 * x) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  dsimp [B]
  ring

private theorem torsion_estimates {g : ℝ → ℝ} {δ : ℝ}
    (hg : ContDiff ℝ ∞ g) (ht : tsupport g ⊆ Ioo 0 1)
    (hm : ∀ x, x * (1 - x) - 2 * δ ≤ g x)
    (he : ∀ x, (deriv g x) ^ 2 ≤ (1 - 2 * x) ^ 2) :
    1 / 6 - 2 * δ ≤ (∫ x, g x) ∧ (∫ x, (deriv g x) ^ 2) ≤ 1 / 3 := by
  have hs : tsupport g ⊆ Ioc 0 1 := ht.trans Ioo_subset_Ioc_self
  have hds : Function.support (fun x => (deriv g x) ^ 2) ⊆ Ioc 0 1 := by
    intro x hx
    apply hs
    apply support_deriv_subset
    exact fun hz => hx (by simp [hz])
  constructor
  · rw [← mass_model δ, ← intervalIntegral.integral_eq_integral_of_support_subset
      ((subset_tsupport g).trans hs)]
    have hc : Continuous (fun x : ℝ => x * (1 - x) - 2 * δ) := by fun_prop
    exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _) (fun x _ => hm x)
  · rw [← energy_model, ← intervalIntegral.integral_eq_integral_of_support_subset hds]
    have hc : Continuous (fun x : ℝ => (1 - 2 * x) ^ 2) := by fun_prop
    exact intervalIntegral.integral_mono_on zero_le_one
      (((hg.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (fun x _ => he x)

end TorsionCutoff

open TorsionCutoff

theorem OMA.solution : OMA.R_arxiv_2406_01778_R1.H3 := by
  intro η hη
  let δ : ℝ := min (η / 4) (1 / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hηδ : δ ≤ η / 4 := min_le_left _ _
  have hsmall : δ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨F, hF, hz, hlo, hb, hone⟩ := smooth_ramp hδ
  let g : ℝ → ℝ := fun x => F (x * (1 - x))
  have hg : ContDiff ℝ ∞ g := hF.comp (contDiff_fun_id.mul (contDiff_const.sub contDiff_fun_id))
  have hd (x : ℝ) : deriv g x = deriv F (x * (1 - x)) * (1 - 2 * x) := by
    have hp : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
      have dx := hasDerivAt_id' x
      refine (dx.mul (dx.const_sub 1)).congr_deriv ?_
      ring
    exact (((contDiff_infty_iff_deriv.mp hF).1 _).hasDerivAt.comp x hp).deriv
  have hs : tsupport g ⊆ Icc δ (1 - δ) := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    have hx' : δ < x * (1 - x) := lt_of_not_ge (fun h => hx (hz _ h))
    exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg (1 - x)]⟩
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc ((subset_tsupport g).trans hs)
  have ht : tsupport g ⊆ Ioo 0 1 := hs.trans fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hem (x : ℝ) : (deriv g x) ^ 2 ≤ (1 - 2 * x) ^ 2 := by
    rw [hd, mul_pow]
    obtain ⟨h0,h1⟩ := hb (x * (1 - x))
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  obtain ⟨hm,he⟩ := torsion_estimates (δ := δ) hg ht (fun x => hlo _) hem
  have hmass : 0 < ∫ x, g x := by linarith
  have hE : 0 < ∫ x, (deriv g x) ^ 2 := by
    have hdc : HasCompactSupport (fun x => (deriv g x) ^ 2) :=
      hc.deriv.comp_left (zero_pow two_ne_zero)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((hg.continuous_deriv (by simp)).pow 2) hdc (fun _ => sq_nonneg _) (x := 1 / 4) ?_
    rw [hd, hone _ (by linarith)]
    norm_num
  refine ⟨g, hg, hc, ht, hmass, ?_, hE, ?_⟩
  · have hc2 : HasCompactSupport (fun x => (g x) ^ 2) :=
      hc.comp_left (zero_pow two_ne_zero)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hg.continuous.pow 2) hc2 (fun _ => sq_nonneg _) (x := 1 / 2) ?_
    have hmid : 0 < g (1 / 2) := by
      change 0 < F _
      linarith [hlo ((1 / 2) * (1 - 1 / 2))]
    exact pow_ne_zero _ hmid.ne'
  · calc
      _ ≤ (1 / 12 - 4 * δ) * (∫ x, (deriv g x) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ ≤ (1 / 12 - 4 * δ) * (1 / 3) := mul_le_mul_of_nonneg_left he (by linarith)
      _ < _ := by linarith [sq_nonneg ((∫ x, g x) - 1 / 6)]
