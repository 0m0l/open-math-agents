import OMAStatements.S_mo_90464
import Mathlib

open Set MeasureTheory
open scoped ENNReal

namespace OMA.X90464

open OMA.S_mo_90464

noncomputable def bb (x : ℝ) : Bool := if 1 / 2 ≤ x then true else false

theorem closer_meas : Measurable closer := by
  unfold closer
  exact Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
    (measurable_fst.max measurable_snd) (measurable_fst.min measurable_snd)

theorem closer_valid : ValidSelector closer := by
  refine ⟨closer_meas, fun p => ?_, fun p => ?_⟩
  · unfold closer
    split_ifs
    · exact max_choice _ _
    · exact min_choice _ _
  · unfold closer
    simp [add_comm, max_comm, min_comm]

theorem bb_meas : Measurable bb := by
  unfold bb
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

instance drawFinite : IsFiniteMeasure draw := by unfold draw; infer_instance

theorem hh : ENNReal.ofReal (1 / 2) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp

theorem draw_half1 : draw (Iio (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  rw [draw, Measure.restrict_apply measurableSet_Iio]
  have : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]; norm_num

theorem draw_half2 : draw (Ioi (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  rw [draw, Measure.restrict_apply measurableSet_Ioi]
  have : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_Ioc]; norm_num

/-- the set where Bob wins whatever Alice shows -/
def M : Set (ℝ × ℝ) := (Iio (1 / 2) ×ˢ Ioi (1 / 2)) ∪ (Ioi (1 / 2) ×ˢ Iio (1 / 2))

theorem measM : (draw.prod draw) M = 1 / 2 := by
  rw [M, measure_union]
  · rw [Measure.prod_prod, Measure.prod_prod, draw_half1, draw_half2]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← hh]
    norm_num
  · rw [Set.disjoint_left]
    rintro p ⟨h1, _⟩ ⟨h2, _⟩
    simp only [mem_Iio, mem_Ioi] at h1 h2
    linarith
  · exact measurableSet_Ioi.prod measurableSet_Iio

theorem lower (a : ℝ × ℝ → ℝ) (ha : ValidSelector a) :
    (1 / 2 : ℝ≥0∞) ≤ winningProbability a bb := by
  rw [← measM, winningProbability]
  apply measure_mono
  intro p hp
  have hb1 : ∀ x : ℝ, x < 1 / 2 → bb x = false := by
    intro x hx; simp [bb]; linarith
  have hb2 : ∀ x : ℝ, 1 / 2 < x → bb x = true := by
    intro x hx; simp [bb]; linarith
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [mem_Iio, mem_Ioi] at h1 h2
    rcases ha.2.1 p with h | h
    · left; exact ⟨h, Or.inr ⟨hb1 _ h1, by linarith⟩⟩
    · right; exact ⟨h, Or.inl ⟨hb2 _ h2, by linarith⟩⟩
  · simp only [mem_Iio, mem_Ioi] at h1 h2
    rcases ha.2.1 p with h | h
    · left; exact ⟨h, Or.inl ⟨hb2 _ h1, by linarith⟩⟩
    · right; exact ⟨h, Or.inr ⟨hb1 _ h2, by linarith⟩⟩

def E1 (b : ℝ → Bool) : Set (ℝ × ℝ) := {p | closer p = p.1 ∧ CorrectGuess b p.1 p.2}

theorem measE1 (b : ℝ → Bool) (hb : Measurable b) : MeasurableSet (E1 b) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | closer p = p.1} :=
    measurableSet_eq_fun closer_meas measurable_fst
  have hT : MeasurableSet {p : ℝ × ℝ | b p.1 = true} :=
    (hb.comp measurable_fst) (measurableSet_singleton true)
  have hF : MeasurableSet {p : ℝ × ℝ | b p.1 = false} :=
    (hb.comp measurable_fst) (measurableSet_singleton false)
  have hl : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hr : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  exact h1.inter ((hT.inter hl).union (hF.inter hr))

theorem one_sub_max (s : ℝ) : 1 - max s (1 - s) = min s (1 - s) := by
  rcases le_total s (1 - s) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

theorem section_le (b : ℝ → Bool) (s : ℝ) :
    draw (Prod.mk s ⁻¹' E1 b) ≤ ENNReal.ofReal (min s (1 - s)) := by
  rw [draw, Measure.restrict_apply' measurableSet_Icc]
  rcases hbs : b s with _ | _
  · calc volume (Prod.mk s ⁻¹' E1 b ∩ Icc 0 1) ≤ volume (Icc (max s (1 - s)) 1) := by
          apply measure_mono
          rintro y ⟨⟨hc, hg⟩, hy⟩
          simp only [CorrectGuess, hbs] at hg
          have hsy : s < y := by
            rcases hg with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (by simp)
            · exact h
          have hsum : 1 < s + y := by
            by_contra hc2
            push Not at hc2
            simp only [closer, if_pos hc2] at hc
            rw [max_eq_right hsy.le] at hc
            linarith
          exact ⟨max_le hsy.le (by linarith), hy.2⟩
      _ = ENNReal.ofReal (min s (1 - s)) := by rw [Real.volume_Icc, one_sub_max]
  · calc volume (Prod.mk s ⁻¹' E1 b ∩ Icc 0 1) ≤ volume (Icc 0 (min s (1 - s))) := by
          apply measure_mono
          rintro y ⟨⟨hc, hg⟩, hy⟩
          simp only [CorrectGuess, hbs] at hg
          have hys : y < s := by
            rcases hg with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h (by simp)
          have hsum : s + y ≤ 1 := by
            by_contra hc2
            simp only [closer, if_neg hc2] at hc
            rw [min_eq_right hys.le] at hc
            linarith
          exact ⟨hy.1, le_min hys.le (by linarith)⟩
      _ = ENNReal.ofReal (min s (1 - s)) := by rw [Real.volume_Icc, sub_zero]

theorem integral_min : ∫ s in (0 : ℝ)..1, min s (1 - s) = 1 / 4 := by
  have hc : Continuous fun s : ℝ => min s (1 - s) :=
    continuous_id.min (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ s in (0 : ℝ)..(1 / 2), min s (1 - s) = ∫ s in (0 : ℝ)..(1 / 2), s := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [min_eq_left (by linarith [hx.2])]
  have e2 : ∫ s in (1 / 2 : ℝ)..1, min s (1 - s) = ∫ s in (1 / 2 : ℝ)..1, (1 - s) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [min_eq_right (by linarith [hx.1])]
  rw [e1, e2, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id, integral_id, intervalIntegral.integral_const]
  norm_num

theorem lint_min : ∫⁻ s, ENNReal.ofReal (min s (1 - s)) ∂draw = 1 / 4 := by
  have hc : Continuous fun s : ℝ => min s (1 - s) :=
    continuous_id.min (continuous_const.sub continuous_id)
  rw [draw, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_min]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  · exact hc.integrableOn_Icc
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall (fun x hx => by
      simp only [Pi.zero_apply]; exact le_min hx.1 (by linarith [hx.2]))

theorem measE1_le (b : ℝ → Bool) (hb : Measurable b) : (draw.prod draw) (E1 b) ≤ 1 / 4 := by
  rw [Measure.prod_apply (measE1 b hb), ← lint_min]
  exact lintegral_mono (fun s => section_le b s)

theorem upper (b : ℝ → Bool) (hb : Measurable b) : winningProbability closer b ≤ 1 / 2 := by
  rw [winningProbability, Set.setOf_or]
  have hswap : {p : ℝ × ℝ | closer p = p.2 ∧ CorrectGuess b p.2 p.1} = Prod.swap ⁻¹' E1 b := by
    ext p
    simp only [mem_setOf_eq, E1, mem_preimage, Prod.fst_swap, Prod.snd_swap]
    rw [closer_valid.2.2 p]
  have h2 : (draw.prod draw) (Prod.swap ⁻¹' E1 b) = (draw.prod draw) (E1 b) := by
    have := (Measure.measurePreserving_swap (μ := draw) (ν := draw))
    exact this.measure_preimage (measE1 b hb).nullMeasurableSet
  calc (draw.prod draw) ({p | closer p = p.1 ∧ CorrectGuess b p.1 p.2} ∪
        {p | closer p = p.2 ∧ CorrectGuess b p.2 p.1})
      ≤ (draw.prod draw) (E1 b) + (draw.prod draw) (Prod.swap ⁻¹' E1 b) := by
        rw [hswap]; exact measure_union_le _ _
    _ ≤ 1 / 4 + 1 / 4 := by rw [h2]; exact add_le_add (measE1_le b hb) (measE1_le b hb)
    _ = 1 / 2 := by
        rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)]
        norm_num

end OMA.X90464

open Set OMA.S_mo_90464 OMA.X90464 in
theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  refine ⟨closer, bb, ⟨closer_valid, bb_meas, fun a' ha' => ?_, fun b' hb' => ?_⟩, ?_⟩
  · exact (upper bb bb_meas).trans (lower a' ha')
  · exact (upper b' hb').trans (lower closer closer_valid)
  · right
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [bb, threshold]
