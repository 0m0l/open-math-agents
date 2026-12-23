import OMAStatements.S_mo_266221
import Mathlib

namespace OMA.P_mo_266221
open MeasureTheory ProbabilityTheory OMA.S_mo_266221

noncomputable def hh : C(ℝ, ℝ) :=
  ⟨fun x => max 0 (min 1 (x - 1)),
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))⟩

theorem hh_nonneg (x : ℝ) : 0 ≤ hh x := le_max_left _ _

theorem hh_le (x : ℝ) : hh x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem hh_exp_zero (t : ℝ) : hh (Real.exp t) = 0 ↔ t ≤ 0 := by
  show max 0 (min 1 (Real.exp t - 1)) = 0 ↔ t ≤ 0
  constructor
  · intro h
    by_contra ht
    push Not at ht
    have h1 : 1 < Real.exp t := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ht
    have h2 : 0 < min 1 (Real.exp t - 1) := lt_min one_pos (by linarith)
    have h3 : 0 < max 0 (min 1 (Real.exp t - 1)) := lt_of_lt_of_le h2 (le_max_right _ _)
    linarith
  · intro ht
    have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
    apply le_antisymm _ (le_max_left _ _)
    apply max_le le_rfl
    exact (min_le_right _ _).trans (by linarith)

theorem sum_zero (a b : ℝ) : hh (Real.exp a) + hh (Real.exp b) = 0 ↔ a ≤ 0 ∧ b ≤ 0 := by
  rw [add_eq_zero_iff_of_nonneg (hh_nonneg _) (hh_nonneg _), hh_exp_zero, hh_exp_zero]

theorem gpos1 : 0 < gaussianReal 0 1 (Set.Ioo (-1) 0) := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 := gaussianReal_absolutelyContinuous' (0 : ℝ) (one_ne_zero) h0
  rw [Real.volume_Ioo] at h1
  norm_num at h1

theorem gpos3 : 0 < gaussianReal 0 3 (Set.Ioi 1) := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 3) (by norm_num) h0
  rw [Real.volume_Ioi] at h1
  exact ENNReal.top_ne_zero h1

theorem part1 (i : Bool) : sample.map (coupled i) = sample.map (monitored i) := by
  cases i
  · rfl
  · have e1 : coupled true = Real.exp ∘ (fun z : ℝ × ℝ => 2 * z.1) := by
      funext z; simp [coupled]
    have e2 : monitored true = Real.exp ∘ (fun z : ℝ × ℝ => z.1 + z.2) := by
      funext z; simp [monitored]
    rw [e1, e2, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map Real.measurable_exp (by fun_prop)]
    congr 1
    have l : sample.map (fun z : ℝ × ℝ => 2 * z.1) = gaussianReal 0 4 := by
      rw [show (fun z : ℝ × ℝ => 2 * z.1) = (fun x : ℝ => 2 * x) ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst]
      unfold sample
      rw [Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; norm_num
    have r : sample.map (fun z : ℝ × ℝ => z.1 + z.2) = gaussianReal 0 4 := by
      have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 3)
      have e : (gaussianReal 0 1 ∗ gaussianReal 0 3) = sample.map (fun z : ℝ × ℝ => z.1 + z.2) := rfl
      rw [← e, this]
      congr 1
      · ring
      · ext; norm_num
    rw [l, r]

end OMA.P_mo_266221

open MeasureTheory ProbabilityTheory OMA.S_mo_266221 OMA.P_mo_266221 in
theorem OMA.solution : type_of% @OMA.S_mo_266221.main := by
  refine ⟨part1, hh, fun x => ⟨hh_nonneg x, hh_le x⟩, ?_⟩
  intro heq
  haveI : IsProbabilityMeasure sample := by unfold sample; infer_instance
  have ec : (fun z : ℝ × ℝ => hh (coupled false z) + hh (coupled true z)) =
      fun z => hh (Real.exp z.1) + hh (Real.exp (2 * z.1)) := by
    funext z; simp [coupled]
  have em : (fun z : ℝ × ℝ => hh (monitored false z) + hh (monitored true z)) =
      fun z => hh (Real.exp z.1) + hh (Real.exp (z.1 + z.2)) := by
    funext z; simp [monitored]
  rw [ec, em] at heq
  have hc : Measurable (fun z : ℝ × ℝ => hh (Real.exp z.1) + hh (Real.exp (2 * z.1))) := by
    apply Continuous.measurable
    exact (hh.continuous.comp (Real.continuous_exp.comp continuous_fst)).add
      (hh.continuous.comp (Real.continuous_exp.comp (continuous_const.mul continuous_fst)))
  have hm : Measurable (fun z : ℝ × ℝ => hh (Real.exp z.1) + hh (Real.exp (z.1 + z.2))) := by
    apply Continuous.measurable
    exact (hh.continuous.comp (Real.continuous_exp.comp continuous_fst)).add
      (hh.continuous.comp (Real.continuous_exp.comp (continuous_fst.add continuous_snd)))
  have h0 := congrArg (fun μ : Measure ℝ => μ {0}) heq
  rw [Measure.map_apply hc (measurableSet_singleton 0),
    Measure.map_apply hm (measurableSet_singleton 0)] at h0
  have s1 : (fun z : ℝ × ℝ => hh (Real.exp z.1) + hh (Real.exp (2 * z.1))) ⁻¹' {0} =
      {z | z.1 ≤ 0} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, sum_zero]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by linarith⟩
  have s2 : (fun z : ℝ × ℝ => hh (Real.exp z.1) + hh (Real.exp (z.1 + z.2))) ⁻¹' {0} =
      {z | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, sum_zero]
  rw [s1, s2] at h0
  set T : Set (ℝ × ℝ) := {z | z.1 ≤ 0 ∧ 0 < z.1 + z.2} with hT
  have hTm : MeasurableSet T := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_fst measurable_const
    · exact measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hun : {z : ℝ × ℝ | z.1 ≤ 0} = {z | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} ∪ T := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_union, hT]
    constructor
    · intro h
      by_cases h2 : z.1 + z.2 ≤ 0
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, lt_of_not_ge h2⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdis : Disjoint {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} T := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hTpos : 0 < sample T := by
    have hsub : Set.Ioo (-1 : ℝ) 0 ×ˢ Set.Ioi (1 : ℝ) ⊆ T := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [Set.mem_Ioo, Set.mem_Ioi] at ha hb
      simp only [hT, Set.mem_setOf_eq]
      constructor <;> linarith [ha.1, ha.2]
    have : 0 < sample (Set.Ioo (-1 : ℝ) 0 ×ˢ Set.Ioi (1 : ℝ)) := by
      unfold sample
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos gpos1.ne' gpos3.ne'
    exact lt_of_lt_of_le this (measure_mono hsub)
  rw [hun, measure_union hdis hTm] at h0
  have hfin : sample {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} ≠ ⊤ := measure_ne_top _ _
  have : sample T = 0 := by
    have h0' : sample {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} + sample T =
        sample {z : ℝ × ℝ | z.1 ≤ 0 ∧ z.1 + z.2 ≤ 0} + 0 := by rw [add_zero]; exact h0
    exact (ENNReal.add_right_inj hfin).mp h0'
  exact hTpos.ne' this
