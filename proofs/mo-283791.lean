import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set in
open OMA.S_mo_283791 in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  set T : Set (ℝ × ℝ) := regionBetween (fun _ : ℝ => (1 / 2 : ℝ)) (fun x : ℝ => x + 1 / 2)
    (Ioo (0 : ℝ) (1 / 2)) with hT
  have hTm : MeasurableSet T :=
    measurableSet_regionBetween measurable_const (measurable_id.add_const _) measurableSet_Ioo
  have hset : triangleCuts = T ∪ Prod.swap ⁻¹' T := by
    ext ⟨x, y⟩
    simp only [triangleCuts, hT, regionBetween, Set.mem_ofPred_eq, mem_union, mem_preimage,
      Prod.swap_prod_mk, mem_Icc, mem_Ioo]
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩, h1, h2, h3⟩
        left
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;>
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩, h1, h2, h3⟩
        right
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro (⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩) <;>
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  have hint : ∫ x in Ioo (0 : ℝ) (1 / 2), x = 1 / 8 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_id]
    norm_num
  have hvT : volume T = ENNReal.ofReal (1 / 8) := by
    rw [Measure.volume_eq_prod, hT, volume_regionBetween_eq_integral
      (integrableOn_const (by simp)) ?_ measurableSet_Ioo (fun x hx => by
        have := hx.1
        show (1 / 2 : ℝ) ≤ x + 1 / 2
        linarith)]
    · congr 1
      rw [← hint]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
      simp
    · exact (continuous_id.add continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hvS : volume (Prod.swap ⁻¹' T) = ENNReal.ofReal (1 / 8) := by
    rw [← hvT]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage hTm.nullMeasurableSet
  have hd : Disjoint T (Prod.swap ⁻¹' T) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨_, h1⟩, h2, _⟩ ⟨⟨_, h3⟩, h4, _⟩
    have h3' : y < 1 / 2 := h3
    have h2' : 1 / 2 < y := h2
    linarith
  rw [hset, measure_union hd (hTm.preimage measurable_swap), hvT, hvS,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp
