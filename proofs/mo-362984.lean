import OMAStatements.S_mo_362984
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_362984.main := by
  intro a ha
  have hvol : ∀ t : ℝ, 0 < t →
      MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)} = ENNReal.ofReal (2 * t ^ (-(1 / a))) := by
    intro t ht
    set r : ℝ := t ^ (-(1 / a))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
    have hset : {x : ℝ | t < |x| ^ (-a)} = Set.Ioo (-r) r \ {(0 : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff]
      by_cases hx : x = 0
      · subst hx
        simp only [abs_zero, Real.zero_rpow (neg_ne_zero.mpr ha.ne'), not_true_eq_false,
          and_false, iff_false]
        linarith
      · have habs : 0 < |x| := abs_pos.mpr hx
        have h1 : t < |x| ^ (-a) ↔ |x| < r := by
          constructor
          · intro h
            have hpow : (|x| ^ (-a)) ^ (-(1 / a)) < t ^ (-(1 / a)) :=
              Real.rpow_lt_rpow_of_neg ht h (neg_lt_zero.mpr (one_div_pos.mpr ha))
            rw [← Real.rpow_mul habs.le] at hpow
            have hexp : (-a) * -(1 / a) = 1 := by field_simp [ha.ne']
            rw [hexp, Real.rpow_one] at hpow
            exact hpow
          · intro h
            have hpow : r ^ (-a) < |x| ^ (-a) :=
              Real.rpow_lt_rpow_of_neg habs h (neg_lt_zero.mpr ha)
            have hrpow : r ^ (-a) = t := by
              change (t ^ (-(1 / a))) ^ (-a) = t
              rw [← Real.rpow_mul ht.le]
              have hexp : -(1 / a) * (-a) = 1 := by field_simp [ha.ne']
              rw [hexp, Real.rpow_one]
            rwa [hrpow] at hpow
        rw [h1, abs_lt]
        exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [hset, MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : ℝ)),
      Real.volume_Ioo]
    congr 1
    ring
  refine ⟨hvol, ?_, ?_⟩
  · intro t ht
    rw [hvol t ht]
    have hr_pos : 0 < t ^ (-(1 / a)) := Real.rpow_pos_of_pos ht _
    rw [ENNReal.toReal_ofReal (by linarith)]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le,
      ← Real.rpow_mul ht.le]
    have hexp : -(1 / a) * a = -1 := by field_simp [ha.ne']
    rw [hexp, Real.rpow_neg_one]
    have hmul : t * ((2 : ℝ) ^ a * t⁻¹) = (2 : ℝ) ^ a * (t * t⁻¹) := by ring
    rw [hmul, mul_inv_cancel₀ ht.ne', mul_one]
  · intro hint
    have hint_Ioi : MeasureTheory.IntegrableOn (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := hint.integrableOn
    have hcongr : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
      refine hint_Ioi.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      dsimp only
      rw [abs_of_pos hx_pos, ← Real.rpow_mul hx_pos.le]
      congr 1
      field_simp [ha.ne']
    exact not_integrableOn_Ioi_rpow (-1) hcongr
