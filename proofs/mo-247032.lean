import OMAStatements.S_mo_247032
import Mathlib

/-!
The statement is false. Take F x = max (-1) (min 1 x): it is 1-Lipschitz (hence continuous) and
bounded by 1. With g = 1 we get bmo g = 0, so the bound forces bmo F = 0. But on (0,1) we have
F x = x, whose mean is 1/2, and the mean oscillation of x on (0,1) is positive.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = fun x => max (-1) (min 1 x) := ⟨_, rfl⟩
  have hLip : LipschitzWith 1 F := by
    rw [hFdef]
    exact (LipschitzWith.id.const_min 1).const_max (-1)
  have hbdd : BddAbove (Set.range fun x => |F x|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [hFdef]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h1 : OMA.S_mo_247032.bmo (fun _ => (1:ℝ)) = 0 := by
    refine le_antisymm (iSup_le fun I => ?_) zero_le
    have hI : I.1.2 - I.1.1 ≠ 0 := sub_ne_zero.2 (ne_of_gt I.2)
    simp [OMA.S_mo_247032.intervalMean, hI]
  have hm : OMA.S_mo_247032.intervalMean F 0 1 = 1 / 2 := by
    have hF : ∫ x in (0:ℝ)..1, F x = ∫ x in (0:ℝ)..1, x :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        simp only [hFdef]
        rw [min_eq_right hx.2, max_eq_right (by linarith [hx.1])])
    unfold OMA.S_mo_247032.intervalMean
    rw [hF, integral_id]
    norm_num
  have hint : 0 < ∫ x in (0:ℝ)..1, |F x - 1 / 2| := by
    have hc : Continuous fun x => |F x - 1 / 2| := (hLip.continuous.sub continuous_const).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable (1 / 2) 1)]
    have ha : 0 < ∫ x in (0:ℝ)..(1 / 2), |F x - 1 / 2| :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 (1 / 2))
        (fun x hx => by
          simp only [hFdef]
          rw [min_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]
          exact abs_pos.2 (sub_ne_zero.2 (ne_of_lt hx.2))) (by norm_num)
    have hb : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, |F x - 1 / 2| :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => abs_nonneg _)
    linarith
  have hpos : 0 < OMA.S_mo_247032.bmo F := by
    have hle := le_iSup (fun I : {I : ℝ × ℝ // I.1 < I.2} => ENNReal.ofReal
      (OMA.S_mo_247032.intervalMean
        (fun x => |F x - OMA.S_mo_247032.intervalMean F I.1.1 I.1.2|) I.1.1 I.1.2))
      ⟨(0, 1), zero_lt_one⟩
    refine lt_of_lt_of_le ?_ hle
    show 0 < ENNReal.ofReal (OMA.S_mo_247032.intervalMean
      (fun x => |F x - OMA.S_mo_247032.intervalMean F 0 1|) 0 1)
    rw [hm, ENNReal.ofReal_pos]
    unfold OMA.S_mo_247032.intervalMean
    rw [sub_zero, inv_one, one_mul]
    exact hint
  have key : ∀ C : NNReal, ¬ (∀ g : ℝ → ℝ, MeasureTheory.LocallyIntegrable g MeasureTheory.volume →
      OMA.S_mo_247032.bmo g ≠ ⊤ →
      OMA.S_mo_247032.bmo (fun x => g x * F x) ≤ (C : ENNReal) * OMA.S_mo_247032.bmo g) := by
    intro C h
    have := h (fun _ => 1) (MeasureTheory.locallyIntegrable_const 1)
      (by rw [h1]; exact ENNReal.zero_ne_top)
    rw [h1, mul_zero] at this
    simp only [one_mul] at this
    exact lt_irrefl _ (hpos.trans_le this)
  rintro (h | h)
  · obtain ⟨C, hC⟩ := h F hLip.continuous hbdd
    exact key C hC
  · obtain ⟨C, hC⟩ := h F hLip hbdd
    exact key C hC
