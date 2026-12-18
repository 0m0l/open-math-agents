import OMAStatements.S_mo_221597
import Mathlib

/-!
The segment complement is at least one on the arcsine range.
Taking absolute values decreases it strictly for negative arguments.
Dominate both kernels by the Cauchy kernel and compare on an open rectangle.
-/

open OMA.S_mo_221597 MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_221597.main := by
  have acute : (∫ p in acuteRegion, kernel false p) = ∫ p in acuteRegion, kernel true p := by
    have hm : MeasurableSet acuteRegion := by
      unfold acuteRegion
      exact (measurable_fst measurableSet_Ioo).inter
        ((measurableSet_lt (by fun_prop) measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop)))
    apply setIntegral_congr_fun hm
    rintro ⟨x,t⟩ ⟨⟨hl,hu⟩,ht⟩
    change π / 3 < x at hl
    change x < π / 2 at hu
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu⟩
    have hp : 0 < t := lt_trans (show 0 < 2 * cos x by positivity) ht.1
    have hs := sin_pos_of_pos_of_lt_pi (x := x) (by linarith [pi_pos]) (by linarith [pi_pos])
    have hd : 0 ≤ separation x t := sqrt_nonneg _
    simp [kernel, abs_of_nonneg (div_nonneg (mul_pos hp hs).le hd),
      abs_of_nonneg (div_nonneg hs.le hd)]
  refine ⟨acute, ?_, ?_⟩
  · let A := fun x => segmentComplement (arcsin x)
    have low (x : ℝ) : 1 ≤ A x := by
      unfold A segmentComplement
      linarith [arcsin_le_pi_div_two x, neg_one_le_sin (2 * arcsin x), pi_gt_three]
    have strict (x : ℝ) (hx : x < 0) : A |x| < A x := by
      have h := sin_lt (show 0 < -(2 * arcsin x) by linarith [arcsin_lt_zero.mpr hx])
      rw [sin_neg] at h
      unfold A segmentComplement
      rw [abs_of_neg hx, arcsin_neg, mul_neg, sin_neg]
      linarith
    have weak (x : ℝ) : A |x| ≤ A x := by
      rcases lt_or_ge x 0 with h | h
      · exact (strict x h).le
      · rw [abs_of_nonneg h]
    let B := fun (t u v : ℝ) => A u + t ^ 2 * A v
    have bound (t u v : ℝ) : 1 + t ^ 2 ≤ B t u v := by
      unfold B
      nlinarith [low u, mul_le_mul_of_nonneg_left (low v) (sq_nonneg t)]
    have pos (t u v : ℝ) : 0 < B t u v := lt_of_lt_of_le (by positivity) (bound t u v)
    let U := fun p : ℝ × ℝ => p.2 * sin p.1 / separation p.1 p.2
    let V := fun p : ℝ × ℝ => sin p.1 / separation p.1 p.2
    have major : IntegrableOn (fun p : ℝ × ℝ => (1 + p.2 ^ 2)⁻¹) wideRegion := by
      rw [IntegrableOn, wideRegion, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (π / 2) (3 * π / 2)) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      simpa only [one_mul] using Integrable.mul_prod h
        (integrable_inv_one_add_sq.integrableOn (s := Ioi 0))
    have hw : MeasurableSet wideRegion := measurableSet_Ioo.prod measurableSet_Ioi
    have integ (b : Bool) : IntegrableOn (kernel b) wideRegion := by
      have meas : Measurable (kernel b) := by
        change Measurable (fun p => kernel b p)
        cases b <;> simp [kernel, separation, segmentComplement] <;> fun_prop
      refine Integrable.mono' major meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hw] with p hp
      have ht : 0 < p.2 := hp.2
      have aux (u v : ℝ) : ‖p.2 / B p.2 u v ^ 2‖ ≤ (1 + p.2 ^ 2)⁻¹ := by
        have h := pos p.2 u v
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hl : p.2 ≤ 1 + p.2 ^ 2 := by nlinarith [sq_nonneg (p.2 - 1)]
        rw [sq (B _ _ _)]
        exact mul_le_mul (hl.trans (bound _ _ _)) (bound _ _ _) (by positivity) h.le
      cases b
      · exact aux (U p) (V p)
      · exact aux |U p| |V p|
    have diff : 0 < ∫ p in wideRegion, (kernel true p - kernel false p) := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((integ true).sub (integ false))).mpr ?_
      · filter_upwards [ae_restrict_mem hw] with p hp
        apply sub_nonneg.mpr
        change p.2 / B p.2 (U p) (V p) ^ 2 ≤ p.2 / B p.2 |U p| |V p| ^ 2
        apply div_le_div_of_nonneg_left (show 0 ≤ p.2 from le_of_lt hp.2)
          (pow_pos (pos _ _ _) _)
        exact pow_le_pow_left₀ (pos _ _ _).le
          (add_le_add (weak _) (mul_le_mul_of_nonneg_left (weak _) (sq_nonneg _))) _
      · let S := Ioo π (3 * π / 2) ×ˢ Ioi (1 : ℝ)
        have ho : IsOpen S := isOpen_Ioo.prod isOpen_Ioi
        have hn : S.Nonempty := (nonempty_Ioo.mpr (by linarith [pi_pos])).prod nonempty_Ioi
        apply lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono ?_)
        intro p hp
        have hl : π < p.1 := hp.1.1
        have hu : p.1 < 3 * π / 2 := hp.1.2
        have ht : 1 < p.2 := hp.2
        have ht' : 0 < p.2 := by linarith
        refine ⟨?_, ⟨by linarith [pi_pos], hu⟩, ht'⟩
        have hs : sin p.1 < 0 := by
          have h := sin_pos_of_pos_of_lt_pi (x := p.1 - π) (by linarith) (by linarith [pi_pos])
          simpa using (show sin (p.1 - π + π) < 0 by rw [sin_add_pi]; exact neg_neg_of_pos h)
        have hd : 0 < separation p.1 p.2 := by
          apply Real.sqrt_pos.mpr
          nlinarith [mul_le_mul_of_nonneg_left (cos_le_one p.1) ht'.le, sq_pos_of_pos (sub_pos.mpr ht)]
        have hv : V p < 0 := div_neg_of_neg_of_pos hs hd
        apply ne_of_gt
        apply sub_pos.mpr
        change p.2 / B p.2 (U p) (V p) ^ 2 < p.2 / B p.2 |U p| |V p| ^ 2
        apply div_lt_div_of_pos_left ht' (pow_pos (pos _ _ _) _)
        have h : B p.2 |U p| |V p| < B p.2 (U p) (V p) :=
          add_lt_add_of_le_of_lt (weak _) (mul_lt_mul_of_pos_left (strict _ hv) (by positivity))
        nlinarith [pos p.2 |U p| |V p|]
    rw [integral_sub (integ true) (integ false)] at diff
    unfold twoPoint
    rw [acute]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_pos.mp diff) pi_pos) _
  · intro a b c d ha hb hc hd
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2, (abs_le.mp hc).2, (abs_le.mp hd).1]
