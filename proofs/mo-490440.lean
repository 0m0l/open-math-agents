import OMAStatements.S_mo_490440

open OMA.S_mo_490440
open Filter Set

private theorem skLogDeriv (c x : ℝ) (hx : 0 < x) :
    deriv (hLog c) x = -c / x := by
  unfold hLog
  rw [((Real.hasDerivAt_log hx.ne').const_mul (-c)).deriv, div_eq_mul_inv]

private theorem logCont (c : ℝ) :
    ContinuousOn (fun x => Real.sqrt (hLog c x)) (Ioi 0) := by
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.mul (fun x hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt))

private theorem logBound (c e : ℝ) (hc : 0 < c) (he : 0 < e) (he1 : e < 1) :
    (∫ x in e..(1 : ℝ), Real.sqrt (hLog c x)) ≤ 2 * Real.sqrt c := by
  have hs : Icc e (1 : ℝ) ⊆ Ioi 0 := fun x hx => he.trans_le hx.1
  have ha : IntervalIntegrable (fun x => Real.sqrt (hLog c x)) MeasureTheory.volume e 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le he1.le]; exact (logCont c).mono hs)
  have hb : ContinuousOn (fun x : ℝ => Real.sqrt c * x ^ (-1 / 2 : ℝ)) (Icc e 1) :=
    continuousOn_const.mul (fun x hx => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (hs hx)))).continuousWithinAt)
  have hbi : IntervalIntegrable (fun x => Real.sqrt c * x ^ (-1 / 2 : ℝ)) MeasureTheory.volume e 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le he1.le])
  calc
    _ ≤ ∫ x in e..(1 : ℝ), Real.sqrt c * x ^ (-1 / 2 : ℝ) := by
      apply intervalIntegral.integral_mono_on he1.le ha hbi
      intro x hx
      have hp := hs hx
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hl
      rw [show hLog c x = c * (-Real.log x) by unfold hLog; ring,
        Real.sqrt_mul hc.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hp.le,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -1 < (-1 / 2 : ℝ)))]
      rw [Real.one_rpow, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      have hmul := mul_nonneg (Real.sqrt_nonneg c) (Real.rpow_nonneg he.le (1 / 2))
      linarith [hmul]

private theorem conBound (c a e : ℝ) (hc : 0 < c) (ha : -1 < a) (he : 0 < e) (he1 : e < 1) :
    (∫ x in e..(1 : ℝ), Real.sqrt (hCon c a x)) = Real.sqrt c * (1 - e ^ (a + 1)) / (a + 1) := by
  calc
    _ = ∫ x in e..(1 : ℝ), Real.sqrt c * x ^ a := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le he1.le] at hx
      have hp := (he.trans_le hx.1).le
      change Real.sqrt (c * x ^ (2 * a)) = Real.sqrt c * x ^ a
      rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (x ^ (2 * a)), ← Real.rpow_mul hp]
      congr 2
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha), Real.one_rpow, mul_div_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_490440.main := by
  refine ⟨?_, ?_, ?_, logBound, ?_, ?_⟩
  · intro n T hsym hI hω C X Y Z
    dsimp [C]
    have hs (U V W) : stdOmega (T U V) W = stdOmega (T V U) W := by rw [hsym U V]
    have ht (U V W) : stdOmega (T U V) W = stdOmega (T U W) V := by
      have h := hω U V W
      have hskew (P Q : (Fin n → ℝ) × (Fin n → ℝ)) : stdOmega P Q = -stdOmega Q P := by
        simp only [stdOmega, mul_comm]
        ring
      rw [hskew V (T U W)] at h
      linarith
    refine ⟨hs X Y Z, ht X Y Z, (hs X Y Z).trans (ht Y X Z),
      (ht X Y Z).trans ((hs X Z Y).trans (ht Z X Y)), ?_⟩
    · have hh : T X (stdI Y) = -stdI (T X Y) := by
        have h := hI X Y
        exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)
      rw [hh]
      simp [stdOmega, stdI, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  · intro n X Y Z
    simp [stdI, stdOmega]
  · intro c r hc hr hr1
    have hl := Real.log_neg hr hr1
    have hln := hl.ne
    have hpos : 0 < hLog c r := by unfold hLog; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) hl
    refine ⟨hpos, ?_, ?_, ?_, div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc) (pow_pos hr _)) (pow_pos (neg_pos.mpr hl) _))⟩
    · apply (hasDerivAt_const r (-c)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hr] with s hs
      rw [skLogDeriv c s hs]
      field_simp
    · have h := ((Real.hasDerivAt_log hr.ne').inv hln)
      have heq : (fun s : ℝ => s * (deriv (hLog c) s / hLog c s)) =ᶠ[nhds r]
          (fun s : ℝ => (Real.log s)⁻¹) := by
        filter_upwards [lt_mem_nhds hr, gt_mem_nhds hr1] with s hs hs1
        rw [skLogDeriv c s hs, hLog]
        field_simp [hs.ne', hc.ne', (Real.log_neg hs hs1).ne]
      have hd : -r⁻¹ / Real.log r ^ 2 = -1 / (r * Real.log r ^ 2) := by
        field_simp [hr.ne', hln]
      rw [← hd]
      exact h.congr_of_eventuallyEq heq
    · unfold hLog
      field_simp [hc.ne', hr.ne', hln]
      <;> ring
  · intro c a e hc ha he he1
    refine ⟨by unfold hCon; positivity, ?_, conBound c a e hc ha he he1, ?_⟩
    · apply (hasDerivAt_const e (2 * a)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds he] with s hs
      have hd := ((Real.hasDerivAt_rpow_const (p := 2 * a) (Or.inl hs.ne')).const_mul c).deriv
      rw [show deriv (hCon c a) s = c * (2 * a * s ^ (2 * a - 1)) from hd, hCon,
        Real.rpow_sub hs, Real.rpow_one]
      have hp := (Real.rpow_pos_of_pos hs (2 * a)).ne'
      field_simp [hc.ne', hs.ne', hp]
    · have hp := Real.rpow_pos_of_pos he (a + 1)
      have hs := Real.sqrt_pos.2 hc
      apply div_lt_div_of_pos_right _ (by linarith)
      nlinarith [mul_pos hs hp]
  · intro h hx hy hxx hyy hh hsum
    dsimp
    rw [hsum]
    simp only [mul_zero, sub_zero]
    have hp : 0 < 2 * h ^ 3 := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_eq_zero_iff, or_iff_left hp.ne']
    constructor
    · intro hh'
      constructor <;> nlinarith [sq_nonneg hx, sq_nonneg hy]
    · rintro ⟨rfl, rfl⟩
      ring
