import OMAStatements.S_mo_224470
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Set MeasureTheory intervalIntegral

private theorem joinDeriv {g l r : ℝ → ℝ} {d x : ℝ}
    (el : EqOn g l (Iic 0)) (er : EqOn g r (Ici 0))
    (hl : x ≤ 0 → HasDerivAt l d x) (hr : 0 ≤ x → HasDerivAt r d x) :
    HasDerivAt g d x := by
  have a (h : x ≤ 0) : HasDerivWithinAt g d (Iic 0) x :=
    (hl h).hasDerivWithinAt.congr_of_mem (fun _ hy => el hy) h
  have b (h : 0 ≤ x) : HasDerivWithinAt g d (Ici 0) x :=
    (hr h).hasDerivWithinAt.congr_of_mem (fun _ hy => er hy) h
  rcases lt_trichotomy x 0 with h | h | h
  · exact (a h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (a h.le).union (b h.ge)
  · exact (b h.le).hasDerivAt (Ici_mem_nhds h)

theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  intro L f u v w hL cw du dv h0 h1 eqn
  constructor
  · have cu : ContinuousOn u (Icc 0 L) :=
      fun x hx => (du x hx).continuousAt.continuousWithinAt
    have cv : ContinuousOn v (Icc 0 L) :=
      fun x hx => (dv x hx).continuousAt.continuousWithinAt
    have iu : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
      (cu.pow 2).intervalIntegrable_of_Icc (μ := volume) hL.le
    have iv : IntervalIntegrable (fun x => v x ^ 2) volume 0 L :=
      (cv.pow 2).intervalIntegrable_of_Icc (μ := volume) hL.le
    have iw : IntervalIntegrable (fun x => w x ^ 2) volume 0 L :=
      (cw.pow 2).intervalIntegrable_of_Icc (μ := volume) hL.le
    have ip : IntervalIntegrable (fun x => w x * u x + v x * v x) volume 0 L :=
      ((cw.mul cu).add (cv.mul cv)).intervalIntegrable_of_Icc
        (μ := volume) hL.le
    have z : (∫ x in (0 : ℝ)..L, w x * u x + v x * v x) = 0 := by
      have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun y => v y * u y)
          (w x * u x + v x * v x) x := by
        rw [uIcc_of_le hL.le]
        exact fun x hx => (dv x hx).mul (du x hx)
      simpa [h0, h1] using integral_eq_sub_of_hasDerivAt hd ip
    have e : (∫ x in (0 : ℝ)..L, f x ^ 2) =
        ∫ x in (0 : ℝ)..L, w x ^ 2 + 2 * v x ^ 2 + u x ^ 2 -
          2 * (w x * u x + v x * v x) := by
      apply integral_congr
      rw [uIcc_of_le hL.le]
      intro x hx
      simp only [← eqn x hx]
      ring
    rw [e, integral_sub ((iw.add (iv.const_mul 2)).add iu) (ip.const_mul 2),
      integral_add (iw.add (iv.const_mul 2)) iu, integral_add iw (iv.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, z, mul_zero, sub_zero]
  · intro g p x hx
    have ha : |x| ∈ Icc 0 L := ⟨abs_nonneg _, (abs_lt.mpr hx).le⟩
    have pl : EqOn p (fun y => -v (-y)) (Iic 0) := by
      intro y hy
      rcases lt_or_eq_of_le (show y ≤ 0 from hy) with h | h
      · simp [p, h.not_ge]
      · simp [p, h, h0]
    have pr : EqOn p v (Ici 0) := by
      intro y hy
      exact if_pos (show 0 ≤ y from hy)
    have dn : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
    refine ⟨?_, ?_, eqn _ ha⟩
    · refine joinDeriv (l := fun y => u (-y)) (r := u) ?_ ?_ ?_ ?_
      · intro y hy
        exact congrArg u (abs_of_nonpos hy)
      · intro y hy
        exact congrArg u (abs_of_nonneg hy)
      · intro h
        rw [pl h]
        rw [abs_of_nonpos h] at ha
        simpa only [Function.comp_def, mul_neg_one] using (du _ ha).comp x dn
      · intro h
        rw [pr h]
        rw [abs_of_nonneg h] at ha
        exact du _ ha
    · refine joinDeriv pl pr ?_ ?_
      · intro h
        rw [abs_of_nonpos h] at ha ⊢
        simpa only [Function.comp_def, Pi.neg_def, mul_neg_one, neg_neg] using
          ((dv _ ha).comp x dn).neg
      · intro h
        rw [abs_of_nonneg h] at ha ⊢
        exact dv _ ha
