import OMAStatements.S_mo_486812
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  intro L μ f u u' u'' hL hμ hc hd he ha hb hf
  have cu : ContinuousOn u (Set.uIcc 0 L) := by
    rw [Set.uIcc_of_le hL.le]
    exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn u' (Set.uIcc 0 L) := by
    rw [Set.uIcc_of_le hL.le]
    exact fun x hx => (he x hx).continuousAt.continuousWithinAt
  rw [← Set.uIcc_of_le hL.le] at hc
  have iw : IntervalIntegrable u'' volume 0 L := hc.intervalIntegrable
  have iv : IntervalIntegrable u' volume 0 L := cv.intervalIntegrable
  have ip := integral_deriv_mul_eq_sub_of_hasDerivAt cv cu
    (by simpa [min_eq_left hL.le, max_eq_right hL.le] using
      (fun x (hx : x ∈ Set.Ioo 0 L) => he x (Set.Ioo_subset_Icc_self hx)))
    (by simpa [min_eq_left hL.le, max_eq_right hL.le] using
      (fun x (hx : x ∈ Set.Ioo 0 L) => hd x (Set.Ioo_subset_Icc_self hx))) iw iv
  have ic : IntervalIntegrable (fun x => u'' x * u x) volume 0 L :=
    (hc.mul cu).intervalIntegrable
  have idv : IntervalIntegrable (fun x => u' x * u' x) volume 0 L :=
    (cv.mul cv).intervalIntegrable
  rw [integral_add ic idv, ha, hb, mul_zero, mul_zero, sub_zero] at ip
  simp only [← sq] at ip
  have ia : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L :=
    (hc.pow 2).intervalIntegrable
  have ib : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
    (cu.pow 2).intervalIntegrable
  have en : (∫ x in (0 : ℝ)..L, u'' x ^ 2) + 2 * μ * (∫ x in (0 : ℝ)..L, u' x ^ 2) +
      μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    symm
    calc
      _ = ∫ x in (0 : ℝ)..L, (u'' x ^ 2 - 2 * μ * (u'' x * u x)) + μ ^ 2 * u x ^ 2 := by
        apply integral_congr
        rw [Set.uIcc_of_le hL.le]
        intro x hx
        dsimp only
        rw [← hf x hx]
        ring
      _ = _ := by
        rw [integral_add (ia.sub (ic.const_mul (2 * μ))) (ib.const_mul (μ ^ 2)),
          integral_sub ia (ic.const_mul (2 * μ)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, eq_neg_of_add_eq_zero_left ip]
        ring
  refine ⟨en, ?_⟩
  have pos (g : ℝ → ℝ) : 0 ≤ ∫ x in (0 : ℝ)..L, g x ^ 2 :=
    integral_nonneg hL.le fun x _ => sq_nonneg _
  rw [← en, add_mul, add_mul, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    one_mul]
  have hv := mul_nonneg (show 0 ≤ 2 * μ by positivity) (pos u')
  have hu := mul_nonneg (sq_nonneg μ) (pos u)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · linarith
  · apply (le_div_iff₀ (by positivity : 0 < 2 * μ)).2
    linarith [pos u'']
  · apply (le_div_iff₀ (by positivity : 0 < μ ^ 2)).2
    linarith [pos u'']
