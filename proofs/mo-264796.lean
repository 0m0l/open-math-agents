import OMAStatements.S_mo_264796
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

open OMA.S_mo_264796
open Set Filter MeasureTheory

namespace OMA.P_mo_264796

lemma negPartSq_nonneg (s : ℝ) : 0 ≤ negPartSq s := by
  unfold negPartSq
  split
  · positivity
  · exact le_rfl

lemma negPartSq_zero (s : ℝ) : negPartSq s = 0 ↔ 0 ≤ s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [negPartSq, if_pos h.le]
    have hp : 0 < s ^ 2 / 2 := div_pos (sq_pos_of_ne_zero h.ne) (by norm_num)
    exact iff_of_false hp.ne' (not_le_of_gt h)
  · simp [negPartSq]
  · simp [negPartSq, not_le_of_gt h, h.le]

lemma negPartSq_deriv (s : ℝ) :
    HasDerivAt negPartSq (if s ≤ 0 then s else 0) s := by
  have hquad (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    have heq : (2 : ℝ) * x ^ (2 - 1 : ℕ) / 2 = x := by norm_num <;> ring
    simpa only [Nat.cast_ofNat, heq] using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [if_pos h.le]
    apply (hquad s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_pos (mem_Iio.mp hy).le
  · simp only [le_refl, if_true]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · apply ((hasDerivAt_iff_tendsto_slope_left_right.mp (hquad 0)).1).congr'
      apply eventually_nhdsWithin_of_forall
      intro y hy
      have hy' : y ≤ 0 := (mem_Iio.mp hy).le
      simp [slope_def_field, negPartSq, hy']
    · have hc := hasDerivAt_const (0 : ℝ) (0 : ℝ)
      apply ((hasDerivAt_iff_tendsto_slope_left_right.mp hc).2).congr'
      apply eventually_nhdsWithin_of_forall
      intro y hy
      have hy' : ¬ y ≤ 0 := not_le_of_gt (mem_Ioi.mp hy)
      simp [slope_def_field, negPartSq, hy']
  · rw [if_neg (not_le_of_gt h)]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_neg (not_le_of_gt (mem_Ioi.mp hy))

end OMA.P_mo_264796

open OMA.P_mo_264796

theorem OMA.solution : type_of% @OMA.S_mo_264796.main := by
  refine ⟨?_, fun s => ⟨negPartSq_nonneg s, negPartSq_zero s, negPartSq_deriv s⟩, ?_⟩
  · intro X lam φ t x
    have hn (i : ℕ) : 0 ≤ Real.exp (-lam i * t) * φ i x * φ i x := by
      rw [mul_assoc, ← sq]
      positivity
    refine ⟨tsum_nonneg hn, ?_⟩
    rintro hs ⟨i, hi⟩
    apply hs.tsum_pos hn i
    rw [mul_assoc, ← sq]
    positivity
  · intro L T u D hL hT hu hinit hD hderiv t ht x hx
    let E (s : ℝ) := ∫ y in (0 : ℝ)..L, negPartSq (u s y)
    have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : HasDerivAt E (-D s) s :=
      hderiv s hs
    have hanti : AntitoneOn E (Icc (0 : ℝ) T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun s hs => (hE s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hE s hs').deriv]
        exact neg_nonpos.mpr (hD s hs')
    have hz : E 0 = 0 := by
      change (∫ y in (0 : ℝ)..L, negPartSq (u 0 y)) = 0
      calc
        _ = ∫ y in (0 : ℝ)..L, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hL.le]
          exact fun y hy => (negPartSq_zero _).2 (hinit y hy)
        _ = 0 := by simp
    have hEt : E t ≤ 0 := hz ▸ hanti ⟨le_rfl, hT⟩ ht ht.1
    by_contra! hneg
    have hc : Continuous negPartSq := continuous_iff_continuousAt.mpr
      (fun s => (negPartSq_deriv s).continuousAt)
    have hp : 0 < E t := intervalIntegral.integral_pos hL
      (hc.comp_continuousOn (hu t ht)) (fun y _ => negPartSq_nonneg (u t y))
      ⟨x, hx, lt_of_le_of_ne (negPartSq_nonneg _) (Ne.symm
        (mt (negPartSq_zero _).1 (not_le_of_gt hneg)))⟩
    exact (not_lt_of_ge hEt) hp
