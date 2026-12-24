import OMAStatements.S_mo_292943
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set intervalIntegral OMA.S_mo_292943

namespace WaveEnergy

private lemma half_sq {f : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt f b a) :
    HasDerivAt (fun r => 1 / 2 * f r ^ 2) (f a * b) a := by
  have H := (h.pow 2).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) * f a ^ (2 - 1) * b) = f a * b by norm_num; ring] at H
  exact H

private lemma swap {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (F : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 t ×ˢ Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, F s x) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, F s x := by
  simp only [integral_of_le ht, integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
  symm
  apply integral_integral_swap (f := F)
  rw [Measure.prod_restrict]
  exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end WaveEnergy

theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t u a v b c w d hL ht hua hvc huc hvb hwd hc hT h0 hw hd heq htr hbd
  let F := fun s x => u s x * a s x + v s x * c s x
  have htime (x : ℝ) (hx : x ∈ Icc 0 L) :
      (∫ s in (0 : ℝ)..t, F s x) =
        1 / 2 * (u t x ^ 2 + v t x ^ 2) - 1 / 2 * (u 0 x ^ 2 + v 0 x ^ 2) := by
    have H : ContinuousOn (fun s => F s x) (Icc 0 t) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩)
    apply integral_eq_sub_of_hasDerivAt
      (f := fun s => 1 / 2 * (u s x ^ 2 + v s x ^ 2)) _ (H.intervalIntegrable_of_Icc ht)
    rw [uIcc_of_le ht]
    intro s hs
    simp only [mul_add]
    exact (WaveEnergy.half_sq (hua s hs x hx)).add (WaveEnergy.half_sq (hvc s hs x hx))
  have hspace (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in (0 : ℝ)..L, F s x) = -(w s ^ 2) - w s * d s := by
    have H : ContinuousOn (F s) (Icc 0 L) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs, hx⟩)
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => u s x * v s x) _
      (H.intervalIntegrable_of_Icc hL)]
    · rw [(htr s hs).1, (htr s hs).2]
      linear_combination w s * hbd s hs
    · rw [uIcc_of_le hL]
      intro x hx
      unfold F
      rw [heq s hs x hx, add_comm, mul_comm (v s x)]
      exact (huc s hs x hx).mul (hvb s hs x hx)
  have hwint : IntervalIntegrable (fun s => w s * d s) volume 0 t := (hw.mul hd).intervalIntegrable_of_Icc (μ := volume) ht
  have hwft : (∫ s in (0 : ℝ)..t, w s * d s) =
      1 / 2 * w t ^ 2 - 1 / 2 * w 0 ^ 2 := by
    apply integral_eq_sub_of_hasDerivAt (f := fun s => 1 / 2 * w s ^ 2) _ hwint
    rw [uIcc_of_le ht]
    exact fun s hs => WaveEnergy.half_sq (hwd s hs)
  have H := WaveEnergy.swap ht hL F hc
  have h1 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := L)
    (show EqOn (fun x => ∫ s in (0 : ℝ)..t, F s x)
      (fun x => 1 / 2 * (u t x ^ 2 + v t x ^ 2) - 1 / 2 * (u 0 x ^ 2 + v 0 x ^ 2))
      (uIcc 0 L) from by rw [uIcc_of_le hL]; exact fun x hx => htime x hx)
  have h2 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := t)
    (show EqOn (fun s => ∫ x in (0 : ℝ)..L, F s x)
      (fun s => -(w s ^ 2) - w s * d s) (uIcc 0 t) from by
        rw [uIcc_of_le ht]; exact fun s hs => hspace s hs)
  rw [h1, h2, intervalIntegral.integral_sub
    ((hT.intervalIntegrable_of_Icc hL).const_mul _) ((h0.intervalIntegrable_of_Icc hL).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (show IntervalIntegrable (fun s => -(w s ^ 2)) volume 0 t from
        (hw.pow 2).neg.intervalIntegrable_of_Icc ht) hwint, intervalIntegral.integral_neg, hwft] at H
  unfold coupledEnergy
  constructor
  · linarith
  · have hn : 0 ≤ ∫ s in (0 : ℝ)..t, w s ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg (w s))
    linarith
