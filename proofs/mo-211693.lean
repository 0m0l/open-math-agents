import OMAStatements.S_mo_211693
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

open OMA.S_mo_211693
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_211693.main := by
  classical
  intro A B _ _ _ _ i θ u v
  constructor
  · let e (s : ℤ → B) (k : ℤ) : ENNReal :=
      ENNReal.ofReal ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
        (‖i (s k)‖ ^ 2 + ((2 : ℝ) ^ k) ^ 2 * ‖s k‖ ^ 2))
    have split (s : ℤ → B × B) :
        (∑' k : ℤ, ENNReal.ofReal
          ((2 : ℝ) ^ (-2 * θ * (k : ℝ)) *
            ((‖i (s k).1‖ ^ 2 + ‖i (s k).2‖ ^ 2) +
              ((2 : ℝ) ^ k) ^ 2 * (‖(s k).1‖ ^ 2 + ‖(s k).2‖ ^ 2)))) =
        (∑' k, e (fun n => (s n).1) k) + ∑' k, e (fun n => (s n).2) k := by
      rw [← ENNReal.tsum_add]
      apply tsum_congr
      intro k
      dsimp [e]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    change j2NormSqProd i θ (u, v) =
      (⨅ (s : ℤ → B) (_ : HasSum (fun k => i (s k)) u), ∑' k, e s k) +
      (⨅ (s : ℤ → B) (_ : HasSum (fun k => i (s k)) v), ∑' k, e s k)
    unfold j2NormSqProd
    simp_rw [split]
    apply le_antisymm
    · rw [ENNReal.iInf₂_add]
      simp_rw [ENNReal.add_iInf₂]
      refine le_iInf₂ fun s hs => le_iInf₂ fun t ht => ?_
      exact iInf_le_of_le (fun k => (s k, t k))
        (iInf_le_of_le (hs.prodMk ht) le_rfl)
    · refine le_iInf₂ fun s hs => add_le_add ?_ ?_
      · exact iInf_le_of_le (fun k => (s k).1)
          (iInf_le_of_le (hs.mapL (ContinuousLinearMap.fst ℝ A A)) le_rfl)
      · exact iInf_le_of_le (fun k => (s k).2)
          (iInf_le_of_le (hs.mapL (ContinuousLinearMap.snd ℝ A A)) le_rfl)
  · have split (t : ℝ) : k2FuncSqProd i t (u, v) =
        k2FuncSq i t u + k2FuncSq i t v := by
      let e (x : A) (a : B) := ENNReal.ofReal (‖x - i a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2)
      have h (a : B × B) :
          ENNReal.ofReal ((‖u - i a.1‖ ^ 2 + ‖v - i a.2‖ ^ 2) +
            t ^ 2 * (‖a.1‖ ^ 2 + ‖a.2‖ ^ 2)) = e u a.1 + e v a.2 := by
        dsimp [e]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      change (⨅ a : B × B, _) = (⨅ a : B, e u a) + ⨅ a : B, e v a
      simp_rw [h]
      rw [ENNReal.iInf_add]
      simp_rw [ENNReal.add_iInf]
      apply le_antisymm
      · exact le_iInf₂ fun a b => iInf_le _ (a, b)
      · exact le_iInf fun a => iInf_le_of_le a.1 (iInf_le _ a.2)
    have km (x : A) : Measurable (fun t : ℝ => k2FuncSq i t x) := by
      apply UpperSemicontinuous.measurable
      unfold k2FuncSq
      apply upperSemicontinuous_iInf
      intro a
      apply Continuous.upperSemicontinuous
      exact ENNReal.continuous_ofReal.comp (continuous_const.add
        ((continuous_id.pow 2).mul continuous_const))
    have wm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-2 * θ - 1))) := by
      apply ENNReal.continuous_ofReal.measurable.comp
      apply measurable_of_countable_not_continuousAt
      refine (Set.countable_singleton (0 : ℝ)).mono ?_
      intro t ht
      by_contra hn
      exact ht (Real.continuousAt_rpow_const t _ (Or.inl hn))
    unfold k2NormSqProd k2NormSq
    simp_rw [split, mul_add]
    exact lintegral_add_left (wm.mul (km u)) _
