import OMAStatements.S_mo_207382
import Mathlib
open OMA.S_mo_207382 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_207382.main := by
  intro n p q _ _ _ X H _ μ _ ν _ h₁ h₂ T hT
  have nn (B : Mat p q) : 0 ≤ frobSq B := by unfold frobSq; positivity
  have hh := lintegral_mono (μ := ν) (f := fun _ => ENNReal.ofReal (frobSq H) + ENNReal.ofReal (frobSq H)) (g := fun y => ENNReal.ofReal (frobSq (T y - H)) + ENNReal.ofReal (frobSq (T y - -H))) fun y => by
    dsimp only
    rw [← ENNReal.ofReal_add (nn _) (nn _), ← ENNReal.ofReal_add (nn _) (nn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [frobSq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by simp; nlinarith [sq_nonneg (T y i j)]
  rw [lintegral_const, add_mul, lintegral_add_left (by simp only [frobSq, Matrix.sub_apply]; fun_prop)] at hh
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [two_mul, two_mul]
  exact hh.trans (add_le_add ((lintegral_mono' h₁ le_rfl).trans (le_max_left _ _)) ((lintegral_mono' h₂ le_rfl).trans (le_max_right _ _)))
