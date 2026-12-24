import FormalConjectures.ErdosProblems.«1048»
open Metric
open Polynomial Erdos1043
theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two_is_best := by
  intro n hn
  rw [show levelSet ((X : ℂ[X]) ^ n) = closedBall 0 1 by ext; simp [levelSet, pow_le_one_iff_of_nonneg, show n ≠ 0 by omega], isPreconnected_closedBall.connectedComponentIn (by simp), ← ENNReal.ofReal_toReal isBounded_closedBall.ediam_ne_top, ← diam]
  norm_num [diam_closedBall_eq]
