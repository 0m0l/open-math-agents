import OMAStatements.S_arxiv_2501_12805
import Mathlib

open OMA.S_arxiv_2501_12805 MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12805.main := by
  intro d hd φ hφ hsup E hE p q s hp hpq hdual hs
  have hz : φ = 0 := by
    apply hφ.analyticOnNhd.eq_of_eventuallyEq (g := 0) (z₀ := 0) analyticOnNhd_const
    filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with x hx
    have hn : x ∉ tsupport φ := fun h => (not_lt_of_ge (le_of_lt hx)) (hsup h).1
    exact image_eq_zero_of_notMem_tsupport hn
  subst φ
  refine ⟨1, zero_lt_one, ?_⟩
  intro j hj F hF f
  have hq : 0 < q := lt_of_lt_of_le (lt_trans zero_lt_one hp) hpq
  have hw (t : ℝ) : localizedHalfWave 0 j t f = 0 := by
    funext x
    simp [localizedHalfWave]
  simp [hw, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]
  simp_all
