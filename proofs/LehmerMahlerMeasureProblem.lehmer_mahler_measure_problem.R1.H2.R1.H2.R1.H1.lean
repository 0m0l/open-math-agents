import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1
import Mathlib

open Polynomial LehmerMahlerMeasureProblem

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1.H1 := by
  -- Credit: @senamakel, bridge from the golden-mahler-bound-odd README by @stalex444.
  -- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd.lean
  have bridge (p : ℤ[X]) :
      mahlerMeasureZ p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    rfl
  let S : Set ℤ[X] := {p | p.natDegree ≤ 4 ∧ 1 < mahlerMeasureZ p ∧ mahlerMeasureZ p ≤ 2}
  have hfin : S.Finite := by
    apply (Polynomial.finite_mahlerMeasure_le 4 2).subset
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [← bridge, NNReal.coe_ofNat]
    exact hp.2.2
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S mahlerMeasureZ hfin hs
    refine ⟨mahlerMeasureZ p, hp.2.1, ?_⟩
    intro f _ _ _ _ hd h
    by_cases hle : mahlerMeasureZ f ≤ 2
    · exact hmin f ⟨hd.le, h, hle⟩
    · exact hp.2.2.trans (le_of_not_ge hle)
  · refine ⟨2, by norm_num, ?_⟩
    intro f _ _ _ _ hd h
    by_contra! hlt
    exact hs ⟨f, hd.le, h, hlt.le⟩
