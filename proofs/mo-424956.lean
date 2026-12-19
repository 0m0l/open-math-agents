import OMAStatements.S_mo_424956
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

open ProbabilityTheory MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro ε _ hε n l u hw cover
  have covered (t : ℝ) : ∃ k, ∀ x,
      l k x ≤ cdf (Measure.dirac t) x ∧ cdf (Measure.dirac t) x ≤ u k x :=
    cover _ (monotone_cdf _) (cdf (Measure.dirac t)).right_continuous
      (tendsto_cdf_atBot _) (tendsto_cdf_atTop _)
  choose k hk using covered
  have sep {s t : ℝ} (h : s < t) (e : k s = k t) : False := by
    have hu := (hk s s).2
    have hl := (hk t s).1
    simp [cdf_eq_real, measureReal_def, Set.indicator_apply, not_le.mpr h] at hu hl
    rw [e] at hu
    have wb := (abs_le.mp (hw (k t) s)).2
    linarith
  exact (Finite.of_injective k (fun s t e => le_antisymm
    (le_of_not_gt fun h => sep h e.symm) (le_of_not_gt fun h => sep h e))).false
