import OMAStatements.S_mo_121964

-- SPDX-License-Identifier: Apache-2.0
-- Left to Solve, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- MathOverflow 121964 by mottmath. https://mathoverflow.net/questions/121964
-- Statement and first disproof by @AndrewG179 (diagonal and antidiagonal couplings).
-- https://github.com/lefttosolve2/open-math-agents/pull/170801
-- Based on @jacksundaynature's shorter proof, https://lefttosolve.com/r/18816
-- Shortened by @science-prince. The sums have Gaussian variances 4 and 0.
open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121964.main) := by
  intro h
  have := h ((gaussianReal 0 1).map fun x => (x, x))
    ((gaussianReal 0 1).map fun x => (x, -x)) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try exact Measure.isProbabilityMeasure_map (by fun_prop)
  all_goals simp (disch := fun_prop) [Measure.map_map, Function.comp_def, gaussianReal_map_neg,
    ← two_mul, gaussianReal_map_const_mul] at *
  rw [← gaussianReal_zero_var, gaussianReal_ext_iff] at this
  norm_num [NNReal.eq_iff] at this
