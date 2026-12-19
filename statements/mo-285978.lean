import Mathlib

/-!
# The Metric Extension Lemma of Connes, Gromov and Moscovici
Source: https://mathoverflow.net/questions/285978

The third question asks whether the metric extension assertion holds for
general locally compact metrizable factors. Take the natural numbers and
the real line, with the closed graph of n ↦ 1/(n+1) as the subset. It has a
compatible metric preserving the given horizontal distances, but no metric
on the product can dominate it, preserve the same horizontal distances,
and be continuous in the product topology.

This settles the unrestricted assertion in the third question. The first
two questions about the proposed proof and the suggested additional coarse
density condition are outside the statement. The supplied page has no answer.
-/

namespace OMA.S_mo_285978

noncomputable def level (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

noncomputable def graphPoint (n : ℕ) : ℕ × ℝ := (n, level n)

def Z : Set (ℕ × ℝ) := Set.range graphPoint

theorem main :
    IsClosed Z ∧ ∃ d : MetricSpace Z,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Z) ∧
      (∀ z z' : Z, z.val.2 = z'.val.2 →
        @dist Z d.toDist z z' = dist z.val.1 z'.val.1) ∧
      ¬ ∃ D : MetricSpace (ℕ × ℝ),
        Continuous (fun w : (ℕ × ℝ) × (ℕ × ℝ) => @dist (ℕ × ℝ) D.toDist w.1 w.2) ∧
        (∀ (m n : ℕ) (p : ℝ), @dist (ℕ × ℝ) D.toDist (m, p) (n, p) = dist m n) ∧
        (∀ z z' : Z, @dist Z d.toDist z z' ≤ @dist (ℕ × ℝ) D.toDist z.val z'.val) := by
  sorry

end OMA.S_mo_285978
