import Mathlib

/-!
# Is the set of real-valued lower semi-continuous functions measurable in epigraph topology?
Source: https://mathoverflow.net/questions/104582

No. The ambient subtype consists of all lower semicontinuous functions from the unit
interval to the extended nonnegative reals. Its topology is the Fell topology pulled
back along the finite-height epigraph map, with the open-hit and compact-miss subbasis.
The subset in question consists of the functions that never take the value infinity.
A reduction from the diagonal of the universal analytic relation shows that this subset
is not Borel. The separate request for an alternative topology is left open here.
There is no posted answer.
-/

namespace OMA.S_mo_104582

open Set
open scoped NNReal ENNReal

abbrev LSC := {f : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ // LowerSemicontinuous f}

def epi (f : LSC) : Set (Set.Icc (0 : ℝ) 1 × ℝ≥0) :=
  {z | f.1 z.1 ≤ (z.2 : ℝ≥0∞)}

def epiTopology : TopologicalSpace LSC :=
  TopologicalSpace.generateFrom
    ({s | ∃ U : Set (Set.Icc (0 : ℝ) 1 × ℝ≥0), IsOpen U ∧
      s = {f | (epi f ∩ U).Nonempty}} ∪
     {s | ∃ K : Set (Set.Icc (0 : ℝ) 1 × ℝ≥0), IsCompact K ∧
      s = {f | Disjoint (epi f) K}})

theorem main :
    ¬ @MeasurableSet LSC (@borel LSC epiTopology) {f | ∀ x, f.1 x ≠ ⊤} := by
  sorry

end OMA.S_mo_104582
