import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A second-order sparse multinomial assignment bound

Source: https://mathoverflow.net/questions/422483

An outcome assigns each of the m labeled balls to one of the n by n cells.
All outcomes are equally likely. A permutation selects one cell in each
row and column, and its score counts all balls in those cells.

Write q = 2(n-1)/n² for the probability that two balls are in incompatible
cells. The expected number of balls missed by the optimal permutation lies
between `(m.choose 2) q - m ((m-1).choose 2) q²` and `(m.choose 2) q`.

Consequently, if m is at least two and m = o(n), the expected loss is
asymptotic to m(m-1)/n. This refines the very sparse first-order optimal-value
asymptotic of Lifshits and Mordant (https://doi.org/10.1017/jpr.2023.26).
-/

namespace OMA.S_mo_422483

open Finset Filter Topology
open scoped BigOperators

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev Placement (m n : ℕ) := Fin m → Cell n

def selected {m n : ℕ} (z : Placement m n) (π : Equiv.Perm (Fin n)) : Finset (Fin m) :=
  univ.filter fun i => π (z i).1 = (z i).2

noncomputable def optimalScore {m n : ℕ} (z : Placement m n) : ℕ :=
  univ.sup fun π : Equiv.Perm (Fin n) => (selected z π).card

noncomputable def mean {m n : ℕ} (f : Placement m n → ℝ) : ℝ :=
  (∑ z, f z) / (Fintype.card (Placement m n) : ℝ)

noncomputable def conflictProb (n : ℕ) : ℝ :=
  2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2

noncomputable def normalizedLoss (m n : ℕ) : ℝ :=
  mean (fun z : Placement m n => (m : ℝ) - optimalScore z) /
    ((m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))

theorem main :
    (∀ (m n : ℕ), 0 < n →
      (m.choose 2 : ℝ) * conflictProb n -
          (m : ℝ) * ((m - 1).choose 2 : ℝ) * conflictProb n ^ 2
        ≤ mean (fun z : Placement m n => (m : ℝ) - optimalScore z) ∧
        mean (fun z : Placement m n => (m : ℝ) - optimalScore z)
          ≤ (m.choose 2 : ℝ) * conflictProb n) ∧
    (∀ m : ℕ → ℕ,
      Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, 2 ≤ m n) →
      Tendsto (fun n => normalizedLoss (m n) n) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_422483
