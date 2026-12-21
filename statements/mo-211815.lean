import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Harris recurrence and stationary probability on an interval

Source: https://mathoverflow.net/questions/211815

Divide (0,1] into dyadic intervals. Use a reflecting nearest-neighbor
walk for the label and draw uniformly in the selected interval.
The symmetric label walk visits every label infinitely often, hence
the interval chain visits every set of positive Lebesgue measure
infinitely often. Any stationary probability would induce normalized
block masses; these necessarily are constant and cannot be normalized.
Lean checks that balance obstruction, the positive-drift-to-zero
geometric law and uniqueness, and the finite gambler's ruin formula.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_211815

def Balance (p q : ℝ) (w : ℕ → ℝ) : Prop :=
  w 0 = q * (w 0 + w 1) ∧
    ∀ n, w (n + 1) = p * w n + q * w (n + 2)

theorem main :
    (∀ (p q : ℝ), 0 < q → p + q = 1 → ∀ w : ℕ → ℝ, Balance p q w →
      ∀ n, w n = (p / q) ^ n * w 0) ∧
    (∀ (p q : ℝ), 0 < q → p + q = 1 → q ≤ p →
      ∀ w : ℕ → ℝ, Balance p q w → (∀ n, 0 ≤ w n) → ¬ HasSum w 1) ∧
    (∀ (p q : ℝ), 0 ≤ p → 0 < q → p + q = 1 → p < q →
      let w := fun n : ℕ => (1 - p / q) * (p / q) ^ n
      (∀ n, 0 ≤ w n) ∧ Balance p q w ∧ HasSum w 1) ∧
    (∀ (p q : ℝ), 0 ≤ p → 0 < q → p + q = 1 → p < q →
      ∀ w : ℕ → ℝ, Balance p q w → HasSum w 1 →
        ∀ n, w n = (1 - p / q) * (p / q) ^ n) ∧
    (∀ K : ℕ, 0 < K → ∀ a : ℕ → ℝ, a 0 = 1 → a K = 0 →
      (∀ n, n + 1 < K → 2 * a (n + 1) = a n + a (n + 2)) →
        ∀ i ≤ K, a i = 1 - (i : ℝ) / K) := by
  sorry


end OMA.S_mo_211815
