import Mathlib

/-!
# Memory of uniformly random Dyck paths

Source: https://mathoverflow.net/questions/127029 (Alex R., CC BY-SA).
Credit: @shingokmg

Consider uniform Dyck paths of length `2n`, with the steps numbered from 1.
Condition on a specified feasible prefix of length `k`. The question is whether the
conditional and unconditional probabilities of the step at time `t` approach each
other as `n` grows, when `k = o(n)` and `k = o(t)`. The prefix and the time may
depend on `n`. The main statement captures the Dyck-path question, with probabilities
given by the ratios of the relevant finite counts.
-/

open Filter Finset
open scoped Topology

namespace OMA.S_mo_127029

abbrev PathOfSize (n : ℕ) := {p : DyckWord // p.semilength = n}

/-- The `t`th step, in the one-based convention of the source. -/
def TakesStep {n : ℕ} (p : PathOfSize n) (t : ℕ) (x : DyckStep) : Prop :=
  p.val.toList[t - 1]? = some x

/-- The paths whose initial steps coincide with the prescribed prefix. -/
noncomputable def completions (n : ℕ) (initial : List DyckStep) : Finset (PathOfSize n) := by
  classical
  exact univ.filter (fun p => p.val.toList.take initial.length = initial)

/-- The probability of a step under the uniform law on the given finite family. -/
noncomputable def stepProbability {n : ℕ}
    (paths : Finset (PathOfSize n)) (t : ℕ) (x : DyckStep) : ℝ := by
  classical
  exact ((paths.filter (fun p => TakesStep p t x)).card : ℝ) / paths.card

theorem main :
    ∀ (initial : ℕ → List DyckStep) (t : ℕ → ℕ),
      (∀ᶠ n in atTop, (initial n).length < t n ∧ t n ≤ 2 * n ∧
        (completions n (initial n)).Nonempty) →
      Tendsto (fun n => ((initial n).length : ℝ) / n) atTop (𝓝 0) →
      Tendsto (fun n => ((initial n).length : ℝ) / t n) atTop (𝓝 0) →
      ∀ x : DyckStep, Tendsto (fun n =>
        |stepProbability (completions n (initial n)) (t n) x -
          stepProbability (Finset.univ : Finset (PathOfSize n)) (t n) x|) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_127029
