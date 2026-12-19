import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# The one-arm change of measure for a two-armed Bernoulli bandit

Source: https://mathoverflow.net/questions/250807/how-are-these-two-multi-armed-bandit-problems-similar

Keep the first arm at its mean `p` and raise only the second mean from `q`
to just above `p`. The trajectory laws agree on every history that sampled
only the first arm. For every finite horizon their KL divergence is the
expected number of times the second arm is sampled times its Bernoulli KL.
Changing the first mean to `q` changes the first-arm observation law.

The setup is that of Bubeck and Cesa-Bianchi, Section 2.3 of
https://arxiv.org/abs/1204.5721. The trajectory identity is the two-arm
Bernoulli case of Lemma 15.1 in Lattimore and Szepesvári, Bandit Algorithms.
-/

namespace OMA.S_mo_250807

noncomputable section

open scoped BigOperators

/-- An observation lists the selected arm followed by its binary reward. `false` is arm one. -/
abbrev Obs := Bool × Bool
/-- The probability of selecting arm two, as a function of the newest-first history. -/
abbrev Policy := List Obs → ℝ

def reward (p : ℝ) (r : Bool) : ℝ := if r then p else 1 - p

def arm (p q : ℝ) (a : Bool) : ℝ := if a then q else p

def weight (π : Policy) (p q : ℝ) (past : List Obs) (z : Obs) : ℝ :=
  reward (π past) z.1 * reward (arm p q z.1) z.2

def trajectory (π : Policy) (p q : ℝ) (past : List Obs) : List Obs → ℝ
  | [] => 1
  | z :: zs => weight π p q past z * trajectory π p q (z :: past) zs

/-- Sum a functional over all length-`n` chronological action-reward trajectories. -/
def total (f : List Obs → ℝ) : ℕ → ℝ
  | 0 => f []
  | n + 1 => ∑ z : Obs, total (fun zs => f (z :: zs)) n

def indicators (z : Obs) : ℝ := if z.1 then 1 else 0

def pulls : List Obs → ℝ
  | [] => 0
  | z :: zs => indicators z + pulls zs

def stepLog (q q' : ℝ) (z : Obs) : ℝ :=
  if z.1 then Real.log (reward q z.2 / reward q' z.2) else 0

def logPath (q q' : ℝ) : List Obs → ℝ
  | [] => 0
  | z :: zs => stepLog q q' z + logPath q q' zs

def kl (q q' : ℝ) : ℝ := q * Real.log (q / q') +
  (1 - q) * Real.log ((1 - q) / (1 - q'))

/-- Finite-history KL in the direction from the original instance to the alternative. -/
def historyKL (π : Policy) (p q q' : ℝ) (n : ℕ) : ℝ :=
  total (fun zs => trajectory π p q [] zs *
    Real.log (trajectory π p q [] zs / trajectory π p q' [] zs)) n

def expectedPulls (π : Policy) (p q : ℝ) (n : ℕ) : ℝ :=
  total (fun zs => trajectory π p q [] zs * pulls zs) n

theorem main :
    ∀ (π : Policy), (∀ past, 0 ≤ π past ∧ π past ≤ 1) →
    ∀ (p q ε : ℝ), 0 ≤ q → q < p → p < 1 → 0 < ε →
    ∃ q' : ℝ, p < q' ∧ q' < 1 ∧ kl q q' ≤ (1 + ε) * kl q p ∧
      (∀ n : ℕ,
        total (trajectory π p q []) n = 1 ∧ total (trajectory π p q' []) n = 1 ∧
        historyKL π p q q' n = expectedPulls π p q n * kl q q' ∧
        historyKL π p q q' n ≤ expectedPulls π p q n * ((1 + ε) * kl q p)) ∧
      (∀ zs : List Obs,
        0 ≤ trajectory π p q [] zs ∧ 0 ≤ trajectory π p q' [] zs ∧
        ((∀ z ∈ zs, z.1 = false) → trajectory π p q [] zs = trajectory π p q' [] zs)) ∧
      reward (arm p q false) true ≠ reward (arm q q' false) true := by
  sorry

end

end OMA.S_mo_250807
