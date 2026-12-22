import Mathlib

/-!
# MathOverflow 451132: nonadaptive group tests at fixed prevalence

Source: https://mathoverflow.net/questions/451132
Can a fixed prevalence p strictly between zero and one admit nonadaptive group testing
with a fixed probability of exact recovery bounded away from zero and asymptotically
fewer than n tests by a constant factor? The question also asks about erroneous test
results. We model those by independent bit flips at a fixed rate, with rate zero giving
the noiseless question. Each test is a subset of the finite set of items, and a decoder
maps the vector of test results to a subset of the items. A product of Bernoulli weights
gives each possible defective set and each possible set of flipped tests its probability.
There was no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_451132

open Finset Filter
open scoped Topology

noncomputable def weight {I : Type} [DecidableEq I] (p : ℝ) (A X : Finset I) : ℝ :=
  p ^ X.card * (1 - p) ^ (A \ X).card

noncomputable def average {I : Type} [DecidableEq I] (p : ℝ) (A : Finset I)
    (f : Finset I → ℝ) : ℝ :=
  ∑ X ∈ A.powerset, weight p A X * f X

def result {I J : Type} [DecidableEq I] (T : J → Finset I) (X : Finset I) (j : J) : Bool :=
  decide ((T j ∩ X).Nonempty)

noncomputable def success {n m : ℕ} (p q : ℝ) (T : Fin m → Finset (Fin n))
    (D : (Fin m → Bool) → Finset (Fin n)) : ℝ :=
  average q univ fun W =>
    average p univ fun X =>
      if D (fun j => Bool.xor (result T X j) (decide (j ∈ W))) = X then 1 else 0

theorem main : ∃ (p q ε α : ℝ) (m : ℕ → ℕ)
    (T : ∀ n, Fin (m n) → Finset (Fin n))
    (D : ∀ n, (Fin (m n) → Bool) → Finset (Fin n)),
    0 < p ∧ p < 1 ∧ 0 ≤ q ∧ q < 1 ∧ 0 < ε ∧ ε < 1 ∧ 0 < α ∧ α < 1 ∧
    (∀ n, Function.Injective (T n)) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 α) ∧
    ∀ᶠ n in atTop, 1 - ε ≤ success p q (T n) (D n) := by
  sorry

end OMA.S_mo_451132
