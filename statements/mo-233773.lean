import Mathlib

/-!
# Extracting a deterministic optimal policy from a randomized policy

Source: MathOverflow question 233773 (https://mathoverflow.net/questions/233773).
In a finite discounted MDP, take any positive-probability action of an
optimal stationary policy at each state. Each such deterministic selector
has the same Bellman value, and that value dominates the value of every
stationary randomized policy.
-/

namespace OMA.S_mo_233773

open Finset

def actionValue {S A : Type*} [Fintype S] (γ : ℝ)
    (r : S → A → ℝ) (P : S → A → S → ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s', P s a s' * v s'

def stochastic {S A : Type*} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ ∀ s, ∑ a, π s a = 1

def evaluates {S A : Type*} [Fintype S] [Fintype A] (γ : ℝ)
    (r : S → A → ℝ) (P : S → A → S → ℝ) (π : S → A → ℝ) (v : S → ℝ) : Prop :=
  ∀ s, v s = ∑ a, π s a * actionValue γ r P v s a

theorem main :
    ∀ (S A : Type) [Fintype S] [Fintype A] (γ : ℝ)
      (r : S → A → ℝ) (P : S → A → S → ℝ) (π : S → A → ℝ) (v : S → ℝ),
      0 ≤ γ → γ < 1 →
      (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) →
      stochastic π → evaluates γ r P π v →
      (∀ s a, actionValue γ r P v s a ≤ v s) →
      (∃ d : S → A, ∀ s, 0 < π s (d s)) ∧
      (∀ d : S → A, (∀ s, 0 < π s (d s)) →
        (∀ s, v s = actionValue γ r P v s (d s))) ∧
      (∀ η w, stochastic η → evaluates γ r P η w → ∀ s, w s ≤ v s) := by
  sorry

end OMA.S_mo_233773
