import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The four-draw case of the blind tasting game

Source: https://mathoverflow.net/questions/514921/blind-man-s-binge
Proof and optimal strategies: https://mathoverflow.net/a/516202

A pass discloses the current draw publicly. A drink discloses it only to the
acting player. Both players choose the action before learning the draw.
Their plans below use exactly the information visible at each decision.

Each of the six balanced four-draw orders is equally likely. With two draws
of each type the value to Alice is minus one sixth. The displayed pure
plans guarantee the bound in each direction against all opposing pure
plans and all finite probability mixtures of them.
-/

open scoped BigOperators

namespace BlindGame

/-- A Boolean action is true for pass and false for drink.
A Boolean draw is true for vodka and false for tequila. -/
structure AlicePlan where
  first : Bool
  next : Bool → Bool → Option Bool → Bool

structure BobPlan where
  first : Option Bool → Bool
  next : Option Bool → Bool → Bool → Option Bool → Bool

def publicDraw (passed draw : Bool) : Option Bool :=
  if passed then some draw else none

def passValue (passed draw : Bool) : ℤ :=
  if passed then (if draw then -1 else 1) else 0

def payoff (score : ℤ) : ℤ :=
  if 0 < score then 1 else if score < 0 then -1 else 0

def play (a : AlicePlan) (b : BobPlan) (x₁ x₂ x₃ x₄ : Bool) : ℤ :=
  let public₁ := publicDraw a.first x₁
  let second := b.first public₁
  let public₂ := publicDraw second x₂
  let third := a.next a.first x₁ public₂
  let public₃ := publicDraw third x₃
  let fourth := b.next public₁ second x₂ public₃
  payoff (passValue a.first x₁ + passValue second x₂ + passValue third x₃ + passValue fourth x₄)

def vodkaFirst (a : AlicePlan) (b : BobPlan) : ℤ :=
  play a b true true false false +
  play a b true false true false +
  play a b true false false true

def tequilaFirst (a : AlicePlan) (b : BobPlan) : ℤ :=
  play a b false true true false +
  play a b false true false true +
  play a b false false true true

def payoffSum (a : AlicePlan) (b : BobPlan) : ℤ :=
  vodkaFirst a b + tequilaFirst a b

def drinkSign (vodka : Bool) : ℤ := if vodka then 1 else -1

noncomputable def meanPayoff (a : AlicePlan) (b : BobPlan) : ℝ :=
  (payoffSum a b : ℝ)/6

end BlindGame

namespace OMA.S_mo_514921

open BlindGame

theorem main :
    (∀ (ι : Type*) [Fintype ι] (pass draws : ι → Bool),
      (∑ i, drinkSign (draws i)) = 0 →
      (∑ i, (if pass i then 0 else drinkSign (draws i))) =
        ∑ i, passValue (pass i) (draws i)) ∧
    (∃ a : AlicePlan, ∃ b : BobPlan,
      meanPayoff a b = -(1/6:ℝ) ∧
      (∀ b', -(1/6:ℝ) ≤ meanPayoff a b') ∧
      (∀ a', meanPayoff a' b ≤ -(1/6:ℝ)) ∧
      (∀ (ι : Type*) [Fintype ι] (weight : ι → ℝ) (plan : ι → BobPlan),
        (∀ i, 0 ≤ weight i) → (∑ i, weight i) = 1 →
        -(1/6:ℝ) ≤ ∑ i, weight i * meanPayoff a (plan i)) ∧
      (∀ (ι : Type*) [Fintype ι] (weight : ι → ℝ) (plan : ι → AlicePlan),
        (∀ i, 0 ≤ weight i) → (∑ i, weight i) = 1 →
        (∑ i, weight i * meanPayoff (plan i) b) ≤ -(1/6:ℝ))) := by
  sorry

end OMA.S_mo_514921
