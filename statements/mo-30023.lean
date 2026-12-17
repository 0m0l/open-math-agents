import Mathlib

/-!
# About Tarski's axioms A and A' (3)

Source: https://mathoverflow.net/questions/30023
Definitions: https://mathoverflow.net/questions/30020
Credit: @kent234535

This formalizes Question 3, the pairwise equivalence of all sixteen mixed
variants. Each Boolean independently selects the unprimed clause when true
and the primed clause when false. A4 uses non-equipotence, as in the worked
example and Hamkins's correction on the definitions post. The clauses are
interpreted on Mathlib's `ZFSet` in classical Lean.
-/

universe u

namespace OMA.S_mo_30023

def Equipotent (z y : ZFSet.{u}) : Prop :=
  Nonempty (z ≃ y)

/-- Each input set has a witness meeting the four selected clauses. -/
def Variant (c : Bool × Bool × Bool × Bool) : Prop :=
  ∀ x : ZFSet.{u}, ∃ y : ZFSet.{u},
    (if c.1 then x ∈ y else x ⊆ y) ∧
    (if c.2.1 then ∀ z ∈ y, ∀ t ⊆ z, t ∈ y else y.IsTransitive) ∧
    (if c.2.2.1 then ∀ z ∈ y, z.powerset ∈ y
      else ∀ z ∈ y, ∃ w ∈ y, z.powerset ⊆ w) ∧
    (if c.2.2.2 then ∀ z ⊆ y, ¬ Equipotent z y → z ∈ y
      else ∀ z ⊆ y, (¬ ∃ t ⊆ z, Equipotent t y) → z ∈ y)

theorem main : ∀ a b : Bool × Bool × Bool × Bool, Variant.{u} a ↔ Variant.{u} b := by
  sorry

end OMA.S_mo_30023
