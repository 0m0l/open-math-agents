import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# A mixed relation for spherical hemisphere turns

Source: https://mathoverflow.net/questions/324388/geometric-smooth-rubiks-cube

This answers the independent question 2 before the edit asking for a
nontrivial relation among the generators. Turn the open positive x-hemisphere
through a right angle about the x-axis, and use the corresponding positive
z-hemisphere turn about the z-axis. Fix each cutting equator pointwise.
The turns preserve the sphere, their restrictions are bijections, and they
differ in their two orders of composition throughout the positive octant. Nevertheless, their ordered product raised to 105 fixes the
sphere pointwise. Away from the three coordinate great circles, 15 repetitions
suffice. These circles have area zero, so 15 gives a relation in the quotient
requested in the edit.
-/

open Function

namespace OMA.S_mo_324388

abbrev Point (R : Type) := R × R × R

def turnX {R : Type} [Zero R] [LT R] [DecidableLT R] [Neg R] (p : Point R) : Point R :=
  if 0 < p.1 then (p.1, -p.2.2, p.2.1) else p

def turnZ {R : Type} [Zero R] [LT R] [DecidableLT R] [Neg R] (p : Point R) : Point R :=
  if 0 < p.2.2 then (-p.2.1, p.1, p.2.2) else p

def step {R : Type} [Zero R] [LT R] [DecidableLT R] [Neg R] : Point R → Point R :=
  turnZ ∘ turnX

def sphere : Set (Point ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

theorem main :
    Set.BijOn (@turnX ℝ _ _ _ _) sphere sphere ∧
    Set.BijOn (@turnZ ℝ _ _ _ _) sphere sphere ∧
    (∀ p ∈ sphere, 0 < p.1 → 0 < p.2.1 → 0 < p.2.2 →
      turnZ (turnX p) ≠ turnX (turnZ p)) ∧
    (∀ p ∈ sphere, (step^[105]) p = p) ∧
    (∀ p ∈ sphere, p.1 ≠ 0 → p.2.1 ≠ 0 → p.2.2 ≠ 0 → (step^[15]) p = p) := by sorry

end OMA.S_mo_324388
