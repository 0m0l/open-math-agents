import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Two Humphries words for the group of order 168 in genus three
Source: https://mathoverflow.net/questions/338961/symmetries-of-mcg-in-terms-of-humphries-generators
Credit: @Cameron-Lyons

The author wants explicit words for use in a program. We give
a pair of lengths 18 and 20. Positive letters are used throughout
except for the first letter of the second word. Products act
from right to left.

Use the Dehn–Nielsen–Baer description by outer automorphisms of
the surface group. Take the two-sheeted cover of the disc with
seven simple branch points and cap its one boundary. If t_i are
the standard ordered involutions in the orbifold group of the
disc, x_i = t_i t_{i+1} freely generate its even subgroup. The
relator below is (t_1 ... t_7)^2. We use one-based indices in
words and zero-based Fin indices internally.

The first six curves are the lifts of the consecutive arcs. The
last is one lift of the circle around the first four points. It
meets the fourth chain curve once and misses all the others.
Choose the usual Artin convention t_i ↦ t_i t_{i+1} t_i,
t_{i+1} ↦ t_i. On the even subgroup the half twists upstairs
are the first six substitutions below. The seventh twist changes
only x_4, by prefixing x_2⁻¹ x_1 x_2 x_3. This is the lift on
the return sheet of the based loop t_4. With D = t_1 t_2 t_3 t_4
the return crossing inserts D⁻¹, giving t_4 D⁻¹ t_5 instead of
t_4 t_5. Indeed t_4 D⁻¹ t_4 = x_2⁻¹ x_1 x_2 x_3. The substitutions
fix all choices of paths, sheet and orientation.

We work in the full outer group. Both words are built from these
orientation-preserving mapping classes, so their subgroup lies
in the ordinary mapping class group of the closed surface.
-/

namespace OMA.S_mo_338961

open Function Set
open scoped Classical BigOperators

noncomputable section

abbrev Letter := Fin 6 × Bool
abbrev Word := List Letter
abbrev Images := Fin 6 → Word

/-- Signed, one-based alphabet. Only indices 1 through 6 occur here. -/
def letters (w : List ℤ) : Word := w.map fun z =>
  (⟨(z.natAbs - 1) % 6, Nat.mod_lt _ (by decide)⟩, decide (0 < z))

def boundary : Word := letters [1,3,5,-6,-5,-4,-3,-2,-1,2,4,6]
def rels : Set (FreeGroup (Fin 6)) := {FreeGroup.mk boundary}
abbrev Surface := PresentedGroup rels

def gen (i : Fin 6) : Surface := PresentedGroup.of i
def value (w : Word) : Surface := PresentedGroup.mk rels (FreeGroup.mk w)

def innerGroup : Subgroup (MulAut Surface) := (MulAut.conj (G := Surface)).range

instance : innerGroup.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ f
    refine ⟨f x, ?_⟩
    ext y
    simp [MulAut.conj_apply]

abbrev Outer := MulAut Surface ⧸ innerGroup

/-- Images of the six standard loops under a positive Humphries twist. -/
def standard (i : Fin 7) (j : Fin 6) : Word :=
  match i.val, j.val with
  | 0, 1 => letters [1,2]
  | 1, 0 => letters [1,-2]
  | 1, 2 => letters [2,3]
  | 2, 1 => letters [2,-3]
  | 2, 3 => letters [3,4]
  | 3, 2 => letters [3,-4]
  | 3, 4 => letters [4,5]
  | 4, 3 => letters [4,-5]
  | 4, 5 => letters [5,6]
  | 5, 4 => letters [5,-6]
  | 6, 3 => letters [-2,1,2,3,4]
  | _, _ => [(j,true)]

def Humphries (T : Fin 7 → MulAut Surface) : Prop :=
  ∀ i j, T i (gen j) = value (standard i j)

/-- The requested formulas. -/
def first : List ℤ := [4,3,2,1,1,3,2,3,4,3,5,6,7,4,3,5,4,7]
def second : List ℤ := [-1,7,4,3,2,1,1,2,3,4,5,6,7,4,3,2,5,4,3,1]

def twistIndex (z : ℤ) : Fin 7 := ⟨(z.natAbs-1) % 7, Nat.mod_lt _ (by decide)⟩

def run (T : Fin 7 → MulAut Surface) (w : List ℤ) : Outer :=
  QuotientGroup.mk ((w.map fun z =>
    if 0 < z then T (twistIndex z) else (T (twistIndex z))⁻¹).prod)

def subgroup (T : Fin 7 → MulAut Surface) : Subgroup Outer :=
  Subgroup.closure {run T first, run T second}

theorem main : (∃ T, Humphries T) ∧
    ∀ T, Humphries T → Nat.card (subgroup T) = 168 ∧ IsSimpleGroup (subgroup T) := by
  sorry

end

end OMA.S_mo_338961
