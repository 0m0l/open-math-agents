import Mathlib.Data.Fin.Init
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

/-!
# Connected traces of two surgeries on circles
Source: https://mathoverflow.net/questions/424586/about-connected-cobordism-and-surgery
Credit: @Cameron-Lyons

Unparametrized, unlabelled circles, no orientation restriction. Fix
the critical values, since a level-preserving map cannot move them.
Use the cutting description by Morse blocks and product collars.

Distinct heights: the two blocks must be joined by at least one
circle, with no spectator component. A block is a merge (0), split
(1), or one-to-one twisted band (2). Also allow 3 for a birth below
or a death above when using the convention including extrema.
Record a sign on each joining circle. There are two such circles
only for a split followed by a merge. One may interchange them or
reverse all signs together by reflecting a block. All remaining
legs end freely at the boundary.

Equal heights: cut out the two saddle crosses at the critical
level. The eight ends are paired by the complementary arcs.
The two smoothings on four arms are xor by 1 and xor by 2.
The permitted local relabellings preserve both. Connectedness
means there is a through arc and no extra circles. Record just
the through arcs, since any remaining two ends at a saddle must
pair locally.

See the proof header for the dictionary with diffeomorphisms.
-/

namespace OMA.S_mo_424586

open Function Set
open scoped Classical

noncomputable section

abbrev Arm := Fin 4
abbrev Stack := Arm × Arm × Bool × Option Bool

def admissible (d : Stack) : Prop :=
  d.2.2.2 = none ∨ (d.1 = 1 ∧ d.2.1 = 0)

def bands (d : Stack) : Prop := admissible d ∧ d.1 ≠ 3 ∧ d.2.1 ≠ 3

def signs (d : Stack) : List Bool := d.2.2.1 :: d.2.2.2.toList

def sameStack (d e : Stack) : Prop :=
  d.1 = e.1 ∧ d.2.1 = e.2.1 ∧ ∃ t : Bool,
    let l := (signs d).map (fun x => xor t x)
    signs e = l ∨ signs e = l.reverse

def stackNo (d : Stack) : ℕ :=
  match d.2.2.2 with
  | some b => if d.2.2.1 = b then 9 else 10
  | none =>
    if d.1 = 3 then 11 + d.2.1.val
    else if d.2.1 = 3 then 15 + d.1.val
    else 3*d.1.val + d.2.1.val

abbrev EndPt := Bool × Arm
abbrev Level := (Arm × Arm × Arm × Arm) ⊕ Equiv.Perm Arm

def paired (F : EndPt → EndPt) : Prop :=
  Involutive F ∧ (∀ x, F x ≠ x) ∧ ∃ a b, F (false,a) = (true,b)

def legal : Level → Prop
  | .inl (a,b,c,d) => a ≠ b ∧ c ≠ d
  | .inr _ => True

def wire : Level → Arm → Arm → Prop
  | .inl (a,b,c,d), x, y => (x = a ∧ y = c) ∨ (x = b ∧ y = d)
  | .inr p, x, y => p x = y

def localSym (s : Arm → Arm) : Prop :=
  Bijective s ∧ ∀ x : Arm,
    s (x ^^^ 1) = s x ^^^ 1 ∧ s (x ^^^ 2) = s x ^^^ 2

def direct (d e : Level) : Prop :=
  ∃ s t : Arm → Arm, localSym s ∧ localSym t ∧
    ∀ x y, wire d x y ↔ wire e (s x) (t y)

def swapEnds : Level → Level
  | .inl (a,b,c,d) => .inl (c,d,a,b)
  | .inr p => .inr p.symm

def sameLevel (d e : Level) : Prop := direct d e ∨ direct (swapEnds d) e

def pairNo (a b : Arm) : ℕ :=
  if min a b = 1 then (max a b).val - 1
  else if min a b = 2 then (max a b).val + 1 else 5

def levelNo : Level → ℕ
  | .inl (a,b,c,d) => pairNo (a ^^^ b) (c ^^^ d)
  | .inr p =>
    if p 1 = p 0 ^^^ 1 then (if p 2 = p 0 ^^^ 2 then 6 else 7)
    else if p 2 = p 0 ^^^ 2 then 8 else if p 3 = p 0 ^^^ 3 then 9 else 10

theorem main :
    (∀ d, admissible d → ∀ e, admissible e → (sameStack d e ↔ stackNo d = stackNo e)) ∧
    stackNo '' {d | bands d} = Iio 11 ∧ stackNo '' {d | admissible d} = Iio 18 ∧
    (∀ F, paired F → ∃ d, legal d ∧ ∀ x y, F (false,x) = (true,y) ↔ wire d x y) ∧
    (∀ d, legal d → ∀ e, legal e → (sameLevel d e ↔ levelNo d = levelNo e)) ∧
    levelNo '' {d | legal d} = Iio 11 := by
  sorry

end

end OMA.S_mo_424586
