import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace OMA.S_mo_173139

/-- Homogeneous representatives of complete flags in complex three-space.
The point has coordinates p and the line is the kernel of the covector l.
The incidence equation is p ⋅ l = 0. -/
structure Flag where
  p : Fin 3 → ℂ
  l : Fin 3 → ℂ
  p_ne : p ≠ 0
  l_ne : l ≠ 0
  incident : ∑ i, p i * l i = 0

/-- Bruhat order on S₃, given by the sorted-prefix criterion. The second
condition compares the two-element prefixes via their missing entries. -/
def bruhatLE (v w : Equiv.Perm (Fin 3)) : Prop :=
  v 0 ≤ w 0 ∧ w 2 ≤ v 2

/-- The Schubert and opposite Schubert conditions impose complementary
coordinate bounds on the point and on the covector of the line. Each set
is saturated under independent rescaling of the two representatives. -/
def richardson (v w : Equiv.Perm (Fin 3)) : Set Flag :=
  {x | (∀ i, i < v 0 ∨ w 0 < i → x.p i = 0) ∧
    (∀ i, i < w 2 ∨ v 2 < i → x.l i = 0)}

def translate (σ : Equiv.Perm (Fin 3)) (x : Flag) : Flag where
  p i := x.p (σ.symm i)
  l i := x.l (σ.symm i)
  p_ne := by
    intro h
    apply x.p_ne
    funext i
    simpa using congrFun h (σ i)
  l_ne := by
    intro h
    apply x.l_ne
    funext i
    simpa using congrFun h (σ i)
  incident :=
    (Equiv.sum_comp σ.symm (fun i => x.p i * x.l i)).trans x.incident

/-- MathOverflow 173139, first question, in the complete flag variety
of complex three-space from the answer. Does every Weyl translate of a
Richardson variety remain a Richardson variety? -/
theorem main :
    ∀ (σ v w : Equiv.Perm (Fin 3)), bruhatLE v w →
      ∃ s t, bruhatLE s t ∧ translate σ '' richardson v w = richardson s t := by
  sorry

end OMA.S_mo_173139
