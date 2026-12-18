import OMAStatements.S_mo_94992
import Mathlib

/-!
Proof by induction on the list. For the empty list both sides are 1 at target 0 and 0 elsewhere.
For `a :: xs`, `sublists' (a :: xs) = sublists' xs ++ map (cons a) (sublists' xs)`; the first part
counts the subsets of `xs` with sum `target`, the second those with sum `target - a`, which is the
table update `old target + old (target - a)`.
-/

namespace OMA.P94992
open OMA.S_mo_94992

theorem table (xs : List ℤ) : ∀ target : ℤ,
    subsetSumTable xs target = (xs.sublists').countP (fun ys => decide (ys.sum = target)) := by
  induction xs with
  | nil =>
    intro t
    by_cases h : t = 0
    · subst h; simp [subsetSumTable]
    · have h' : (0 : ℤ) ≠ t := fun e => h e.symm
      simp [subsetSumTable, h', h]
  | cons a xs ih =>
    intro t
    simp only [subsetSumTable, Finsupp.onFinset_apply]
    rw [ih, ih, List.sublists'_cons, List.countP_append, List.countP_map]
    congr 1
    have hf : ((fun ys : List ℤ => decide (ys.sum = t)) ∘ List.cons a) =
        fun ys => decide (ys.sum = t - a) := by
      funext ys
      have e : (a :: ys).sum = t ↔ ys.sum = t - a := by
        rw [List.sum_cons]; constructor <;> intro h <;> omega
      simp only [Function.comp_apply]
      exact decide_eq_decide.mpr e
    rw [hf]

end OMA.P94992

theorem OMA.solution : type_of% @OMA.S_mo_94992.main := fun xs target => OMA.P94992.table xs target
