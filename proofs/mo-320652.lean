import OMAStatements.S_mo_320652
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro m v e n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [e, n]
    ring
  · intro i
    dsimp only [e, n]
    ring
  · dsimp only [n]
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin (m + 1), (v (i + 1)).2 = ∑ i : Fin (m + 1), (v i).2 :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) (fun i => (v i).2)
    rw [hshift, sub_self]
  · dsimp only [n]
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin (m + 1), (v (i + 1)).1 = ∑ i : Fin (m + 1), (v i).1 :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) (fun i => (v i).1)
    rw [hshift, sub_self, neg_zero]
