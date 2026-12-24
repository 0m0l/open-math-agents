import OMAStatements.S_mo_320652
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring

open OMA.S_mo_320652

namespace OMA.P_mo_320652

theorem sum_edge {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i, (f (i + 1) - f i)) = 0 := by
  have h : (∑ i, f (i + 1)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) f
  rw [Finset.sum_sub_distrib, h, sub_self]

end OMA.P_mo_320652

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro m v
  dsimp
  refine ⟨?_, ?_, P_mo_320652.sum_edge (fun i => (v i).2), ?_⟩
  · intro i
    ring
  · intro i
    ring
  · rw [Finset.sum_neg_distrib, P_mo_320652.sum_edge (fun i => (v i).1), neg_zero]
