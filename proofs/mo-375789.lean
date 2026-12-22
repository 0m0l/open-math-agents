import OMAStatements.S_mo_375789
import Mathlib

def OMA.B375789 : Subgroup (DihedralGroup 6) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.sr 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl <;> decide

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_375789.main := by
  intro h
  have hB : ((OMA.B375789 : Set (DihedralGroup 6))) =
      ((({1, DihedralGroup.sr 0} : Finset (DihedralGroup 6))) : Set (DihedralGroup 6)) := by
    ext g
    simp [OMA.B375789]
  have key := h (DihedralGroup 6) OMA.B375789 (DihedralGroup.r 1) (DihedralGroup.r 2)
  have hBc : Nat.card OMA.B375789 =
      (({1, DihedralGroup.sr 0} : Finset (DihedralGroup 6))).card := by
    rw [← SetLike.coe_sort_coe, hB, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hBc, hB, ← Finset.coe_singleton, ← Finset.coe_singleton] at key
  simp only [← Finset.coe_mul, Finset.disjoint_coe, Nat.card_coe_set_eq,
    Set.ncard_coe_finset] at key
  have := key (by decide)
  revert this
  decide
