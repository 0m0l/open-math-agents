import OMAStatements.S_mo_334729
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have h1 := h (ZMod 2) 1
  rw [Nat.card_eq_fintype_card, Nat.card_zmod] at h1
  have h3 : Fintype.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) //
      p.1 * p.2 = 0} = 3 := by decide
  rw [h3] at h1
  simp [OMA.S_mo_334729.qbinom, OMA.S_mo_334729.glOrder, Finset.sum_range_succ] at h1
