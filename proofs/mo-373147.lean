import OMAStatements.S_mo_373147
import Mathlib

/-!
Lower bound: the vertex colouring of a total colouring is injective, so `n ≤ k`.
Upper bound for `n = 2m + 1`: colour vertex `i` by `i + i` and edge `ij` by `i + j` in `Fin n`.
Since `(m + 1) * 2 = n + 1 = 1` in `Fin n`, doubling is injective, so vertex colours are distinct;
the other conditions follow from cancellation of addition.
-/

open Fin.NatCast in
open Fin.CommRing in
theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  refine ⟨?_, ?_⟩
  · have h0 : 2 * (m : Fin (2 * m + 1)) + 1 = 0 := by exact_mod_cast Fin.natCast_self (2 * m + 1)
    have key : ∀ x : Fin (2 * m + 1), x = ((m : Fin (2 * m + 1)) + 1) * (x + x) := by
      intro x
      linear_combination (-x) * h0
    refine ⟨fun i => i + i, fun i j => i + j, fun i j => add_comm i j, ?_, ?_, ?_⟩
    · intro i j hij h
      have h' : i + i = j + j := h
      apply hij
      calc i = ((m : Fin (2 * m + 1)) + 1) * (i + i) := key i
        _ = ((m : Fin (2 * m + 1)) + 1) * (j + j) := by rw [h']
        _ = j := (key j).symm
    · intro i j hij h
      exact hij (add_left_cancel h).symm
    · intro i j l _ _ hjl h
      exact hjl (add_left_cancel h)
  · intro k hk
    obtain ⟨cv, ce, -, hv, -, -⟩ := hk
    have hinj : Function.Injective cv := fun i j h => by
      by_contra hne
      exact hv i j hne h
    have := Fintype.card_le_of_injective cv hinj
    rwa [Fintype.card_fin, Fintype.card_fin] at this
