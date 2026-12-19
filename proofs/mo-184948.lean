import OMAStatements.S_mo_184948
import Mathlib

open OMA.S_mo_184948

theorem OMA.key {n : ℕ} {a b : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk a b) :
    ((inversions b : ℤ) ≤ inversions a + p.length) ∧
    (ascends p ↔ (inversions b : ℤ) = inversions a + p.length) := by
  induction p with
  | nil => simp [ascends]
  | @cons x c y h q ih =>
    simp only [ascends, SimpleGraph.Walk.length_cons]
    rcases h with h | h
    · have := h.2
      constructor
      · push_cast; omega
      · rw [ih.2]; constructor
        · rintro ⟨_, e⟩; push_cast; omega
        · intro e; exact ⟨h, by push_cast at e; omega⟩
    · have := h.2
      constructor
      · push_cast; omega
      · constructor
        · rintro ⟨h', _⟩; have := h'.2; omega
        · intro e; push_cast at e; omega

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
  classical
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  rw [(OMA.key p).2]
  simp only [Set.mem_setOf_eq]
  omega
