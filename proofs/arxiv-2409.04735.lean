import OMAStatements.S_arxiv_2409_04735
import Mathlib

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735.main := by
  intro G X _ _ _ _ s n h
  have h1 : Nat.card (orbit G (s + n)) * Nat.card (stabilizer G (s + n)) = Nat.card G := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm]
    exact Subgroup.card_mul_index _
  have h2 : Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer (stabilizer G s) n) =
      Nat.card (stabilizer G s) := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm]
    exact Subgroup.card_mul_index _
  have h3 : Nat.card (stabilizer (stabilizer G s) n) = Nat.card (stabilizer G (s + n)) := by
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨(x.1 : G), by
        rw [mem_stabilizer_iff, smul_add]
        have hs : (x.1 : G) • s = s := x.1.2
        have hn : (x.1 : G) • n = n := x.2
        rw [hs, hn]⟩
      invFun := fun g => ⟨⟨g.1, (h g.1 g.2).1⟩, (h g.1 g.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer G (s + n)) := by
    rw [← h3, h2]
    exact Nat.card_pos
  rw [← h1, ← h2, h3,
    show Nat.card (orbit G (s + n)) * Nat.card (stabilizer G (s + n)) *
        Nat.card (orbit (stabilizer G s) n) =
      Nat.card (orbit G (s + n)) *
        (Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer G (s + n))) by ring,
    Nat.mul_div_cancel _ hpos]
