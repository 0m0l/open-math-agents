import OMAReductions.R_oeis_a267970_R2_H1_R1
import Mathlib

-- Credit: @pankajarm
open OMA.S_oeis_a267970 Function Finset

/-- Among sets of the same size, consecutive odd numbers starting at three
give the largest ratio of the product to its shift by two. -/
theorem OMA.solution : OMA.R_oeis_a267970_R2_H1_R1.H2 := by
  intro s hs
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have hnot : a ∉ s := fun h => (lt_irrefl a) (hmax a h)
    obtain ⟨ha, hodd⟩ := hs a (Finset.mem_insert_self _ _)
    have hsmall : ∀ x ∈ s, 2 < x ∧ x % 2 = 1 :=
      fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hcard : s.card ≤ (Finset.range ((a - 3) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x - 3) / 2)
      · intro x hx
        obtain ⟨hx3, hxo⟩ := hsmall x hx
        have hxlt := hmax x hx
        exact Finset.mem_range.mpr (show (x - 3) / 2 < (a - 3) / 2 by omega)
      · intro x hx y hy he
        obtain ⟨hx3, hxo⟩ := hsmall x hx
        obtain ⟨hy3, hyo⟩ := hsmall y hy
        dsimp only at he
        omega
    rw [Finset.card_range] at hcard
    have hfactor : a * (2 * s.card + 1) ≤ (2 * (s.card + 1) + 1) * (a - 2) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 * s.card + 3 ≤ a by omega)
      rw [hd, show 2 * s.card + 3 + d - 2 = 2 * s.card + 1 + d by omega]
      nlinarith
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    apply (Nat.mul_le_mul_left a (ih hsmall)).trans
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hfactor
