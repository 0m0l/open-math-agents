import OMAStatements.S_oeis_a243677

-- PF 1 is a subsingleton (only [1]), so a 1 ≤ 1, while the formula gives 11 at n = 1.
open OMA.S_oeis_a243677 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243677.main) := fun h => by
  have : Subsingleton (PF 1) := ⟨fun ⟨[x], _, a, b⟩ ⟨[y], _, c, d⟩ => Subtype.ext <| by
    have := a x; have := c y; have := b 1; have := d 1; simp [Nat.one_le_iff_ne_zero] at *; omega⟩
  have : a 1 ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
  have := h 1
  norm_num [Finset.sum_range_succ] at this
  norm_cast at *; omega
