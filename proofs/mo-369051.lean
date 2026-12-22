import OMAStatements.S_mo_369051

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  constructor
  · intro i
    have hb : (E.filter (fun e => i ∈ e)).card ≤
        (((univ : Finset (Fin n)).erase i).powersetCard (k - 1)).card := by
      apply card_le_card_of_injOn (fun e => e.erase i)
      · intro e he
        obtain ⟨heE, hei⟩ := mem_filter.1 he
        apply mem_powersetCard.2
        refine ⟨fun j hj => mem_erase.2 ⟨(mem_erase.1 hj).1, mem_univ _⟩, ?_⟩
        rw [card_erase_of_mem hei, hE e heE]
      · intro e he f hf h
        calc
          e = insert i (e.erase i) := (insert_erase (mem_filter.1 he).2).symm
          _ = insert i (f.erase i) := congrArg (insert i) h
          _ = f := insert_erase (mem_filter.1 hf).2
    simpa [card_powersetCard, card_erase_of_mem (mem_univ i)] using hb
  · have hsum : (∑ i : Fin n, (E.filter (fun e => i ∈ e)).card) = E.card * k := by
      calc
        _ = ∑ i : Fin n, ∑ e ∈ E, if i ∈ e then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro i _
          simp
        _ = ∑ e ∈ E, ∑ i : Fin n, if i ∈ e then (1 : ℕ) else 0 := sum_comm
        _ = ∑ e ∈ E, e.card := by
          apply sum_congr rfl
          intro e _
          simp [filter_univ_mem]
        _ = E.card * k := by
          rw [sum_congr rfl hE, sum_const, Nat.nsmul_eq_mul]
    exact ⟨E.card, hsum.trans (Nat.mul_comm _ _)⟩
