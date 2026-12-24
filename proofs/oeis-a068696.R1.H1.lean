import OMAReductions.R_oeis_a068696_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a068696

private def witness (n : ℕ) : ℕ :=
  ([0, 1, 0, 1, 1, 3, 1, 1, 3, 7, 1, 3, 7, 1, 9, 1, 3, 3, 1, 1, 11, 1, 3, 3, 1, 1] : List ℕ).getD n 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem witness_ok : ∀ n : Fin 26, 0 < n.val → n.val ≠ 2 →
    1 ≤ witness n.val ∧ witness n.val ≤ n.val ∧ (concat n.val (witness n.val)).Prime := by
  decide

theorem OMA.solution : OMA.R_oeis_a068696_R1.H1 := by
  intro n hn hn'
  by_cases h : n = 2
  · subst n
    decide
  · constructor
    · intro hz
      have hw : 1 ≤ witness n ∧ witness n ≤ n ∧ (concat n (witness n)).Prime :=
        witness_ok ⟨n, by omega⟩ hn h
      have hm : witness n ∈ (Finset.Icc 1 n).filter (fun k => (concat n k).Prime) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw.1, hw.2.1⟩, hw.2.2⟩
      have hp : 0 < a n := Finset.card_pos.mpr ⟨_, hm⟩
      exact (Nat.ne_of_gt hp hz).elim
    · intro he
      exact (h he).elim

