import OMAReductions.R_oeis_a252984_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a252984

private theorem tab_length (k : ℕ) : (tab k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tab, ih, Nat.add_assoc]

private theorem tab_prefix {i k : ℕ} (h : i ≤ k) : tab i <+: tab k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k h ih => exact ih.trans (by simp [tab])

private theorem a_mem (i : ℕ) : a i ∈ tab i := by
  have h : i < (tab i).length := by rw [tab_length]; omega
  change (tab i).getD i 0 ∈ tab i
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem OMA.solution : OMA.R_oeis_a252984_R1_H2_R1.H1 := by
  intro m hm ha
  have aux : ∀ q : ℕ, q ≤ m → ∃ K : ℕ, ∀ j : ℕ, 1 ≤ j → j < q → j ∈ tab K := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨0, by intros; omega⟩
    | succ q ih =>
      intro hq
      obtain ⟨K, hK⟩ := ih (by omega)
      by_cases hpos : 1 ≤ q
      · obtain ⟨k, hk⟩ := ha q hpos (by omega)
        refine ⟨max K k, ?_⟩
        intro j hj hjq
        by_cases he : j = q
        · subst j
          rw [← hk]
          exact (tab_prefix (le_max_right K k)).subset (a_mem k)
        · exact (tab_prefix (le_max_left K k)).subset (hK j hj (by omega))
      · exact ⟨K, fun j hj hjq => hK j hj (by omega)⟩
  obtain ⟨K, hK⟩ := aux m le_rfl
  exact ⟨K, fun k hk j hj hjm => (tab_prefix hk).subset (hK j hj hjm)⟩
