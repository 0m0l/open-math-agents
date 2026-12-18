import OMAStatements.S_oeis_a257706

-- Idea: 1 stays in the d-history and every a-value is 0 or above 1, so a never takes the value 1.
-- Step 2 with an empty set gives sInf = 0, which also keeps the invariant, so no nonemptiness proof is needed.
open OMA.S_oeis_a257706

theorem T {l x} (g : 1 ∈ List.map Prod.snd l ∧ (x = 0 ∨ 1 < x)) :
    x + step l x = 0 ∨ 1 < x + step l x := by
  unfold step
  split_ifs with H
  · have := (Int.csSup_mem (s := {h | _}) H ⟨0, fun _ h => h.2.1.le⟩).1
    omega
  · obtain e | e := Set.eq_empty_or_nonempty {h | 0 < h ∧ h ∉ l.map Prod.snd ∧ x + h ∉ l.map Prod.fst}
    · rw [e, Int.csInf_empty]
      omega
    · obtain ⟨h0, h2, -⟩ := Int.csInf_mem e ⟨0, fun _ h => h.1.le⟩
      have : sInf _ ≠ (1:ℤ) := fun h => h2 (h ▸ g.1)
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257706.main) := fun h => by
  have I (k : ℕ) : 1 ∈ (hist k).map Prod.snd ∧ (a (k+1) = 0 ∨ 1 < a (k+1)) :=
    k.rec (by decide) fun k ih => ⟨List.mem_cons_of_mem _ ih.1, T ih⟩
  obtain ⟨_ | n, hn, he⟩ := h.1.2.2 Int.one_nonneg
  · cases hn
  · have := (I n).2
    omega
