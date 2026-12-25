import OMAReductions.R_oeis_a355150_R1

/-!
The two possible extensions of Scheuerle's generator preserve the alphabet
of the tail. Tracking its length at the same time ensures that the lookup
in the definition of fseq never returns its default at a positive index.
-/
-- Credit: @manolosake

open OMA.S_oeis_a355150

private lemma tailInvariant (n : ℕ) :
    ∃ t : List ℕ, fseqList n = 0 :: t ∧ n ≤ t.length ∧ ∀ v ∈ t, v = 1 ∨ v = 2 := by
  induction n with
  | zero =>
    refine ⟨[1, 1, 1, 1, 2], rfl, Nat.zero_le _, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨t, ht, hlen, hval⟩ := ih
    rw [fseqList, ht]
    unfold fseqStep
    dsimp only
    split
    · refine ⟨t ++ [1, 2], rfl, by simp; omega, ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact hval v h
      · simpa using h
    · refine ⟨t ++ [1, 1, 1, 2], rfl, by simp; omega, ?_⟩
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact hval v h
      · simpa using h

theorem OMA.solution : OMA.R_oeis_a355150_R1.H2 := by
  intro n hn
  obtain ⟨t, ht, hlen, hval⟩ := tailInvariant n
  obtain _ | n := n
  · omega
  have h : n < t.length := hlen
  simpa [fseq, ht, List.getD, List.getElem?_eq_getElem h] using
    hval t[n] (List.getElem_mem h)
