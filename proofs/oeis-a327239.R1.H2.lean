import OMAReductions.R_oeis_a327239_R1

-- Step oeis-a327239.R1.H2: hypothesis H2 of reduction oeis-a327239.R1
-- Credit: @chrisneeley

open OMA.S_oeis_a327239 OMA.R_oeis_a327239_R1 Finset

private lemma kolakoski_eq_getElem {i n : ℕ} (hi : i < (kolakoskiPrefix n).length) :
    kolakoski i = (kolakoskiPrefix n)[i] := by
  unfold kolakoski
  have hget : (kolakoskiPrefix i)[i]? = (kolakoskiPrefix n)[i]? := by
    rcases le_total i n with h | h
    · exact (stable (by have := (pref i).1; omega) n h).symm
    · exact stable hi i h
  rw [hget, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma kolakoski_val (i : ℕ) : kolakoski i = 1 ∨ kolakoski i = 2 := by
  have hi : i < (kolakoskiPrefix i).length := by have := (pref i).1; omega
  rw [kolakoski_eq_getElem hi]
  exact (pref i).2 _ (List.getElem_mem hi)

private lemma length_kolakoskiPrefix (n : ℕ) :
    (kolakoskiPrefix n).length = ∑ i ∈ range (n + 2), kolakoski i := by
  induction n with
  | zero =>
    decide
  | succ n ih =>
    have hlt : n + 2 < (kolakoskiPrefix n).length := by have := (pref n).1; omega
    have hrun : ((kolakoskiPrefix n)[n + 2]?).getD 1 = kolakoski (n + 2) := by
      rw [kolakoski_eq_getElem hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ, ← ih]
    simp only [kolakoskiPrefix, List.length_append, List.length_replicate, hrun]

theorem OMA.solution : OMA.R_oeis_a327239_R1.H2 := by
  intro k
  refine ⟨kolakoski_val k, ?_⟩
  match k with
  | 0 =>
    intro j hj
    have hj' : j < 1 := by simpa [kolakoski, kolakoskiPrefix] using hj
    interval_cases j
    decide
  | 1 =>
    intro j hj
    have hj' : j < 2 := by simpa [kolakoski, kolakoskiPrefix] using hj
    interval_cases j <;> decide
  | n + 2 =>
    intro j hj
    have hlt : n + 2 < (kolakoskiPrefix n).length := by have := (pref n).1; omega
    have hrun : ((kolakoskiPrefix n)[n + 2]?).getD 1 = kolakoski (n + 2) := by
      rw [kolakoski_eq_getElem hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hlen : (kolakoskiPrefix n).length = ∑ i ∈ range (n + 2), kolakoski i :=
      length_kolakoskiPrefix n
    have hbound : (kolakoskiPrefix n).length + j < (kolakoskiPrefix (n + 1)).length := by
      simp only [kolakoskiPrefix, List.length_append, List.length_replicate, hrun]
      omega
    rw [← hlen, kolakoski_eq_getElem hbound]
    simp only [kolakoskiPrefix]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, List.getElem_replicate]
    have hmod : (n + 2) % 2 = n % 2 := by omega
    rw [hmod]
