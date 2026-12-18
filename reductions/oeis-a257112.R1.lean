import OMAStatements.S_oeis_a257112

-- Reduction oeis-a257112.R1 of A257112: Arrange numbers in a clockwise spiral with initial terms a(1)=1, a(2)=2, a(4)=4, a(6)=6, a(8)=8, a(11)=3, a(15)=5, a(19)=7, a(23)=
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split: injectivity is NOT automatic in the Lean model, because `next` takes `sInf` of the
-- candidate set and returns `0` when that set is empty (the greedy rule gets stuck). This file
-- proves that "never stuck" (H1) gives injectivity outright; H2 is the surjectivity half.
-- Numerics (Python, .oma/work/py/a257112b.py): no stuck step in the first 20000 terms, but
-- terms grow fast (a(3599) = 1327 * 1523, max ~ 2.5e8 below n = 20000), and a stuck step is
-- conceivable via the knight-move rule (e.g. the distance-2 cell and a knight cell both powers
-- of the same prime q, with every other allowed prime blocked).

namespace OMA.R_oeis_a257112_R1

open OMA.S_oeis_a257112

/-- The greedy rule never gets stuck: whenever index `n` holds no initial term, some admissible
value exists. -/
def H1 : Prop :=
  ∀ n : ℕ, initVal n = 0 →
    {m : ℕ | 0 < m ∧ m ∉ tab n ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok (tab n) m}.Nonempty

/-- Every positive integer occurs. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m


lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma tab_getD_of_le {n m i : ℕ} (h : n ≤ m) (hi : i < n) :
    (tab m).getD i 0 = (tab n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [← ih]
    simp only [tab, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [tab_length]; omega)]

lemma tab_getD_self (n : ℕ) : (tab (n + 1)).getD n 0 = next (tab n) := by
  have := tab_length n
  simp only [tab, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp [this]

lemma a_succ (n : ℕ) : a (n + 1) = next (tab n) := by
  simp only [a, Nat.add_sub_cancel]; exact tab_getD_self n

lemma lt_of_initVal {i : ℕ} (h : initVal i ≠ 0) : i < 23 := by
  by_contra h'
  apply h
  simp only [initVal]
  split_ifs <;> omega

lemma initVal_inj {i j : ℕ} (h : initVal i = initVal j) (hi : initVal i ≠ 0) : i = j := by
  have hi' := lt_of_initVal hi
  have hj' := lt_of_initVal (h ▸ hi)
  have key : ∀ i < 23, ∀ j < 23, initVal i = initVal j → initVal i ≠ 0 → i = j := by decide
  exact key i hi' j hj' h hi

/-- Never stuck implies injectivity. -/
theorem inj_of_nonempty'
    (H1 : ∀ n : ℕ, initVal n = 0 →
      {m : ℕ | 0 < m ∧ m ∉ tab n ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok (tab n) m}.Nonempty) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j := by
  -- key: for each n, a (n+1) is either initVal n ≠ 0, or a fresh element with all props
  have key : ∀ n, (initVal n ≠ 0 ∧ a (n + 1) = initVal n) ∨
      (initVal n = 0 ∧ a (n + 1) ∉ tab n ∧ ∀ j, initVal j ≠ a (n + 1)) := by
    intro n
    rw [a_succ]
    unfold next
    rw [tab_length]
    by_cases h : initVal n = 0
    · right
      have hs := Nat.sInf_mem (H1 n h)
      rw [if_neg (by simpa using h)]
      exact ⟨h, hs.2.1, hs.2.2.1⟩
    · left
      simp [h]
  -- WLOG i < j
  have main : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij heq
    rcases key j with ⟨hj, hjv⟩ | ⟨hj, hnot, hni⟩
    · rcases key i with ⟨hi, hiv⟩ | ⟨hi, _, hni'⟩
      · rw [hiv, hjv] at heq
        have := initVal_inj heq hi
        omega
      · exact hni' j (by rw [heq, hjv])
    · apply hnot
      rw [← heq]
      have : a (i + 1) = (tab j).getD i 0 := by
        rw [a_succ, ← tab_getD_self, tab_getD_of_le (n := i + 1) (m := j) (by omega) (by omega)]
      rw [this]
      have hl : i < (tab j).length := by rw [tab_length]; exact hij
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.getElem_mem hl
  intro i j hi hj h
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (main i j hij)
  · rfl
  · exact absurd h.symm (main j i hij)


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257112.main := by
  intro h1 h2
  exact ⟨inj_of_nonempty' h1, h2⟩

end OMA.R_oeis_a257112_R1
