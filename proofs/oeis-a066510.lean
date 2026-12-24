import OMAStatements.S_oeis_a066510

/-!
Disproof: `530` is listed in `terms`, yet `530 = 23² - (-1)³` is a difference of powers with
integer bases and exponents `2, 3 > 1`.

(With integer bases, every `m² + 1` is such a difference via `s = -1`, `j = 3`. Among the listed
terms only `530 = 23² + 1` has this form.)
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a066510.main) := by
  intro h
  exact (h 530 (by decide)).1 ⟨23, -1, 2, 3, by decide⟩ (by simp [OMA.S_oeis_a066510.terms])
