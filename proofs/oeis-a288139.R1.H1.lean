import OMAReductions.R_oeis_a288139_R1
import Mathlib

namespace OMA.R_oeis_a288139_R1

open OMA.S_oeis_a288139

private lemma next_not_mem (l : List ℕ) : next l ∉ l := by
  let admissible : Set ℕ := {m | 0 < m ∧ m ∉ l ∧ wt (l.headD 0 + m) ≤ 4}
  have hpos : 0 < sInf admissible := next_pos l
  have hmem : next l ∈ admissible := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  exact hmem.2.1

private lemma a_succ_eq_headD (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  have hk : k < (terms k).length := by simp [terms_length]
  rw [a, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, List.getD_reverse k hk,
    terms_length, Nat.add_sub_cancel, Nat.sub_self, List.headD_eq_getD]

private lemma a_succ_mem_terms {i j : ℕ} (hij : i ≤ j) : a (i + 1) ∈ terms j := by
  rw [a_succ_eq_headD]
  induction j, hij using Nat.le_induction with
  | base => cases i <;> simp [terms]
  | succ j _ ih =>
      rw [terms]
      exact List.mem_cons_of_mem _ ih

private lemma a_succ_ne_of_lt {i j : ℕ} (hij : i < j) : a (i + 1) ≠ a (j + 1) := by
  cases j with
  | zero => omega
  | succ j =>
      have hmem := a_succ_mem_terms (Nat.le_of_lt_succ hij)
      rw [a_succ_eq_headD j.succ, terms, List.headD_cons]
      intro heq
      exact next_not_mem (terms j) (heq ▸ hmem)

end OMA.R_oeis_a288139_R1

theorem OMA.solution : OMA.R_oeis_a288139_R1.H1 := by
  open OMA.R_oeis_a288139_R1 in
  intro n hn m hm heq
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (a_succ_ne_of_lt hij heq).elim
  · rfl
  · exact (a_succ_ne_of_lt hji heq.symm).elim
