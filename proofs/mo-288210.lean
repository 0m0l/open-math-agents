import OMAStatements.S_mo_288210
import Mathlib

open OMA.S_mo_288210

private lemma applyWord_append (xs ys : List Bool) (p : ℤ × ℤ) :
    applyWord (xs ++ ys) p = applyWord ys (applyWord xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
      simpa [applyWord] using ih (p := step b p)

private lemma bits_succ_ne_nil (n : ℕ) : bits (n + 1) ≠ [] := by
  simp [bits]

private lemma bits_even (n : ℕ) :
    bits (2 * n + 2) = bits (n + 1) ++ [false] := by
  rw [bits]
  have hdiv : (2 * n + 2) / 2 = n + 1 := by omega
  have hmod : (2 * n + 2) % 2 = 0 := by omega
  simp [hdiv, hmod]

private lemma bits_odd (n : ℕ) :
    bits (2 * n + 3) = bits (n + 1) ++ [true] := by
  rw [bits]
  have hdiv : (2 * n + 3) / 2 = n + 1 := by omega
  have hmod : (2 * n + 3) % 2 = 1 := by omega
  simp [hdiv, hmod]

private lemma tail_bits_even (n : ℕ) :
    (bits (2 * n + 2)).tail = (bits (n + 1)).tail ++ [false] := by
  obtain ⟨b, bs, hb⟩ : ∃ b bs, bits (n + 1) = b :: bs := by
    cases h : bits (n + 1) with
    | nil => exact (bits_succ_ne_nil n h).elim
    | cons b bs => exact ⟨b, bs, rfl⟩
  simp [bits_even, hb]

private lemma tail_bits_odd (n : ℕ) :
    (bits (2 * n + 3)).tail = (bits (n + 1)).tail ++ [true] := by
  obtain ⟨b, bs, hb⟩ : ∃ b bs, bits (n + 1) = b :: bs := by
    cases h : bits (n + 1) with
    | nil => exact (bits_succ_ne_nil n h).elim
    | cons b bs => exact ⟨b, bs, rfl⟩
  simp [bits_odd, hb]

private lemma cw_left (n : ℕ) : cw (2 * n + 1) = step false (cw n) := by
  unfold cw
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, tail_bits_even,
    applyWord_append]
  rfl

private lemma cw_right (n : ℕ) : cw (2 * n + 2) = step true (cw n) := by
  unfold cw
  rw [show 2 * n + 2 + 1 = 2 * n + 3 by omega, tail_bits_odd,
    applyWord_append]
  rfl

private lemma cw_left_fst (n : ℕ) :
    (cw (2 * n + 1)).1 = (cw n).1 := by
  simp [cw_left, step]

private lemma cw_left_snd (n : ℕ) :
    (cw (2 * n + 1)).2 = (cw n).1 + (cw n).2 := by
  simp [cw_left, step]

private lemma cw_right_fst (n : ℕ) :
    (cw (2 * n + 2)).1 = (cw n).1 + (cw n).2 := by
  simp [cw_right, step]

private lemma cw_right_snd (n : ℕ) :
    (cw (2 * n + 2)).2 = (cw n).2 := by
  simp [cw_right, step]

private lemma swap_step_false (p : ℤ × ℤ) :
    step true p.swap = (step false p).swap := by
  rcases p with ⟨a, b⟩
  simp [step, add_comm]

private lemma swap_step_true (p : ℤ × ℤ) :
    step false p.swap = (step true p).swap := by
  rcases p with ⟨a, b⟩
  simp [step, add_comm]

private lemma exists_mirror (n : ℕ) :
    ∃ m : ℕ, m ≤ 2 * n ∧ cw m = (cw n).swap ∧ (n ≠ 0 → m ≠ n) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n = 0
  · subst n
    refine ⟨0, by omega, ?_, by simp⟩
    norm_num [cw, bits, applyWord, step]
  · obtain ⟨g, hg⟩ : ∃ g : ℕ, n = 2 * g + 1 ∨ n = 2 * g + 2 :=
      ⟨(n - 1) / 2, by omega⟩
    rcases hg with rfl | rfl
    · obtain ⟨m, hm, hc, _⟩ := ih g (by omega)
      refine ⟨2 * m + 2, by omega, ?_, ?_⟩
      · rw [cw_right, cw_left, hc, swap_step_false]
      · intro _
        omega
    · obtain ⟨m, hm, hc, _⟩ := ih g (by omega)
      refine ⟨2 * m + 1, by omega, ?_, ?_⟩
      · rw [cw_left, cw_right, hc, swap_step_true]
      · intro _
        omega

private lemma col_vertical {p q r : ℤ × ℤ}
    (hq : q.1 = p.1) (hr : r.1 = p.1) : Col p q r := by
  simp [Col, hq, hr]

private lemma col_horizontal {p q r : ℤ × ℤ}
    (hq : q.2 = p.2) (hr : r.2 = p.2) : Col p q r := by
  simp [Col, hq, hr]

private lemma exists_col_ll (g : ℕ) :
    ∃ i j : ℕ, i < j ∧ j < 4 * g + 3 ∧
      Col (cw i) (cw j) (cw (4 * g + 3)) := by
  refine ⟨g, 2 * g + 1, by omega, by omega, ?_⟩
  apply col_vertical
  · exact cw_left_fst g
  · rw [show 4 * g + 3 = 2 * (2 * g + 1) + 1 by omega,
      cw_left_fst, cw_left_fst]

private lemma exists_col_rr (g : ℕ) :
    ∃ i j : ℕ, i < j ∧ j < 4 * g + 6 ∧
      Col (cw i) (cw j) (cw (4 * g + 6)) := by
  refine ⟨g, 2 * g + 2, by omega, by omega, ?_⟩
  apply col_horizontal
  · exact cw_right_snd g
  · rw [show 4 * g + 6 = 2 * (2 * g + 2) + 2 by omega,
      cw_right_snd, cw_right_snd]

private lemma exists_col_lr (g : ℕ) (hg : g ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j < 4 * g + 4 ∧
      Col (cw i) (cw j) (cw (4 * g + 4)) := by
  obtain ⟨m, hm, hc, hne⟩ := exists_mirror g
  have hmg : m ≠ g := hne hg
  have hidx : 2 * g + 1 ≠ 2 * m + 1 := by omega
  have hp : (cw (2 * g + 1)).2 = (cw g).1 + (cw g).2 := cw_left_snd g
  have hmq : (cw (2 * m + 1)).2 = (cw (2 * g + 1)).2 := by
    calc
      (cw (2 * m + 1)).2 = (cw m).1 + (cw m).2 := cw_left_snd m
      _ = (cw g).2 + (cw g).1 := by rw [hc]; rfl
      _ = (cw g).1 + (cw g).2 := add_comm _ _
      _ = (cw (2 * g + 1)).2 := hp.symm
  have hr : (cw (4 * g + 4)).2 = (cw (2 * g + 1)).2 := by
    rw [show 4 * g + 4 = 2 * (2 * g + 1) + 2 by omega, cw_right_snd]
  rcases lt_or_gt_of_ne hidx with hlt | hgt
  · refine ⟨2 * g + 1, 2 * m + 1, hlt, by omega, ?_⟩
    exact col_horizontal hmq hr
  · refine ⟨2 * m + 1, 2 * g + 1, hgt, by omega, ?_⟩
    exact col_horizontal hmq.symm (hr.trans hmq.symm)

private lemma exists_col_rl (g : ℕ) (hg : g ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j < 4 * g + 5 ∧
      Col (cw i) (cw j) (cw (4 * g + 5)) := by
  obtain ⟨m, hm, hc, hne⟩ := exists_mirror g
  have hmg : m ≠ g := hne hg
  have hidx : 2 * g + 2 ≠ 2 * m + 2 := by omega
  have hp : (cw (2 * g + 2)).1 = (cw g).1 + (cw g).2 := cw_right_fst g
  have hmq : (cw (2 * m + 2)).1 = (cw (2 * g + 2)).1 := by
    calc
      (cw (2 * m + 2)).1 = (cw m).1 + (cw m).2 := cw_right_fst m
      _ = (cw g).2 + (cw g).1 := by rw [hc]; rfl
      _ = (cw g).1 + (cw g).2 := add_comm _ _
      _ = (cw (2 * g + 2)).1 := hp.symm
  have hr : (cw (4 * g + 5)).1 = (cw (2 * g + 2)).1 := by
    rw [show 4 * g + 5 = 2 * (2 * g + 2) + 1 by omega, cw_left_fst]
  rcases lt_or_gt_of_ne hidx with hlt | hgt
  · refine ⟨2 * g + 2, 2 * m + 2, hlt, by omega, ?_⟩
    exact col_vertical hmq hr
  · refine ⟨2 * m + 2, 2 * g + 2, hgt, by omega, ?_⟩
    exact col_vertical hmq.symm (hr.trans hmq.symm)

theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  intro n
  constructor
  · rintro ⟨i, j, hij, hjn, hcol⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · omega
    · omega
    · interval_cases j <;> interval_cases i <;>
        norm_num [cw, bits, applyWord, step, Col] at hcol
    · interval_cases j <;> interval_cases i <;>
        norm_num [cw, bits, applyWord, step, Col] at hcol
    · interval_cases j <;> interval_cases i <;>
        norm_num [cw, bits, applyWord, step, Col] at hcol
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases hn with ⟨hn0, hn1, hn2, hn4, hn5⟩
    have hn3 : 3 ≤ n := by omega
    obtain ⟨g, hg⟩ : ∃ g : ℕ,
        n = 4 * g + 3 ∨ n = 4 * g + 4 ∨ n = 4 * g + 5 ∨ n = 4 * g + 6 :=
      ⟨(n - 3) / 4, by omega⟩
    rcases hg with h | h | h | h
    · subst n
      exact exists_col_ll g
    · subst n
      by_cases hg0 : g = 0
      · subst g
        simp at hn4
      · exact exists_col_lr g hg0
    · subst n
      by_cases hg0 : g = 0
      · subst g
        simp at hn5
      · exact exists_col_rl g hg0
    · subst n
      exact exists_col_rr g
