import OMAReductions.R_oeis_a357433_R1
import Mathlib

/-!
Compute the first 28 terms. `binC` is a structurally recursive binary string, equal to `bin`
(`digC_eq`, via `Nat.digits_def'`). `next_eq` characterizes `next l` as the least admissible number:
if `v` is admissible and no `m < v` is, then `next l = v`. Each `terms_k` evaluates one more term with
both conditions decided by the kernel. The terms are
1, 2, 3, 5, 12, 4, 9, 10, 11, 16, 14, 6, 7, 18, 17, 13, 15, 8, 20, 22, 24, 33, 26, 31, 21, 19, …,
so every `m ≤ 20` occurs among `a 1, …, a 26`.
-/


namespace OMA.A357433Aux

open OMA.S_oeis_a357433

/-- Binary digits (little-endian) by structural recursion with fuel. -/
def digC : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 2 :: digC f (n / 2)

theorem digC_eq : ∀ f n : ℕ, n ≤ f → digC f n = Nat.digits 2 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [digC]
  | succ f ih =>
    intro n hn
    by_cases h : n = 0
    · subst h
      simp [digC]
    · rw [digC, if_neg h, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h), ih (n / 2) (by omega)]

/-- Computable binary string, equal to `bin`. -/
def binC (x : ℕ) : List ℕ := (digC x x).reverse

theorem bin_eq_binC : bin = binC := by
  funext x
  rw [bin, binC, digC_eq x x le_rfl]

/-- The next term is `v` when `v` is admissible and no smaller number is. -/
theorem next_eq (l : List ℕ) (v : ℕ)
    (h1 : 0 < v ∧ v ∉ l ∧ List.IsInfix (binC (v + l.sum)) (l.reverse.map binC).flatten)
    (h2 : ∀ m < v, ¬ (0 < m ∧ m ∉ l ∧
      List.IsInfix (binC (m + l.sum)) (l.reverse.map binC).flatten)) :
    next l = v := by
  unfold next
  rw [bin_eq_binC]
  apply le_antisymm (Nat.sInf_le h1)
  by_contra hlt
  push Not at hlt
  have hmem := Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ l ∧
    List.IsInfix (binC (m + l.sum)) (l.reverse.map binC).flatten}) ⟨v, h1⟩
  exact h2 _ hlt hmem

theorem terms_0 : terms 0 = [2, 1] := rfl

theorem terms_1 : terms 1 = [3, 2, 1] := by
  show next (terms 0) :: terms 0 = _
  rw [terms_0, next_eq [2, 1] 3 (by decide +kernel) (by decide +kernel)]

theorem terms_2 : terms 2 = [5, 3, 2, 1] := by
  show next (terms 1) :: terms 1 = _
  rw [terms_1, next_eq [3, 2, 1] 5 (by decide +kernel) (by decide +kernel)]

theorem terms_3 : terms 3 = [12, 5, 3, 2, 1] := by
  show next (terms 2) :: terms 2 = _
  rw [terms_2, next_eq [5, 3, 2, 1] 12 (by decide +kernel) (by decide +kernel)]

theorem terms_4 : terms 4 = [4, 12, 5, 3, 2, 1] := by
  show next (terms 3) :: terms 3 = _
  rw [terms_3, next_eq [12, 5, 3, 2, 1] 4 (by decide +kernel) (by decide +kernel)]

theorem terms_5 : terms 5 = [9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 4) :: terms 4 = _
  rw [terms_4, next_eq [4, 12, 5, 3, 2, 1] 9 (by decide +kernel) (by decide +kernel)]

theorem terms_6 : terms 6 = [10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 5) :: terms 5 = _
  rw [terms_5, next_eq [9, 4, 12, 5, 3, 2, 1] 10 (by decide +kernel) (by decide +kernel)]

theorem terms_7 : terms 7 = [11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 6) :: terms 6 = _
  rw [terms_6, next_eq [10, 9, 4, 12, 5, 3, 2, 1] 11 (by decide +kernel) (by decide +kernel)]

theorem terms_8 : terms 8 = [16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 7) :: terms 7 = _
  rw [terms_7, next_eq [11, 10, 9, 4, 12, 5, 3, 2, 1] 16 (by decide +kernel) (by decide +kernel)]

theorem terms_9 : terms 9 = [14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 8) :: terms 8 = _
  rw [terms_8, next_eq [16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 14 (by decide +kernel) (by decide +kernel)]

theorem terms_10 : terms 10 = [6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 9) :: terms 9 = _
  rw [terms_9, next_eq [14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 6 (by decide +kernel) (by decide +kernel)]

theorem terms_11 : terms 11 = [7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 10) :: terms 10 = _
  rw [terms_10, next_eq [6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 7 (by decide +kernel) (by decide +kernel)]

theorem terms_12 : terms 12 = [18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 11) :: terms 11 = _
  rw [terms_11, next_eq [7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 18 (by decide +kernel) (by decide +kernel)]

theorem terms_13 : terms 13 = [17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 12) :: terms 12 = _
  rw [terms_12, next_eq [18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 17 (by decide +kernel) (by decide +kernel)]

theorem terms_14 : terms 14 = [13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 13) :: terms 13 = _
  rw [terms_13, next_eq [17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 13 (by decide +kernel) (by decide +kernel)]

theorem terms_15 : terms 15 = [15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 14) :: terms 14 = _
  rw [terms_14, next_eq [13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 15 (by decide +kernel) (by decide +kernel)]

theorem terms_16 : terms 16 = [8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 15) :: terms 15 = _
  rw [terms_15, next_eq [15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 8 (by decide +kernel) (by decide +kernel)]

theorem terms_17 : terms 17 = [20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 16) :: terms 16 = _
  rw [terms_16, next_eq [8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 20 (by decide +kernel) (by decide +kernel)]

theorem terms_18 : terms 18 = [22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 17) :: terms 17 = _
  rw [terms_17, next_eq [20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 22 (by decide +kernel) (by decide +kernel)]

theorem terms_19 : terms 19 = [24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 18) :: terms 18 = _
  rw [terms_18, next_eq [22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 24 (by decide +kernel) (by decide +kernel)]

theorem terms_20 : terms 20 = [33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 19) :: terms 19 = _
  rw [terms_19, next_eq [24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 33 (by decide +kernel) (by decide +kernel)]

theorem terms_21 : terms 21 = [26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 20) :: terms 20 = _
  rw [terms_20, next_eq [33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 26 (by decide +kernel) (by decide +kernel)]

theorem terms_22 : terms 22 = [31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 21) :: terms 21 = _
  rw [terms_21, next_eq [26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 31 (by decide +kernel) (by decide +kernel)]

theorem terms_23 : terms 23 = [21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 22) :: terms 22 = _
  rw [terms_22, next_eq [31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 21 (by decide +kernel) (by decide +kernel)]

theorem terms_24 : terms 24 = [19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 23) :: terms 23 = _
  rw [terms_23, next_eq [21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 19 (by decide +kernel) (by decide +kernel)]

theorem terms_25 : terms 25 = [25, 19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 24) :: terms 24 = _
  rw [terms_24, next_eq [19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 25 (by decide +kernel) (by decide +kernel)]

theorem terms_26 : terms 26 = [35, 25, 19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
  show next (terms 25) :: terms 25 = _
  rw [terms_25, next_eq [25, 19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] 35 (by decide +kernel) (by decide +kernel)]

end OMA.A357433Aux

open OMA.S_oeis_a357433 OMA.A357433Aux in
theorem OMA.solution : OMA.R_oeis_a357433_R1.H1 := by
  intro m hm1 hm2
  interval_cases m
  · exact ⟨1, by rw [a, terms_1]; rfl⟩
  · exact ⟨2, by rw [a, terms_2]; rfl⟩
  · exact ⟨3, by rw [a, terms_3]; rfl⟩
  · exact ⟨6, by rw [a, terms_6]; rfl⟩
  · exact ⟨4, by rw [a, terms_4]; rfl⟩
  · exact ⟨12, by rw [a, terms_12]; rfl⟩
  · exact ⟨13, by rw [a, terms_13]; rfl⟩
  · exact ⟨18, by rw [a, terms_18]; rfl⟩
  · exact ⟨7, by rw [a, terms_7]; rfl⟩
  · exact ⟨8, by rw [a, terms_8]; rfl⟩
  · exact ⟨9, by rw [a, terms_9]; rfl⟩
  · exact ⟨5, by rw [a, terms_5]; rfl⟩
  · exact ⟨16, by rw [a, terms_16]; rfl⟩
  · exact ⟨11, by rw [a, terms_11]; rfl⟩
  · exact ⟨17, by rw [a, terms_17]; rfl⟩
  · exact ⟨10, by rw [a, terms_10]; rfl⟩
  · exact ⟨15, by rw [a, terms_15]; rfl⟩
  · exact ⟨14, by rw [a, terms_14]; rfl⟩
  · exact ⟨26, by rw [a, terms_26]; rfl⟩
  · exact ⟨19, by rw [a, terms_19]; rfl⟩
