import OMAStatements.S_oeis_a194428

-- Reduction oeis-a194428.R1 of A194428: Number of iterations of the map n->n/3 if n == 0 (mod 3), n->4*n+a if 4*n+a == 0 (mod 3) where a = 1 or 2, before reaching the end
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the arithmetic heart: no orbit escapes upwards forever. H2 is the finite window 1..9, where
-- the map has a 5-cycle 1-6-2-9-3 and a 6-cycle 7-30-10-42-14-57-...; both are checked by
-- computation in Python for every n <= 9 (preperiod at most 6).

namespace OMA.R_oeis_a194428_R1

open OMA.S_oeis_a194428

/-- No escape: every integer above the window `0..9` reaches a smaller value in at least one step. -/
def H1 : Prop := ∀ n : ℕ, 9 < n → ∃ k : ℕ, 1 ≤ k ∧ f^[k] n < n

/-- The window `1..9` is eventually periodic. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 9 → ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n

/-- The map sends positive integers to positive integers. -/
lemma f_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  unfold f
  split_ifs with h1 h2
  · have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h1
    have h3le : 3 ≤ n := Nat.le_of_dvd (by omega) h3
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
  · omega
  · omega

/-- Every iterate of a positive integer is positive. -/
lemma iterate_pos (k : ℕ) : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ f^[k] n := by
  induction k with
  | zero => intro n hn; simpa using hn
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    exact ih (f_pos hn)

/-- `H1` makes every positive integer reach the window `0..9`. -/
lemma reaches (H : H1) : ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, f^[K] n ≤ 9 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsmall : n ≤ 9
    · exact ⟨0, by simpa using hsmall⟩
    · push Not at hsmall
      obtain ⟨k, hk1, hklt⟩ := H n hsmall
      have hpos : 1 ≤ f^[k] n := iterate_pos k hn
      obtain ⟨K, hK⟩ := ih (f^[k] n) hklt hpos
      exact ⟨k + K, by rw [Nat.add_comm k K, Function.iterate_add_apply]; exact hK⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194428.main := by
  intro h1 h2 n hn
  obtain ⟨K, hK⟩ := reaches h1 n hn
  have hpos : 1 ≤ f^[K] n := iterate_pos K hn
  obtain ⟨i, j, hij, he⟩ := h2 (f^[K] n) hpos hK
  refine ⟨K + i, K + j, by omega, ?_⟩
  rw [show K + i = i + K by omega, show K + j = j + K by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, he]

end OMA.R_oeis_a194428_R1
