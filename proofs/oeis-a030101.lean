import OMAStatements.S_oeis_a030101
import Mathlib

open OMA.S_oeis_a030101

lemma digits_even (j : ℕ) (hj : 0 < j) : Nat.digits 2 (2 * j) = 0 :: Nat.digits 2 j := by
  simp [Nat.digits_def' one_lt_two (by omega : 0 < 2 * j)]

lemma digits_odd (j : ℕ) : Nat.digits 2 (2 * j + 1) = 1 :: Nat.digits 2 j := by
  simp; omega

lemma sum_range_even_odd (f : ℕ → ℕ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 1), f m
      = ∑ j ∈ Finset.range (k + 1), f (2 * j) + ∑ j ∈ Finset.range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Finset.sum_range_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ih]; ring

lemma lt_even (j : ℕ) (L : List ℕ) (hL : L ≠ []) :
    (Nat.digits 2 (2 * j) < 0 :: L) ↔ (Nat.digits 2 j < L) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hL
    simp [List.nil_lt_cons]
  · rw [digits_even j hj, List.cons_lt_cons_self]

lemma lt_even1 (j : ℕ) (L : List ℕ) : Nat.digits 2 (2 * j) < 1 :: L := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [List.nil_lt_cons]
  · simp [digits_even j hj, List.cons_lt_cons_iff]

lemma w_eq (n : ℕ) : w n = ∑ m ∈ Finset.range (n + 1),
    if Nat.digits 2 m < Nat.digits 2 n then 1 else 0 := by
  rw [w, Finset.card_filter]

lemma w_even (k : ℕ) : w (2 * k) = w k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  rw [w_eq, w_eq, sum_range_even_odd, digits_even k hk]
  simp only [digits_odd, List.cons_lt_cons_iff, lt_even _ _ (Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne')]
  simp

lemma w_odd (k : ℕ) : w (2 * k + 1) = w k + k + 1 := by
  rw [w_eq, w_eq, Finset.sum_range_succ _ k, Finset.sum_range_succ, sum_range_even_odd]
  simp only [digits_odd, lt_even1, List.cons_lt_cons_self, lt_irrefl]
  simp
  ring

lemma a_even (k : ℕ) (hk : 0 < k) : a (2 * k) = a k := by
  unfold a
  rw [digits_even k hk, List.reverse_cons, Nat.ofDigits_append_zero]

lemma a_odd (k : ℕ) : a (2 * k + 1) = a k + 2 ^ (Nat.digits 2 k).length := by
  unfold a
  rw [digits_odd k, List.reverse_cons, Nat.ofDigits_append, List.length_reverse,
    Nat.ofDigits_singleton]
  ring

lemma b_step (k : ℕ) (hk : 0 < k) (r : ℕ) (hr : r < 2) :
    A053645 (2 * k + r) = 2 * A053645 k + r := by
  have h1 := Nat.log_div_base 2 (2 * k + r)
  have h2 : 0 < Nat.log 2 (2 * k + r) := Nat.log_pos (by norm_num) (by omega)
  rw [show (2 * k + r) / 2 = k by omega] at h1
  have := Nat.pow_log_le_self 2 hk.ne'
  rw [A053645, A053645, show Nat.log 2 (2 * k + r) = Nat.log 2 k + 1 by omega, pow_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a030101.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 2 ∧ n = 2 * k + r := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- n = 1
      have : r = 1 := by omega
      subst this
      decide
    have ihk := ih k (by omega) hk
    interval_cases r
    · rw [b_step k hk 0 (by norm_num)]
      simpa [a_even k hk, w_even] using ihk
    · rw [a_odd, w_odd, b_step k hk 1 (by norm_num), w_odd, Nat.length_digits 2 k (by norm_num) (by omega)]
      have hb : A053645 k + 2 ^ Nat.log 2 k = k := by
        unfold A053645
        have : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
        omega
      push_cast
      rw [ihk, pow_succ]
      have hb' : ((A053645 k : ℕ) : ℤ) + 2 ^ Nat.log 2 k = k := by exact_mod_cast hb
      linear_combination (2 : ℤ) * hb'
