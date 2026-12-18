import OMAStatements.S_oeis_a067076
import Mathlib

namespace OMA.P067076

open OMA.S_oeis_a067076

-- Same argument as the merged proof; count lemmas closed by `split_ifs <;> omega`.

/-- Odd primes `2k + 3` below `2K + 3`, plus the prime 2. -/
lemma count_shift (K : ℕ) :
    Nat.count Nat.Prime (2 * K + 3) = Nat.count (fun k => (2 * k + 3).Prime) K + 1 := by
  induction K with
  | zero => decide
  | succ K ih =>
    have : ¬ (2 * K + 3 + 1).Prime := fun h => by have := h.eq_two_or_odd; omega
    rw [show 2 * (K + 1) + 3 = 2 * K + 3 + 1 + 1 by ring, Nat.count_succ _ (2 * K + 3 + 1),
      Nat.count_succ _ (2 * K + 3), Nat.count_succ _ K, ih, if_neg this]
    split_ifs <;> omega

/-- Below N: odd composites + primes + [1 < N] = N / 2 + [2 < N]. -/
lemma count_split (N : ℕ) : Nat.count (fun m => Odd m ∧ 1 < m ∧ ¬ m.Prime) N + Nat.count Nat.Prime N +
    (if 1 < N then 1 else 0) = N / 2 + if 2 < N then 1 else 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : N.Prime
    · have := hp.eq_two_or_odd
      have := hp.two_le
      simp only [hp, not_true_eq_false, and_false, ↓reduceIte, Nat.odd_iff] at ih ⊢
      split_ifs at ih ⊢ <;> omega
    · have : N ≠ 2 := by rintro rfl; exact hp Nat.prime_two
      simp only [hp, not_false_eq_true, and_true, ↓reduceIte, Nat.odd_iff] at ih ⊢
      split_ifs at ih ⊢ <;> omega

lemma count_even (N : ℕ) : Nat.count (fun m => 0 < m ∧ Even m) N = (N - 1) / 2 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.count_succ, ih]
    simp only [Nat.even_iff]
    split_ifs <;> omega

theorem sol : type_of% @OMA.S_oeis_a067076.main := by
  intro n hn
  have hqp := Nat.prime_nth_prime n
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOf_prime n
  have hq2 : 2 < Nat.nth Nat.Prime n :=
    (Nat.prime_nth_prime 0).two_le.trans_lt (Nat.nth_strictMono Nat.infinite_setOf_prime (by omega))
  obtain ⟨r, hr⟩ := hqp.eq_two_or_odd'.resolve_left (by omega)
  have hK : 2 * (r - 1) + 3 = Nat.nth Nat.Prime n := by omega
  have hs := count_shift (r - 1)
  have hL := count_split (Nat.nth Nat.Prime n)
  rw [hK, hc] at hs
  rw [if_pos (by omega), if_pos hq2, hc] at hL
  have ha : a n = r - 1 := by
    unfold a
    rw [show n - 1 = Nat.count (fun k => (2 * k + 3).Prime) (r - 1) by omega]
    exact Nat.nth_count (show (2 * (r - 1) + 3).Prime by rwa [hK])
  simp only [A008507, A005097, A102781, prime, Nat.add_sub_cancel, ← Nat.count_eq_card_filter_range,
    count_even, ha]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end OMA.P067076

theorem OMA.solution : type_of% @OMA.S_oeis_a067076.main := OMA.P067076.sol
