import OMAReductions.R_oeis_a380974_R1
import Mathlib

-- The five families have k (k - 1) with two digits. With R the repunit of N = k + 2 ones
-- (10 ^ N = 9 R + 1, t = 10 ^ (N + 1)): (t + 2) / 6 = 15 R + 2 gives 2 7..7 2..2,
-- (t + 2) / 3 = 30 R + 4 gives 1..1 2..2, (2 t + 1) / 3 = 60 R + 7 gives 4..4 2..2,
-- t gives 9..9 0..0 and t + 1 gives 1 0..0 1 0..0. Digit lists of digit blocks are computed by
-- induction with Nat.digits_add.

namespace TwoDigitFamilies

open OMA.S_oeis_a380974

/-- The repunit with `n` ones. -/
def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * rep n

lemma pow_ten (n : ℕ) : 10 ^ n = 9 * rep n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, rep]; ring

/-- A block of `n` copies of the digit `d` below a nonzero number `y`. -/
lemma digits_block (d : ℕ) (hd0 : d ≠ 0) (hd : d < 10) (y : ℕ) (n : ℕ) :
    Nat.digits 10 (d * rep n + 10 ^ n * y) = List.replicate n d ++ Nat.digits 10 y := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    have h : d * rep (n + 1) + 10 ^ (n + 1) * y = d + 10 * (d * rep n + 10 ^ n * y) := by
      rw [rep, pow_succ]; ring
    rw [h, Nat.digits_add 10 (by norm_num) _ _ hd (Or.inl hd0), ih]
    rfl

/-- A block of `n` zeros below a nonzero number `y`. -/
lemma digits_zeros (y : ℕ) (hy : y ≠ 0) (n : ℕ) :
    Nat.digits 10 (10 ^ n * y) = List.replicate n 0 ++ Nat.digits 10 y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 10 ^ (n + 1) * y = 0 + 10 * (10 ^ n * y) := by rw [pow_succ]; ring
    have hne : 10 ^ n * y ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hy
    rw [h, Nat.digits_add 10 (by norm_num) _ _ (by norm_num) (Or.inr hne), ih]
    rfl

lemma rep_pos (n : ℕ) (hn : 1 ≤ n) : rep n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [rep]

theorem families (k : ℕ) :
    P ((10 ^ (3 + k) + 2) / 6) ∧ P ((10 ^ (3 + k) + 2) / 3) ∧ P ((2 * 10 ^ (3 + k) + 1) / 3) ∧
      P (10 ^ (3 + k)) ∧ P (10 ^ (3 + k) + 1) := by
  set N := k + 2 with hN
  have h3 : 3 + k = N + 1 := by omega
  rw [h3]
  have hu := pow_ten N
  have hu1 := pow_ten (N + 1)
  set R := rep N with hR
  have hR1 : rep (N + 1) = 10 * R + 1 := by rw [rep]; ring
  have hRne : R ≠ 0 := rep_pos N (by omega)
  have ht : 10 ^ (N + 1) = 90 * R + 10 := by rw [pow_succ, hu]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (10^n + 2)/6: 2 7...7 2...2
    have hm : (10 ^ (N + 1) + 2) / 6 = 15 * R + 2 := by rw [ht]; omega
    rw [hm, P, show 15 * R + 2 - 1 = 15 * R + 1 by omega]
    have hv : (15 * R + 2) * (15 * R + 1) = 2 * rep N + 10 ^ N * (7 * rep N + 10 ^ N * 2) := by
      rw [hu, ← hR]; ring
    rw [hv, digits_block 2 (by norm_num) (by norm_num), digits_block 7 (by norm_num) (by norm_num)]
    have hN0 : N ≠ 0 := by omega
    simp [List.toFinset_replicate_of_ne_zero hN0]
  · -- (10^n + 2)/3: 1...1 2...2
    have hm : (10 ^ (N + 1) + 2) / 3 = 30 * R + 4 := by rw [ht]; omega
    rw [hm, P, show 30 * R + 4 - 1 = 30 * R + 3 by omega]
    have hv : (30 * R + 4) * (30 * R + 3) =
        2 * rep (N + 1) + 10 ^ (N + 1) * (1 * rep (N + 1) + 10 ^ (N + 1) * 0) := by
      rw [hR1, ht]; ring
    rw [hv, digits_block 2 (by norm_num) (by norm_num), digits_block 1 (by norm_num) (by norm_num)]
    simp [List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero N)]
  · -- (2 10^n + 1)/3: 4...4 2...2
    have hm : (2 * 10 ^ (N + 1) + 1) / 3 = 60 * R + 7 := by rw [ht]; omega
    rw [hm, P, show 60 * R + 7 - 1 = 60 * R + 6 by omega]
    have hv : (60 * R + 7) * (60 * R + 6) =
        2 * rep (N + 1) + 10 ^ (N + 1) * (4 * rep (N + 1) + 10 ^ (N + 1) * 0) := by
      rw [hR1, ht]; ring
    rw [hv, digits_block 2 (by norm_num) (by norm_num), digits_block 4 (by norm_num) (by norm_num)]
    simp [List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero N)]
  · -- 10^n: 9...9 0...0
    rw [P]
    have hv : 10 ^ (N + 1) * (10 ^ (N + 1) - 1) = 10 ^ (N + 1) * (9 * rep (N + 1) + 10 ^ (N + 1) * 0) := by
      rw [hu1]; simp
    rw [hv, digits_zeros _ (by rw [hR1]; omega), digits_block 9 (by norm_num) (by norm_num)]
    simp [List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero N)]
  · -- 10^n + 1: 1 0...0 1 0...0
    rw [P, Nat.add_sub_cancel]
    have hv : (10 ^ (N + 1) + 1) * 10 ^ (N + 1) = 10 ^ (N + 1) * (1 + 10 * (10 ^ N * 1)) := by
      rw [pow_succ]; ring
    rw [hv, digits_zeros _ (by omega), Nat.digits_add 10 (by norm_num) _ _ (by norm_num)
      (Or.inl (by norm_num)), digits_zeros _ (by norm_num)]
    simp [List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero N),
      List.toFinset_replicate_of_ne_zero (show N ≠ 0 by omega)]

end TwoDigitFamilies

theorem OMA.solution : OMA.R_oeis_a380974_R1.H1 := by
  intro k
  exact TwoDigitFamilies.families k
