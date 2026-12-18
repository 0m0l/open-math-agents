import OMAStatements.S_oeis_a100661

-- Arndt's conjecture for Wasserman's sequence, statement #51806.
-- First proof #53545 supplies the greedy recurrence. Padding the binary
-- digits handles the leading bit, and one induction controls size and weight.
open OMA.S_oeis_a100661

private lemma weight_high (m x : ℕ) (hx : x < 2 ^ m) :
    wt (2 ^ m + x) = wt x + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by decide) x).mpr hx)
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := 1) (n := x) (k := k)
    (by decide) (by decide)
  rw [← hk, Nat.mul_one, Nat.add_comm x] at h
  unfold wt
  rw [← h]
  simp

private lemma weight_pow (m : ℕ) : wt (2 ^ m) = 1 := by
  simpa [wt] using weight_high m 0 (Nat.two_pow_pos m)

private lemma weight_pos (n : ℕ) (hn : 0 < n) : 0 < wt n :=
  lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn.ne'))
    (List.le_sum_of_mem (List.getLast_mem _))

private lemma minimum (n k : ℕ) (hk : wt (n + k) ≤ k)
    (lower : ∀ i, i < k → i < wt (n + i)) : a n = k := by
  have hle : a n ≤ k := Nat.sInf_le (s := {i | wt (n + i) ≤ i}) hk
  have hmem : wt (n + a n) ≤ a n :=
    Nat.sInf_mem (s := {i | wt (n + i) ≤ i}) ⟨k, hk⟩
  by_contra! h
  exact (lower _ (by omega)).not_ge hmem

private lemma greedy (m j : ℕ) (hj : j + 1 < 2 ^ m) :
    a (2 ^ m + j) = a (j + 1) + 1 := by
  let t := j + 1
  have ht : t < 2 ^ m := hj
  have top : wt (t + (2 ^ m - t)) ≤ 2 ^ m - t := by
    rw [Nat.add_sub_cancel' ht.le, weight_pow]; omega
  have bound : a t ≤ 2 ^ m - t := Nat.sInf_le (s := {i | wt (t + i) ≤ i}) top
  have fits : wt (t + a t) ≤ a t := Nat.sInf_mem (s := {i | wt (t + i) ≤ i}) ⟨_, top⟩
  change a (2 ^ m + j) = a t + 1
  apply minimum
  · rw [show 2 ^ m + j + (a t + 1) = 2 ^ m + (t + a t) by dsimp [t]; omega]
    by_cases h : t + a t < 2 ^ m
    · rw [weight_high _ _ h]; omega
    · rw [show t + a t = 2 ^ m by omega, ← Nat.mul_two, ← pow_succ, weight_pow]; omega
  · intro i hi
    cases i with
    | zero => exact weight_pos _ (by have := Nat.two_pow_pos m; omega)
    | succ i =>
      rw [show 2 ^ m + j + (i + 1) = 2 ^ m + (t + i) by dsimp [t]; omega,
        weight_high _ _ (by change i + 1 < a t + 1 at hi; omega)]
      by_contra! h
      have : a t ≤ i := Nat.sInf_le (s := {k | wt (t + k) ≤ k}) (show wt (t + i) ≤ i by omega)
      change i + 1 < a t + 1 at hi
      omega

private lemma weight_and_size (n : ℕ) (hn : 0 < n) :
    a n = wt (A108918 n) ∧ ∀ m, n < 2 ^ m → A108918 n < 2 ^ m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let L := Nat.log 2 n
    have low : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have high : n < 2 ^ L * 2 := by
      simpa [L, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have size (m : ℕ) (hm : n < 2 ^ m) : 2 ^ (L + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (Nat.log_lt_of_lt_pow hn.ne' hm)
    rw [A108918, dif_neg hn.ne']
    split_ifs with edge
    · refine ⟨?_, fun m hm => lt_of_le_of_lt low hm⟩
      rw [weight_pow]
      apply minimum
      · rw [edge, weight_pow]
      · intro i hi
        obtain rfl : i = 0 := by omega
        simpa using weight_pos n hn
    · let t := n - 2 ^ L + 1
      change n + 1 ≠ 2 ^ (L + 1) at edge
      rw [pow_succ] at edge
      have ht : t < 2 ^ L := by dsimp [t]; omega
      obtain ⟨wtEq, small⟩ := ih t (by omega) (by dsimp [t]; omega)
      have hA := small L ht
      refine ⟨?_, ?_⟩
      · change a n = wt (A108918 t + 2 ^ L)
        rw [Nat.add_comm, weight_high _ _ hA, ← wtEq]
        simpa only [Nat.add_sub_of_le low] using greedy L (n - 2 ^ L) ht
      · intro m hm
        have h := size m hm
        rw [pow_succ] at h
        change A108918 t + 2 ^ L < 2 ^ m
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a100661.main := fun n hn =>
  (weight_and_size n hn).1
