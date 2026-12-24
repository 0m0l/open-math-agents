import OMAStatements.S_oeis_a159864
import Mathlib

open OMA.S_oeis_a159864 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a159864.main := by
  have hrec : ∀ j i, D j (i + 2) = D j (i + 1) + D j i := fun j => by
    induction j with
    | zero => intro i; show (Nat.fib (i + 2) : ℤ) = Nat.fib (i + 1) + Nat.fib i; rw [Nat.fib_add_two]; push_cast; ring
    | succ j ih =>
      intro i; show D j (i + 3) - D j (i + 2) = (D j (i + 2) - D j (i + 1)) + (D j (i + 1) - D j i)
      linear_combination ih (i + 1) - ih i
  have shift (j i : ℕ) : D (j + 1) (i + 1) = D j i := by
    show D j (i + 2) - D j (i + 1) = D j i; linear_combination hrec j i
  have E : ∀ j, D j 0 = (-1) ^ (j + 1) * (Nat.fib j : ℤ) ∧ D (j + 1) 0 = (-1) ^ (j + 2) * (Nat.fib (j + 1) : ℤ) := fun j => by
    induction j with
    | zero =>
      exact ⟨by show (Nat.fib 0 : ℤ) = _; norm_num,
        by show (Nat.fib 1 : ℤ) - (Nat.fib 0 : ℤ) = _; norm_num⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hf : (Nat.fib (j + 2) : ℤ) = Nat.fib j + Nat.fib (j + 1) := by exact_mod_cast Nat.fib_add_two (n := j)
      show D (j + 1) 1 - D (j + 1) 0 = _
      rw [shift j 0, ih.1, ih.2, hf]; ring
  have row (n : ℕ) : ∑ k ∈ range (n + 3), T (n + 2) k =
      (Nat.fib (n + 2) : ℤ) + ∑ k ∈ range (n + 1), T n k + D (n + 2) 0 := by
    rw [sum_range_succ, sum_range_succ']
    have hmid : ∑ k ∈ range (n + 1), T (n + 2) (k + 1) = ∑ k ∈ range (n + 1), T n k :=
      sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        show D (k + 1) (n + 2 - (k + 1)) = D k (n - k)
        rw [show n + 2 - (k + 1) = (n - k) + 1 by omega]; exact shift k (n - k)
    have h0 : T (n + 2) 0 = Nat.fib (n + 2) := rfl
    have hl : T (n + 2) (n + 2) = D (n + 2) 0 := by show D (n + 2) (n + 2 - (n + 2)) = _; rw [Nat.sub_self]
    rw [hmid, h0, hl]; ring
  have ev : ∀ m, ∑ k ∈ range (2 * m + 1), T (2 * m) k = 0 := fun m => by
    induction m with
    | zero => simp [T, D]
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show 2 * (m + 1) = 2 * m + 2 by ring, row]
      have hE : D (2 * m + 2) 0 = -(Nat.fib (2 * m + 2) : ℤ) := by
        rw [(E (2 * m + 2)).1, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
      linear_combination ih + hE
  have od : ∀ m, ∑ k ∈ range (2 * m + 2), T (2 * m + 1) k = 2 * (Nat.fib (2 * m + 2) : ℤ) := fun m => by
    induction m with
    | zero =>
      show ∑ k ∈ range 2, T 1 k = 2 * (Nat.fib 2 : ℤ)
      rw [sum_range_succ, sum_range_one]
      show (Nat.fib 1 : ℤ) + ((Nat.fib 1 : ℤ) - (Nat.fib 0 : ℤ)) = _; norm_num [Nat.fib_two]
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by ring, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, row]
      have hE : D (2 * m + 3) 0 = Nat.fib (2 * m + 3) := by
        rw [(E (2 * m + 3)).1, show 2 * m + 3 + 1 = 2 * (m + 2) by ring, pow_mul]; norm_num
      have hf : (Nat.fib (2 * m + 4) : ℤ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
        exact_mod_cast Nat.fib_add_two (n := 2 * m + 2)
      linear_combination ih + hE - 2 * hf
  exact fun n => ⟨ev n, od n⟩
