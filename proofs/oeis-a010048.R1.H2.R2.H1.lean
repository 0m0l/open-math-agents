import OMAReductions.R_oeis_a010048_R1_H2_R2

/-!
The alternating sum of an even Fibonomial row is nonzero.

Step `oeis-a010048.R1.H2.R2.H1`: for every even `n ≥ 4`,
`∑ k ≤ n, (-1)^k * C_F(n, k) ≠ 0`, i.e. the row polynomial of A010048 has no root at `-1`.

Proof, modulo 5 (where `x^2 - x - 1 = (x - 3)^2`):
* `F j = 2 * j * 3^j` in `ZMod 5`;
* the triangle `U a k = C_F(a + k, k)` satisfies
  `U (a+1) (k+1) = F (a+2) * U (a+1) k + F k * U a (k+1)` (from `Nat.fib_add`), which is proved
  division-free through `U a k * P a * P k = P (a + k)` with `P` the Fibonacci factorial;
* hence `C_F(a + k, k) = C(a + k, k) * 3^(a * k)` in `ZMod 5` (the classical mod-five Fibonomial
  congruence; see J. M. Holte, A Lucas-type theorem for Fibonomial-coefficient residues, 1994, and
  J. Southwick, arXiv:1604.04775);
* for `n = 2 m` the weight `3^(a * k)` is `1` for even `k` and `2 * (-1)^m` for odd `k`, so the
  alternating sum is `3 * 2^n * (1 - 2 * (-1)^m)` in `ZMod 5`, which is never zero.
-/

namespace OMAFibAlt

open Finset OMA.S_oeis_a010048

/-- Fibonacci factorial `F 1 * F 2 * ... * F n`. -/
def fibFact (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

lemma fibFact_zero : fibFact 0 = 1 := by
  simp [fibFact]

lemma fibFact_succ (n : ℕ) : fibFact (n + 1) = fibFact n * Nat.fib (n + 1) := by
  simp [fibFact, Finset.prod_range_succ]

lemma fibFact_pos (n : ℕ) : 0 < fibFact n :=
  Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

/-- The Fibonomial triangle in the coordinates `(a, k) = (n - k, k)`, defined by its recurrence. -/
def U : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (_ + 1), 0 => 1
  | (a + 1), (k + 1) => Nat.fib (a + 2) * U (a + 1) k + Nat.fib k * U a (k + 1)

lemma U_zero_left (k : ℕ) : U 0 k = 1 := by
  simp [U]

lemma U_zero_right (a : ℕ) : U a 0 = 1 := by
  cases a <;> simp [U]

lemma U_succ_succ (a k : ℕ) :
    U (a + 1) (k + 1) = Nat.fib (a + 2) * U (a + 1) k + Nat.fib k * U a (k + 1) := by
  simp [U]

lemma U_mul (a : ℕ) : ∀ k : ℕ, U a k * fibFact a * fibFact k = fibFact (a + k) := by
  induction a with
  | zero =>
    intro k
    simp [U_zero_left, fibFact_zero]
  | succ a iha =>
    intro k
    induction k with
    | zero => simp [U_zero_right, fibFact_zero]
    | succ k ihk =>
      have h1 := iha (k + 1)
      have hfib := Nat.fib_add (a + 1) k
      have e1 : a + 1 + (k + 1) = (a + 1 + k) + 1 := by ring
      have e2 : a + (k + 1) = a + 1 + k := by ring
      rw [e2] at h1
      rw [e1, fibFact_succ (a + 1 + k), U_succ_succ, hfib]
      have h1' : U a (k + 1) * fibFact (a + 1) * fibFact (k + 1) =
          fibFact (a + 1 + k) * Nat.fib (a + 1) := by
        rw [fibFact_succ a, ← h1]
        ring
      have hk' : U (a + 1) k * fibFact (a + 1) * fibFact (k + 1) =
          fibFact (a + 1 + k) * Nat.fib (k + 1) := by
        rw [fibFact_succ k, ← ihk]
        ring
      calc (Nat.fib (a + 2) * U (a + 1) k + Nat.fib k * U a (k + 1)) * fibFact (a + 1) *
            fibFact (k + 1)
          = Nat.fib (a + 2) * (U (a + 1) k * fibFact (a + 1) * fibFact (k + 1)) +
            Nat.fib k * (U a (k + 1) * fibFact (a + 1) * fibFact (k + 1)) := by ring
        _ = fibFact (a + 1 + k) *
            (Nat.fib (a + 1) * Nat.fib k + Nat.fib (a + 1 + 1) * Nat.fib (k + 1)) := by
          rw [hk', h1']
          ring

lemma prod_mul_fibFact (a : ℕ) :
    ∀ k : ℕ, (∏ i ∈ Finset.range k, Nat.fib (a + k - i)) * fibFact a = fibFact (a + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have e : ∀ i ∈ Finset.range k, Nat.fib (a + (k + 1) - (i + 1)) = Nat.fib (a + k - i) := by
      intro i _
      congr 1
      omega
    rw [Finset.prod_congr rfl e]
    have e1 : a + (k + 1) = (a + k) + 1 := by ring
    rw [e1, fibFact_succ (a + k), ← ih]
    simp
    ring

lemma fibonomial_eq_U (a k : ℕ) : fibonomial (a + k) k = U a k := by
  unfold fibonomial
  have h1 := prod_mul_fibFact a k
  have h2 := U_mul a k
  have h3 : (∏ i ∈ Finset.range k, Nat.fib (a + k - i)) = U a k * fibFact k := by
    have hpos := fibFact_pos a
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, ← h2]
    ring
  rw [h3]
  exact Nat.mul_div_cancel _ (fibFact_pos k)

lemma five_eq_zero : (5 : ZMod 5) = 0 := by decide

lemma fib_zmod5 (j : ℕ) : (Nat.fib j : ZMod 5) = 2 * (j : ZMod 5) * 3 ^ j := by
  have key : ∀ j : ℕ, (Nat.fib j : ZMod 5) = 2 * (j : ZMod 5) * 3 ^ j ∧
      (Nat.fib (j + 1) : ZMod 5) = 2 * ((j + 1 : ℕ) : ZMod 5) * 3 ^ (j + 1) := by
    intro j
    induction j with
    | zero => constructor <;> decide
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.fib_add_two, Nat.cast_add, ih.1, ih.2]
      push_cast
      linear_combination (-(2 * (j : ZMod 5) + 6) * 3 ^ j) * five_eq_zero
  exact (key j).1

lemma U_zmod5 (a : ℕ) :
    ∀ k : ℕ, (U a k : ZMod 5) = ((a + k).choose k : ZMod 5) * 3 ^ (a * k) := by
  induction a with
  | zero =>
    intro k
    simp [U_zero_left]
  | succ a iha =>
    intro k
    induction k with
    | zero => simp [U_zero_right]
    | succ k ihk =>
      have h1 := iha (k + 1)
      have e2 : a + (k + 1) = a + 1 + k := by ring
      rw [e2] at h1
      have hC : (((a + 1 + k).choose (k + 1) : ℕ) : ZMod 5) * ((k : ZMod 5) + 1) =
          ((a + 1 + k).choose k : ZMod 5) * ((a : ZMod 5) + 1) := by
        have := Nat.choose_succ_right_eq (a + 1 + k) k
        have e3 : a + 1 + k - k = a + 1 := by omega
        rw [e3] at this
        have h := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at h
        exact h
      have e1 : a + 1 + (k + 1) = (a + 1 + k) + 1 := by ring
      rw [U_succ_succ, e1, Nat.choose_succ_succ]
      push_cast
      rw [ihk, h1, fib_zmod5, fib_zmod5]
      push_cast
      linear_combination
        (2 * 3 ^ (a * (k + 1) + k)) * hC +
        (3 ^ (a * (k + 1) + k) * ((4 * (a : ZMod 5) + 7) * ((a + 1 + k).choose k : ZMod 5)
          - ((a + 1 + k).choose (k + 1) : ZMod 5))) * five_eq_zero

lemma three_pow_four : (3 : ZMod 5) ^ 4 = 1 := by decide

lemma three_sq : (3 : ZMod 5) ^ 2 = -1 := by decide

lemma three_pow_four_mul (x : ℕ) : (3 : ZMod 5) ^ (4 * x) = 1 := by
  rw [pow_mul, three_pow_four, one_pow]

lemma three_pow_two_mul (x : ℕ) : (3 : ZMod 5) ^ (2 * x) = (-1) ^ x := by
  rw [pow_mul, three_sq]

lemma neg_one_pow_two_mul (x : ℕ) : (-1 : ZMod 5) ^ (2 * x) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

/-- The sign pattern of `3 ^ (a * k)` on an even antidiagonal `a + k = m + m`. -/
lemma term_id (a k m : ℕ) (h : a + k = m + m) :
    (-1 : ZMod 5) ^ k * 3 ^ (a * k) =
      3 * ((-1) ^ k + 1) + 3 * ((-1) ^ k - 1) * (2 * (-1) ^ m) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i := ⟨m - j, by omega⟩
    have e : 2 * i * (2 * j) = 4 * (i * j) := by ring
    rw [e, three_pow_four_mul, neg_one_pow_two_mul]
    linear_combination (-1 : ZMod 5) * five_eq_zero
  · obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 1 := ⟨m - j - 1, by omega⟩
    obtain rfl : m = i + j + 1 := by omega
    have e : (2 * i + 1) * (2 * j + 1) = 4 * (i * j) + 2 * (i + j) + 1 := by ring
    have hA : (3 : ZMod 5) ^ (4 * (i * j) + 2 * (i + j) + 1) = (-1) ^ (i + j) * 3 := by
      rw [pow_add, pow_add, three_pow_four_mul, three_pow_two_mul, pow_one, one_mul]
    have hB : (-1 : ZMod 5) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, neg_one_pow_two_mul, one_mul]
    have hC : (-1 : ZMod 5) ^ (i + j + 1) = -(-1) ^ (i + j) := by
      rw [pow_succ]
      ring
    rw [e, hA, hB, hC]
    linear_combination (-3 * (-1 : ZMod 5) ^ (i + j)) * five_eq_zero

lemma sum_choose_zmod5 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ZMod 5) = 2 ^ n := by
  have h := congrArg (Nat.cast : ℕ → ZMod 5) (Nat.sum_range_choose n)
  push_cast at h
  exact h

lemma alt_sum_choose_zmod5 (n : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ZMod 5) ^ k * ((n.choose k : ℕ) : ZMod 5) = 0 := by
  have h := congrArg (Int.cast : ℤ → ZMod 5) (Int.alternating_sum_range_choose_of_ne hn)
  push_cast at h
  exact h

lemma alt_sum_zmod5 (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ Finset.range (m + m + 1), (-1 : ZMod 5) ^ k * ((fibonomial (m + m) k : ℕ) : ZMod 5) =
      3 * 2 ^ (m + m) * (1 - 2 * (-1) ^ m) := by
  have hterm : ∀ k ∈ Finset.range (m + m + 1),
      (-1 : ZMod 5) ^ k * ((fibonomial (m + m) k : ℕ) : ZMod 5) =
        (3 + 6 * (-1) ^ m) * ((-1 : ZMod 5) ^ k * (((m + m).choose k : ℕ) : ZMod 5)) +
        (3 - 6 * (-1) ^ m) * (((m + m).choose k : ℕ) : ZMod 5) := by
    intro k hk
    have hk' : k ≤ m + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨a, ha⟩ : ∃ a, a + k = m + m := ⟨m + m - k, by omega⟩
    have hU := U_zmod5 a k
    rw [← fibonomial_eq_U, ha] at hU
    rw [hU]
    have ht := term_id a k m ha
    linear_combination (((m + m).choose k : ℕ) : ZMod 5) * ht
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_choose_zmod5, alt_sum_choose_zmod5 (m + m) (by omega)]
  ring

lemma two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide

lemma three_ne_zero_zmod5 : (3 : ZMod 5) ≠ 0 := by decide

lemma val_pos_ne_zero : (1 - 2 * 1 : ZMod 5) ≠ 0 := by decide

lemma val_neg_ne_zero : (1 - 2 * (-1) : ZMod 5) ≠ 0 := by decide

lemma alt_sum_ne_zero (m : ℕ) : (3 * 2 ^ (m + m) * (1 - 2 * (-1) ^ m) : ZMod 5) ≠ 0 := by
  have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : (2 : ZMod 5) ^ (m + m) ≠ 0 := pow_ne_zero _ two_ne_zero_zmod5
  rcases neg_one_pow_eq_or (ZMod 5) m with hs | hs
  · rw [hs]
    exact mul_ne_zero (mul_ne_zero three_ne_zero_zmod5 h2) val_pos_ne_zero
  · rw [hs]
    exact mul_ne_zero (mul_ne_zero three_ne_zero_zmod5 h2) val_neg_ne_zero

end OMAFibAlt

theorem OMA.solution : OMA.R_oeis_a010048_R1_H2_R2.H1 := by
  intro n hn h4 h0
  obtain ⟨m, rfl⟩ := hn
  have hz := congrArg (Int.cast : ℤ → ZMod 5) h0
  push_cast at hz
  rw [OMAFibAlt.alt_sum_zmod5 m (by omega)] at hz
  exact OMAFibAlt.alt_sum_ne_zero m hz
