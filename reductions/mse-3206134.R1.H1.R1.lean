import OMAReductions.R_mse_3206134_R1
import Mathlib

/-!
# Leading digits of an all-odd palindromic product

Split the all-odd case by the five-adic content of the product.
If five divides the step but not the first term, no term is a multiple of five.
Otherwise the product is an odd multiple of five, so it ends in the digit five, and a
palindrome that ends in five also starts with five. If moreover twenty-five divides the
product (always so for ten or more terms, or when five divides the step), the product ends
in 25 or 75, so it starts with 52 or 57. This confines the product to short intervals.

All three hypotheses are special cases of the target with extra necessary conditions.
They carry the open content of the question.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H1_R1

open Finset OMA.S_mse_3206134

/-- No term of the all-odd progression is a multiple of five. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → a % 5 ≠ 0 → d % 5 = 0 →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

/-- Six to nine odd terms, exactly one factor five in the product, leading digit five. -/
def H2 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → n ≤ 9 → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → d % 5 ≠ 0 →
    (∏ i ∈ range n, (a + i * d)) % 10 = 5 →
    ¬ 25 ∣ ∏ i ∈ range n, (a + i * d) →
    (∃ k, 5 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
      ∏ i ∈ range n, (a + i * d) < 6 * 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

/-- The product is an odd multiple of twenty-five and starts with 52 or 57. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → (a % 5 = 0 ∨ d % 5 ≠ 0) →
    (((∏ i ∈ range n, (a + i * d)) % 100 = 25 ∧
      ∃ k, 52 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 53 * 10 ^ k) ∨
     ((∏ i ∈ range n, (a + i * d)) % 100 = 75 ∧
      ∃ k, 57 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 58 * 10 ^ k)) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

/-- The last two digits of a palindrome, reversed, are its first two digits. -/
theorem leading_two {m : ℕ} (hm : 10 ≤ m) (hpal : IsPalindrome m) :
    ∃ k, (10 * (m % 10) + m / 10 % 10) * 10 ^ k ≤ m ∧
      m < (10 * (m % 10) + m / 10 % 10 + 1) * 10 ^ k := by
  have hdig : Nat.digits 10 m = m % 10 :: m / 10 % 10 :: Nat.digits 10 (m / 10 / 10) := by
    rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]
  have hval := Nat.ofDigits_digits 10 m
  unfold IsPalindrome at hpal
  rw [← hpal, hdig] at hval
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
    Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_id] at hval
  have hlt : Nat.ofDigits 10 (Nat.digits 10 (m / 10 / 10)).reverse <
      10 ^ (Nat.digits 10 (m / 10 / 10)).reverse.length :=
    Nat.ofDigits_lt_base_pow_length (by norm_num) (fun x hx =>
      Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at hlt
  refine ⟨(Nat.digits 10 (m / 10 / 10)).length, ?_, ?_⟩
  · have e : (10 * (m % 10) + m / 10 % 10) * 10 ^ (Nat.digits 10 (m / 10 / 10)).length =
        10 ^ (Nat.digits 10 (m / 10 / 10)).length * (m / 10 % 10 + 10 * (m % 10 + 0)) := by ring
    rw [e]
    exact (Nat.le_add_left _ _).trans hval.le
  · have e : (10 * (m % 10) + m / 10 % 10 + 1) * 10 ^ (Nat.digits 10 (m / 10 / 10)).length =
        10 ^ (Nat.digits 10 (m / 10 / 10)).length +
        10 ^ (Nat.digits 10 (m / 10 / 10)).length * (m / 10 % 10 + 10 * (m % 10 + 0)) := by ring
    rw [e]
    exact hval.symm.le.trans_lt (Nat.add_lt_add_right hlt _)

theorem five_hit (a d : ℕ) (hd : d % 5 ≠ 0) : ∃ i < 5, 5 ∣ a + i * d := by
  have small : ∀ u < 5, ∀ v < 5, v ≠ 0 → ∃ i < 5, (u + i * v) % 5 = 0 := by decide
  obtain ⟨i, hi, h⟩ := small (a % 5) (Nat.mod_lt _ (by decide)) (d % 5)
    (Nat.mod_lt _ (by decide)) hd
  refine ⟨i, hi, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [← h]
  simp [Nat.add_mod, Nat.mul_mod]

theorem two_terms {n a d i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n)
    (h1 : 5 ∣ a + i * d) (h2 : 5 ∣ a + j * d) : 25 ∣ ∏ i ∈ range n, (a + i * d) := by
  have hsub : ({i, j} : Finset ℕ) ⊆ range n := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  have := prod_dvd_prod_of_subset _ _ (fun i => a + i * d) hsub
  rw [prod_pair hij] at this
  exact (Nat.mul_dvd_mul h1 h2).trans this

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R1.H1 := by
  intro h1 h2 h3 n a d hn ha hd ha2 hd2 h11 hpal
  by_cases hu : a % 5 ≠ 0 ∧ d % 5 = 0
  · exact h1 n a d hn ha hd ha2 hd2 hu.1 hu.2 h11 hpal
  have hcase : a % 5 = 0 ∨ d % 5 ≠ 0 := by omega
  have hodd : (∏ i ∈ range n, (a + i * d)) % 2 = 1 := by
    refine Nat.odd_iff.mp (prod_induction _ Odd (fun _ _ => Odd.mul) odd_one ?_)
    intro i _
    exact (Nat.odd_iff.mpr ha2).add_even ((Nat.even_iff.mpr hd2).mul_left i)
  have hfive : 5 ∣ ∏ i ∈ range n, (a + i * d) := by
    by_cases h : d % 5 = 0
    · exact (show 5 ∣ a + 0 * d by omega).trans
        (dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr (by omega)))
    · obtain ⟨i, hi, hdi⟩ := five_hit a d h
      exact hdi.trans (dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr (by omega)))
  by_cases h25 : 25 ∣ ∏ i ∈ range n, (a + i * d)
  · refine h3 n a d hn ha hd ha2 hd2 hcase ?_ h11 hpal
    generalize (∏ i ∈ range n, (a + i * d)) = P at *
    obtain ⟨k, hk1, hk2⟩ := leading_two (by omega) hpal
    have : P % 100 = 25 ∨ P % 100 = 75 := by omega
    rcases this with h | h
    · rw [show 10 * (P % 10) + P / 10 % 10 = 52 by omega] at hk1 hk2
      exact Or.inl ⟨h, k, hk1, hk2⟩
    · rw [show 10 * (P % 10) + P / 10 % 10 = 57 by omega] at hk1 hk2
      exact Or.inr ⟨h, k, hk1, hk2⟩
  · have hd5 : d % 5 ≠ 0 := by
      intro h
      exact h25 (two_terms (i := 0) (j := 1) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    have hn9 : n ≤ 9 := by
      by_contra hlt
      obtain ⟨i, hi, hdi⟩ := five_hit a d hd5
      refine h25 (two_terms (i := i) (j := i + 5) (by omega) (by omega) (by omega) hdi ?_)
      rw [show a + (i + 5) * d = (a + i * d) + 5 * d by ring]
      exact dvd_add hdi (dvd_mul_right 5 d)
    refine h2 n a d hn hn9 ha hd ha2 hd2 hd5 (by omega) h25 ?_ h11 hpal
    generalize (∏ i ∈ range n, (a + i * d)) = P at *
    by_cases hP : P < 10
    · exact ⟨0, by omega, by omega⟩
    obtain ⟨k, hk1, hk2⟩ := leading_two (by omega) hpal
    have h5 : P % 10 = 5 := by omega
    have hlt : P / 10 % 10 < 10 := Nat.mod_lt _ (by norm_num)
    rw [h5] at hk1 hk2
    refine ⟨k + 1, ?_, ?_⟩
    · rw [pow_succ]
      nlinarith [Nat.zero_le (P / 10 % 10 * 10 ^ k)]
    · rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right (10 ^ k)
        (show 10 * 5 + P / 10 % 10 + 1 ≤ 60 by omega)]

end OMA.R_mse_3206134_R1_H1_R1
