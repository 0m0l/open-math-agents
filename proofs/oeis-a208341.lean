import OMAStatements.S_oeis_a208341
import Mathlib

open OMA.S_oeis_a208341

open Polynomial

private def F (a b : ℕ) : ℕ := ∑ i ∈ Finset.range (a + 1), (b + i).choose i * a.choose i

private lemma T_eq (n k : ℕ) (h : k ≤ n) : T n k = (F k (n - k) : ℚ) := by
  unfold T hyp2F1 F
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := Nat.cast_ascFactorial ℚ (n - k + 1) j
  push_cast [Nat.cast_sub h] at e
  rw [← e, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    ascPochhammer_eval_one, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp
  rw [pow_right_comm]; simp

private lemma vand (b i : ℕ) : (b + i).choose i = ∑ j ∈ Finset.range (i + 1), b.choose j * i.choose j := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  rw [Nat.choose_symm (by omega)]

private lemma sumc (a j : ℕ) : ∑ i ∈ Finset.range (a + 1), a.choose i * i.choose j = a.choose j * 2 ^ (a - j) := by
  rcases Nat.lt_or_ge a j with h | h
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    apply Finset.sum_eq_zero; intro i hi; simp at hi
    rw [Nat.choose_eq_zero_of_lt (show i < j by omega), mul_zero]
  · obtain ⟨r, rfl⟩ : ∃ r, a = j + r := ⟨a - j, by omega⟩
    rw [show j + r + 1 = j + (r + 1) by ring, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by simp at hi; rw [Nat.choose_eq_zero_of_lt (show i < j by omega), mul_zero]),
      zero_add, show j + r - j = r by omega, ← Nat.sum_range_choose r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp at ht
    rw [@Nat.choose_mul (j + r) (j + t) j (by omega), show j + r - j = r by omega, show j + t - j = t by omega]

private lemma FG (a b : ℕ) : F a b = ∑ i ∈ Finset.range (a + 1), 2 ^ (a - i) * b.choose i * a.choose i := by
  unfold F
  have h1 : ∀ i ∈ Finset.range (a + 1), (b + i).choose i * a.choose i =
      ∑ j ∈ Finset.range (a + 1), a.choose i * (b.choose j * i.choose j) := by
    intro i hi
    simp at hi
    rw [vand, Finset.sum_mul]
    rw [show a + 1 = (i + 1) + (a - i) by omega, Finset.sum_range_add _ (i + 1) (a - i)]
    rw [Finset.sum_eq_zero (s := Finset.range (a - i)) (fun j _ => by
      rw [Nat.choose_eq_zero_of_lt (show i < i + 1 + j by omega)]; ring), add_zero]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  have := sumc a j
  calc ∑ i ∈ Finset.range (a + 1), a.choose i * (b.choose j * i.choose j)
      = b.choose j * ∑ i ∈ Finset.range (a + 1), a.choose i * i.choose j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 2 ^ (a - j) * b.choose j * a.choose j := by rw [this]; ring

private lemma sym (a b : ℕ) : (F a b : ℚ) * 2 ^ b = (F b a : ℚ) * 2 ^ a := by
  have ext : ∀ x y, F x y * 2 ^ y = ∑ i ∈ Finset.range (x + y + 1), 2 ^ (x + y - i) * y.choose i * x.choose i := by
    intro x y
    rw [FG, Finset.sum_mul, show x + y + 1 = x + 1 + y by ring, Finset.sum_range_add _ (x + 1),
      Finset.sum_eq_zero (s := Finset.range y) fun i _ => by simp [Nat.choose_eq_zero_of_lt (by omega : x < x + 1 + i)], add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    rw [show x + y - i = x - i + y by omega, pow_add]; ring
  exact_mod_cast (ext a b).trans (by rw [ext, b.add_comm]; exact Finset.sum_congr rfl fun i _ => by ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a208341.main := by
  intro n k h
  rw [T_eq n k h, T_eq n (n - k) (by omega), Nat.sub_sub_self h,
    show (n : ℤ) - 2 * k = (n - k : ℕ) - (k : ℤ) by push_cast [h]; ring, zpow_sub₀ two_ne_zero,
    zpow_natCast, zpow_natCast, ← mul_div_assoc, sym, mul_div_cancel_right₀ _ (by positivity)]
