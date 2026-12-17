import OMAStatements.S_mo_490214
import Mathlib.Tactic.Linarith

/- Credit: @bigdegenenergy. -/

open Polynomial
open OMA.S_mo_490214 (faulhaber expectedGcd)

namespace OMA.R_mo_490214_R3

/-- The infinite even-exponent family with smaller exponent two. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 →
    Associated (gcd (faulhaber 2) (faulhaber n)) (faulhaber 2)

/-- The remaining even-even pairs. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 < m → 2 < n → m ≠ n → m % 2 = 0 → n % 2 = 0 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 2)

/-- The odd-odd pairs. -/
def H3 : Prop :=
  ∀ m n : ℕ, 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

/-- The mixed-parity pairs, with a separate factor for the exceptional pair. -/
def H4 : Prop :=
  ∀ m n : ℕ, 1 < m → 1 < n → m % 2 ≠ n % 2 →
    Associated (gcd (faulhaber m) (faulhaber n))
      (if (m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9) then
        X * (X + 1) * (X ^ 2 + X - 1)
      else faulhaber 1)

section

private theorem bernoulli_odd_half (j : ℕ) (hj : Odd j) :
    (Polynomial.bernoulli j).eval (1 / 2) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub j (1 / 2)
  rw [show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num, hj.neg_one_pow, neg_one_mul] at h
  linarith

/-- Odd Bernoulli polynomials of degree at least three vanish at 0, 1 and 1/2.
After the shift, the corresponding linear factors are pairwise coprime. -/
private theorem cubic_dvd_even (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) :
    ((X - C (0 : ℚ)) * (X - C (-1)) * (X - C (-1 / 2))) ∣ faulhaber n := by
  have ho : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
  have h0 : (Polynomial.bernoulli (n + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd ho (by omega)]
  have h1 : (Polynomial.bernoulli (n + 1)).eval 1 = 0 := by
    rw [Polynomial.bernoulli_eval_one, bernoulli'_eq_zero_of_odd ho (by omega)]
  have hh := bernoulli_odd_half (n + 1) ho
  have d0 : X - C (0 : ℚ) ∣ faulhaber n := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    simp
  have d1 : X - C (-1 : ℚ) ∣ faulhaber n := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    rw [neg_add_cancel, h0, h1, sub_self, mul_zero]
  have dh : X - C (-1 / 2 : ℚ) ∣ faulhaber n := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    rw [show (-1 / 2 + 1 : ℚ) = 1 / 2 by norm_num, hh, h1, sub_self, mul_zero]
  have coprime (a b : ℚ) (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  have hc01 := coprime 0 (-1) (by norm_num)
  have hc0h := coprime 0 (-1 / 2) (by norm_num)
  have hc1h := coprime (-1) (-1 / 2) (by norm_num)
  exact (hc0h.mul_left hc1h).mul_dvd (hc01.mul_dvd d0 d1) dh

/-- The cubic exhausts the degree of the nonzero polynomial of exponent two. -/
private theorem cubic_associated_two :
    Associated ((X - C (0 : ℚ)) * (X - C (-1)) * (X - C (-1 / 2))) (faulhaber 2) := by
  have hval : (faulhaber 2).eval 1 = 1 := by
    have h := Polynomial.bernoulli_eval_one_add 3 1
    simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    change (3 : ℚ)⁻¹ * ((Polynomial.bernoulli 3).eval (1 + 1) -
      (Polynomial.bernoulli 3).eval 1) = 1
    rw [h]
    simp
  have hne : faulhaber 2 ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at hval
    exact zero_ne_one hval
  have hb : (Polynomial.bernoulli 3).natDegree ≤ 3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_bernoulli, if_neg (not_le_of_gt hi)]
  have hdeg : (faulhaber 2).natDegree ≤ 3 := by
    unfold faulhaber
    apply (natDegree_C_mul_le _ _).trans
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    change ((Polynomial.bernoulli 3).comp (X + 1)).natDegree ≤ 3
    rw [natDegree_comp, show (X + 1 : ℚ[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one]
    exact hb
  refine associated_of_dvd_of_natDegree_le (cubic_dvd_even 2 (by decide) (by decide)) hne ?_
  rw [((monic_X_sub_C (0 : ℚ)).mul (monic_X_sub_C (-1))).natDegree_mul
    (monic_X_sub_C (-1 / 2)), (monic_X_sub_C (0 : ℚ)).natDegree_mul (monic_X_sub_C (-1))]
  simpa only [natDegree_X_sub_C] using hdeg

theorem h1_proof : H1 := by
  intro n hn he
  have hd := cubic_associated_two.symm.dvd.trans (cubic_dvd_even n (by omega) he)
  exact (associated_gcd_left_iff.mpr hd).symm

end

/-- Split by parity; in the even-even case, commute the gcd if two is on the right. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_490214.main := by
  intro h1 h2 h3 h4 m n hm hn hne
  by_cases hme : m % 2 = 0 <;> by_cases hneven : n % 2 = 0
  · have hx : ¬ ((m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9)) := by omega
    have ho : ¬ (m % 2 = 1 ∧ n % 2 = 1) := by omega
    rw [expectedGcd, if_neg hx, if_neg ho, if_pos ⟨hme, hneven⟩]
    by_cases hm2 : m = 2
    · subst m
      exact h1 n (by omega) hneven
    by_cases hn2 : n = 2
    · subst n
      exact (gcd_comm' _ _).trans (h1 m (by omega) hme)
    exact h2 m n (by omega) (by omega) hne hme hneven
  · have hmix : m % 2 ≠ n % 2 := by omega
    have ho : ¬ (m % 2 = 1 ∧ n % 2 = 1) := by omega
    have he : ¬ (m % 2 = 0 ∧ n % 2 = 0) := by omega
    simpa only [expectedGcd, if_neg ho, if_neg he] using h4 m n hm hn hmix
  · have hmix : m % 2 ≠ n % 2 := by omega
    have ho : ¬ (m % 2 = 1 ∧ n % 2 = 1) := by omega
    have he : ¬ (m % 2 = 0 ∧ n % 2 = 0) := by omega
    simpa only [expectedGcd, if_neg ho, if_neg he] using h4 m n hm hn hmix
  · have hx : ¬ ((m = 9 ∧ n = 10) ∨ (m = 10 ∧ n = 9)) := by omega
    have hmo : m % 2 = 1 := by omega
    have hno : n % 2 = 1 := by omega
    have ho : m % 2 = 1 ∧ n % 2 = 1 := ⟨hmo, hno⟩
    simpa only [expectedGcd, if_neg hx, if_pos ho] using h3 m n hm hn hne hmo hno

end OMA.R_mo_490214_R3
