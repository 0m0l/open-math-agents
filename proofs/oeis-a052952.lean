import OMAStatements.S_oeis_a052952

/-! Proof of Wolfdieter Lang's complex Fibonacci floor conjecture.
The two terms in the numerator have moduli φ^m and exp(-πm)φ^(-m).
The triangle inequalities put the desired norm strictly between the two
real Binet bounds. One of those is a Fibonacci number, and their distance
is less than one. -/

namespace OMA.S_oeis_a052952

open Real

private lemma b (m : ℕ) (hm : 0 < m) :
    (goldenRatio^m-goldenRatio⁻¹^m)/√5 < ‖complexFib ((1+Complex.I)*(m:ℂ))‖ ∧
    ‖complexFib ((1+Complex.I)*(m:ℂ))‖ < (goldenRatio^m+goldenRatio⁻¹^m)/√5 := by
  let z : ℂ := (1+Complex.I)*(m:ℂ)
  let a := Complex.exp ((log goldenRatio:ℂ)*z)
  let b := Complex.exp (Complex.I*π*z)*Complex.exp (-(log goldenRatio:ℂ)*z)
  have x : ‖a‖=goldenRatio^m := by
    simp [a,z,Complex.norm_exp,Complex.mul_re,mul_comm (log goldenRatio),exp_nat_mul,
      exp_log goldenRatio_pos]
  have y : ‖b‖=exp (-π*m)*goldenRatio⁻¹^m := by
    rw [inv_pow]
    simp [b,z,Complex.norm_exp,Complex.mul_re, Complex.mul_im,
      mul_comm (log goldenRatio),exp_neg,exp_nat_mul,exp_log goldenRatio_pos]
  have s : ‖b‖ < goldenRatio⁻¹^m := by
    rw [y]
    exact mul_lt_of_lt_one_left (by positivity) (by simp [pi_pos, hm])
  change _ < ‖(a-b)/(2*(goldenRatio:ℂ)-1)‖ ∧ ‖(a-b)/(2*(goldenRatio:ℂ)-1)‖ < _
  rw [show (2*(goldenRatio:ℂ)-1)=(√5:ℝ) by push_cast; ring,norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  constructor <;> rw [div_lt_div_iff_of_pos_right (by positivity)] <;>
    linarith [norm_sub_norm_le a b, norm_sub_le a b]

end OMA.S_oeis_a052952

open OMA.S_oeis_a052952 Real

theorem OMA.solution : type_of% @OMA.S_oeis_a052952.main := by
  intro n
  obtain ⟨l,u⟩ := b (n+2) (by omega)
  push_cast at l u
  have w : (goldenRatio^(n+2)+goldenRatio⁻¹^(n+2))/√5 <
      (goldenRatio^(n+2)-goldenRatio⁻¹^(n+2))/√5 + 1 := by
    have t : 2 < √5 := lt_sqrt_of_sq_lt (by norm_num)
    rw [div_add_one (by positivity),div_lt_div_iff_of_pos_right (by positivity)]
    linarith [pow_le_one₀ (n:=n+2) (inv_pos.mpr goldenRatio_pos).le (inv_lt_one_of_one_lt₀ one_lt_goldenRatio).le]
  have f := coe_fib_eq (n+2)
  rw [show goldenConj = -goldenRatio⁻¹ by rw [inv_goldenRatio,neg_neg], neg_pow, neg_one_pow_eq_pow_mod_two, Nat.add_mod_right] at f
  rw [Int.floor_eq_iff]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h, pow_zero, pow_one, one_mul, neg_one_mul, sub_neg_eq_add] at f <;> push_cast [h] <;> constructor <;> linarith

