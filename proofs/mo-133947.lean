import OMAStatements.S_mo_133947
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

namespace CurveProof

open Polynomial

variable {K : Type} [Field K] {p : ℕ} [CharP K p]

private lemma deriv_pow_zero (f : K[X]) (p : ℕ) [CharP K p] :
    derivative (f ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul]

private lemma deriv_of_rat_pow (f : K[X]) (z : RatFunc K)
    (h : algebraMap K[X] (RatFunc K) f = z ^ p) : derivative f = 0 := by
  have he : f * z.denom ^ p = z.num ^ p := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_pow, map_pow, h, ← mul_pow,
      ← (div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom]
  have hd := congrArg derivative he
  rw [derivative_mul, deriv_pow_zero, deriv_pow_zero, mul_zero, add_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_right (pow_ne_zero _ z.denom_ne_zero)

private lemma vanishing (hp : 2 < p) (x y : RatFunc K)
    (h : y ^ p = x - RatFunc.X * x ^ p) : x = 0 := by
  let a := x.num
  let b := x.denom
  let i := algebraMap K[X] (RatFunc K)
  have hb : b ≠ 0 := x.denom_ne_zero
  have ha : i a = x * i b :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero hb)).mp x.num_div_denom
  have hd : derivative (a * b ^ (p - 1) - X * a ^ p) = 0 := by
    apply deriv_of_rat_pow (p := p) _ (y * i b)
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, ha,
      mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), mul_pow, mul_pow, h]
    ring
  rw [map_sub, derivative_mul (f := X), derivative_X, deriv_pow_zero, mul_zero,
    add_zero, one_mul, sub_eq_zero] at hd
  have hdvd : b ∣ a ^ p := by
    rw [← hd, derivative_mul, derivative_pow]
    exact dvd_add
      (dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _)
      (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _) _) _)
  have hu : IsUnit b := x.isCoprime_num_denom.symm.pow_right.isUnit_of_dvd hdvd
  by_contra hx
  have hn : a ≠ 0 := RatFunc.num_ne_zero hx
  have hlt := degree_derivative_lt (mul_ne_zero hn (pow_ne_zero (p - 1) hb))
  rw [hd, degree_mul, degree_eq_zero_of_isUnit (hu.pow (p - 1)), add_zero] at hlt
  exact (not_lt_of_ge (degree_le_of_dvd (dvd_pow_self a (by omega : p ≠ 0))
    (pow_ne_zero _ hn))) hlt

end CurveProof

theorem OMA.solution : type_of% @OMA.S_mo_133947.main := by
  intro K _ p _ _ hp
  constructor
  · intro x y h
    have hx := CurveProof.vanishing hp x y h
    refine ⟨hx, ?_⟩
    rw [hx, zero_pow (by omega : p ≠ 0), mul_zero, sub_zero] at h
    exact eq_zero_of_pow_eq_zero h
  · intro L _ _ α hα
    letI : CharP L p :=
      charP_of_injective_algebraMap (algebraMap (RatFunc K) L).injective p
    refine ⟨{
      toFun := fun u => ⟨(u ^ p, u - α * u ^ p), ?_⟩
      invFun := fun q => q.val.2 + α * q.val.1
      left_inv := ?_
      right_inv := ?_
    }⟩
    · change (u - α * u ^ p) ^ p = _
      rw [sub_pow_char, mul_pow, hα]
    · intro u
      exact sub_add_cancel u (α * u ^ p)
    · rintro ⟨⟨x, y⟩, h⟩
      change y ^ p = x - algebraMap (RatFunc K) L RatFunc.X * x ^ p at h
      have he : (y + α * x) ^ p = x := by
        rw [add_pow_char, mul_pow, hα, h, sub_add_cancel]
      apply Subtype.ext
      change ((y + α * x) ^ p, y + α * x - α * (y + α * x) ^ p) = (x, y)
      rw [he, add_sub_cancel_right]
