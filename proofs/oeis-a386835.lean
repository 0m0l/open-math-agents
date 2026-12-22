import OMAStatements.S_oeis_a386835
import Mathlib

/-!
An alternative to the factorial telescoping proof by @vivanpoddar.
We prove R. J. Mathar's three-term relation from https://oeis.org/A386835
by formal differentiation, then combine its shifts to get the stated relation.
-/

open PowerSeries OMA.S_oeis_a386835

noncomputable section
namespace OMA.GF386835

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a333093.lean#L424-L429 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-59653.R1.lean#L34-L43 (via LTS Wiki)
lemma diagonal (n d : ℕ) (c : ℤ) (Z : PowerSeries ℤ) (hz : (1 - C c * X) * Z = 1) :
    coeff n ((1 + X : PowerSeries ℤ)^(2*n+d) * Z^n) =
      ∑ k ∈ Finset.range (n+1), c^(n-k) * ((2*n+d).choose k : ℤ) *
        ((2*n-k-1).choose (n-k) : ℤ) := by
  rw [show (1 + X : PowerSeries ℤ)^(2*n+d) =
    (((1 + Polynomial.X)^(2*n+d) : Polynomial ℤ) : PowerSeries ℤ) by simp,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one ℤ n)
    rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
    have hp : (1 - C c * X)^(n+1) * Z^(n+1) = 1 := by rw [← mul_pow, hz, one_pow]
    have := Finset.mem_range.mp hk
    rw [← left_inv_eq_right_inv h hp, coeff_rescale, coeff_mk,
      Nat.choose_symm_add (a := n), show n+(n+1-k) = 2*(n+1)-k-1 by omega]
    ac_rfl


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a162548.lean#L100-L107 (via LTS Wiki)
/-- Euler coefficient cancellation, applied to A^(a+1) Z^b R with B Z = 1. -/
lemma euler (a b : ℕ) (A B Z c R : PowerSeries ℤ)
    (ha : derivative ℤ A = 1) (hb : derivative ℤ B = -c) (hz : B * Z = 1) :
    coeff (b+1) (A^a * Z^(b+1) *
      (X * (((a+1 : PowerSeries ℤ) * B + c * (b : PowerSeries ℤ) * A) * R + A * B * derivative ℤ R)
       - (b+1 : PowerSeries ℤ) * A * B * R)) = 0 := by
  have dz : derivative ℤ Z = c * Z^2 := by
    have h := congrArg (derivative ℤ) hz
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hb, derivative_one] at h
    linear_combination Z * h - derivative ℤ Z * hz
  have dp (k : ℕ) : derivative ℤ (Z^k) = k * c * Z^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dz, ih, Nat.cast_succ]
      ring
  let f := A^(a+1) * Z^b * R
  have h : coeff (b+1) (X * derivative ℤ f - C (↑(b+1 : ℕ) : ℤ) * f) = 0 := by
    rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring
  rw [← h]
  congr 1
  dsimp only [f]
  rw [Derivation.leibniz, Derivation.leibniz, dp, Derivation.leibniz_pow, ha,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination A^a * Z^b *
    (X * (((a : PowerSeries ℤ)+1) * R + A * derivative ℤ R) - ((b : PowerSeries ℤ)+1) * A * R) * hz

/-- Shift every lag to one coefficient of the same series. -/
lemma shift (d r n j : ℕ) (A B Z : PowerSeries ℤ) (hz : B * Z = 1)
    (hj : j ≤ r) (hr : r ≤ n) :
    coeff n (A^(2*(n-r)+d) * Z^n * (X^j * A^(2*(r-j)) * B^j)) =
      coeff (n-j) (A^(2*(n-j)+d) * Z^(n-j)) := by
  have h : Z^n * B^j = Z^(n-j) := by
    calc
      _ = Z^(n-j) * (B * Z)^j := by
        rw [mul_pow, show Z^n = Z^(n-j) * Z^j by
          rw [← pow_add, Nat.sub_add_cancel (hj.trans hr)]]
        ring
      _ = _ := by simp [hz]
  rw [show A^(2*(n-r)+d) * Z^n * (X^j * A^(2*(r-j)) * B^j) =
    X^j * (A^(2*(n-r)+d + 2*(r-j)) * (Z^n * B^j)) by rw [pow_add]; ring,
    h, show 2*(n-r)+d+2*(r-j)=2*(n-j)+d by omega, coeff_X_pow_mul', if_pos (hj.trans hr)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a177111.lean#L183-L185 (via LTS Wiki)
set_option maxHeartbeats 1200000 in
/-- Mathar's shorter recurrence holds starting at n = 2. -/
theorem three (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℤ)*((n : ℤ)-1)*(3*(n : ℤ)-4)) * a n
      + (-((n : ℤ)-1)*((n : ℤ)-2)*(21*(n : ℤ)-4)) * a (n-1)
      + (-4*(n : ℤ)*(3*(n : ℤ)-1)*(2*(n : ℤ)-1)) * a (n-2) = 0 := by
  let A : PowerSeries ℤ := 1 + X
  let B : PowerSeries ℤ := 1 - C (1 : ℤ) * X
  let Z := rescale (1 : ℤ) (invOneSubPow ℤ 1).val
  have hz : B * Z = 1 := by
    have h := congrArg (rescale (1 : ℤ)) (invOneSubPow ℤ 1).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow, pow_one, map_mul, map_sub, map_one, rescale_X] at h
    exact h
  let P := A^(2*(n-2)+2) * Z^n
  let T (j : ℕ) := (X : PowerSeries ℤ)^j * A^(2*(2-j)) * B^j
  have term (j : ℕ) (hj : j ≤ 2) (q : ℤ) :
      coeff n (P * (C q * T j)) = q * a (n-j) := by
    rw [mul_left_comm, coeff_C_mul]
    dsimp only [P, T]
    rw [shift 2 2 n j A B Z hz hj hn]
    have h := diagonal (n-j) 2 1 Z hz
    simpa [A, a] using congrArg (q * ·) h
  let R : PowerSeries ℤ := C (-((n : ℤ)-1)*(3*(n : ℤ)-4))
    + C (-12*(n : ℤ)) * X
    + C (27*(n : ℤ)^2-27*(n : ℤ)+4) * X^2
  have hb : derivative ℤ B = - C (1 : ℤ) := by
    dsimp only [B]
    rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
    simp
  have he := euler (2*(n-2)+2) (n-1) A B Z (C 1) R (by simp [A]) hb hz
  have h1 : 1 ≤ n := by omega
  rw [Nat.sub_add_cancel h1] at he
  have cert :
      X * (((↑(2*(n-2)+2 : ℕ)+1 : PowerSeries ℤ) * B + C (1 : ℤ) * ((n-1 : ℕ) : PowerSeries ℤ) * A) * R
        + A * B * derivative ℤ R) - (↑(n-1 : ℕ)+1 : PowerSeries ℤ) * A * B * R =
        C (((n : ℤ)*((n : ℤ)-1)*(3*(n : ℤ)-4))) * T 0
        + C ((-((n : ℤ)-1)*((n : ℤ)-2)*(21*(n : ℤ)-4))) * T 1
        + C ((-4*(n : ℤ)*(3*(n : ℤ)-1)*(2*(n : ℤ)-1))) * T 2 := by
    have dr : derivative ℤ R = C (-12*(n : ℤ)) + 2 * C (27*(n : ℤ)^2-27*(n : ℤ)+4) * X := by
      dsimp only [R]
      rw [map_add, map_add, derivative_C, Derivation.leibniz, Derivation.leibniz,
        derivative_C, derivative_C, derivative_X, Derivation.leibniz_pow, derivative_X]
      simp only [smul_eq_mul, nsmul_eq_mul]
      norm_num
      ring
    rw [dr]
    norm_num [A, B, R, T, Nat.cast_sub hn, Nat.cast_sub h1]
    ring
  rw [cert, mul_add P, mul_add P, map_add, map_add, term 0 (by decide),
    term 1 (by decide), term 2 (by decide), Nat.sub_zero] at he
  exact he

end OMA.GF386835

open OMA.GF386835

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386835.main := by
  intro n hn
  have h₀ := three n (by omega)
  have h₁ := three (n-1) (by omega)
  have h₂ := three (n-2) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.sub_sub] at h₁ h₂
  apply mul_left_cancel₀ (show ((n : ℤ)-1)*(3*n-4)*(((n : ℤ)-2)*(3*n-7)) ≠ 0 by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    all_goals omega)
  rw [mul_zero]
  linear_combination ((n-2 : ℤ)*(3*n-7)) * h₀
    + (4*(15*(n : ℤ)^2-50*n+36)) * h₁ - (8*(n-1 : ℤ)*(3*n-4)) * h₂
