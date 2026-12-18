import OMAStatements.S_oeis_a181147
import Mathlib

-- The rational-certificate strategy and the polynomial recurrence and moment
-- lemmas are adapted from Claude's proofs for A336981 and A336982.
namespace OMA.R_oeis_a181147_R1

open OMA.S_oeis_a181147

section
open Polynomial
-- Coefficients of powers of f = X^2 + bX + c: a toolkit.

lemma coeff_quad_mul (b c : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((X ^ 2 + C b * X + C c) * G).coeff (m + 2) =
      G.coeff m + b * G.coeff (m + 1) + c * G.coeff (m + 2) := by
  rw [add_mul, add_mul, coeff_add, coeff_add, coeff_X_pow_mul, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_X_mul]

lemma coeff_lin_mul (b : ℤ) (G : ℤ[X]) (m : ℕ) :
    ((C 2 * X ^ 2 + C b * X) * G).coeff (m + 2) = 2 * G.coeff m + b * G.coeff (m + 1) := by
  rw [add_mul, coeff_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul,
    coeff_X_mul]

lemma coeff_X_mul_derivative (G : ℤ[X]) (m : ℕ) :
    (X * derivative G).coeff m = m * G.coeff m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma deriv_quad (b c : ℤ) :
    derivative (X ^ 2 + C b * X + C c : ℤ[X]) = C 2 * X + C b := by
  rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X,
    derivative_C]
  norm_num

/-- f^(n+1) = f * f^n, read off at the coefficient of X^(m+2). -/
lemma coeff_up (b c : ℤ) (n m : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m +
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 1) +
        c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (m + 2) := by
  rw [pow_succ', coeff_quad_mul]

/-- The two neighbours of the central coefficient: [x^n] f^(n+1) = c [x^(n+2)] f^(n+1). -/
lemma coeff_sym1 (b c : ℤ) (n : ℕ) :
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2) := by
  have key : (X ^ 2 + C b * X + C c : ℤ[X]) *
      (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) =
      C ((n + 1 : ℕ) : ℤ) *
        ((C 2 * X ^ 2 + C b * X) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    ring
  have h := congrArg (fun p => p.coeff (n + 2)) key
  simp only [coeff_quad_mul, coeff_C_mul, coeff_lin_mul, coeff_X_mul_derivative] at h
  push_cast at h
  have h2 : ((n : ℤ) + 2) * (((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n -
      c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 2)) = 0 := by
    linear_combination (-1 : ℤ) * h
  have hn : ((n : ℤ) + 2) ≠ 0 := by positivity
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hn
  · linarith

/-- (n+1) d f^n = f' (f^(n+1))' - 4 (n+1) f^(n+1) with d = b^2 - 4c, coefficientwise. -/
lemma coeff_down (b c : ℤ) (n m : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff m =
      (2 * (m : ℤ) - 4 * ((n : ℤ) + 1)) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff m +
        b * ((m : ℤ) + 1) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (m + 1) := by
  have key : C (((n : ℤ) + 1) * (b ^ 2 - 4 * c)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ n =
      C 2 * (X * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1))) +
        C b * derivative ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)) -
        C (4 * ((n : ℤ) + 1)) * (X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1) := by
    rw [derivative_pow, deriv_quad, Nat.add_sub_cancel, pow_succ]
    simp only [map_mul, map_sub, map_pow, map_add, map_one, map_ofNat, map_natCast, Nat.cast_add,
      Nat.cast_one]
    ring
  have h := congrArg (fun p => p.coeff m) key
  simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_X_mul_derivative, coeff_derivative] at h
  linear_combination h

lemma T_zero (b c : ℤ) : ((X ^ 2 + C b * X + C c : ℤ[X]) ^ 0).coeff 0 = 1 := by
  simp

lemma T_one (b c : ℤ) : ((X ^ 2 + C b * X + C c : ℤ[X]) ^ 1).coeff 1 = b := by
  show ((X ^ 2 + C b * X + C c : ℤ[X]) ^ 1).coeff 1 = b
  rw [pow_one, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]
  norm_num

/-- 2 c [x^(n+1)] f^n = T_(n+1) - b T_n. -/
lemma T_half_up (b c : ℤ) (n : ℕ) :
    2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff (n + 1) = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) - b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n := by
  cases n with
  | zero =>
    rw [T_one, T_zero]
    simp [coeff_one]
  | succ k =>
    have hU := coeff_up b c (k + 1) k
    have hS := coeff_sym1 b c k
    show 2 * c * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 2) =
      ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1 + 1)).coeff (k + 2) -
        b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (k + 1)).coeff (k + 1)
    linear_combination (-1 : ℤ) * hU - hS

/-- 2 [x^n] f^(n+1) = T_(n+2) - b T_(n+1). -/
lemma T_half_low (b c : ℤ) (n : ℕ) :
    2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 2)).coeff (n + 2) - b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) := by
  have hU := coeff_up b c (n + 1) n
  have hS := coeff_sym1 b c n
  show 2 * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff n =
    ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1 + 1)).coeff (n + 2) -
      b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1)
  linear_combination (-1 : ℤ) * hU + hS

/-- The three-term recurrence (n+1) d T_n = (2n+3) b T_(n+1) - (n+2) T_(n+2). -/
lemma T_rec3 (b c : ℤ) (n : ℕ) :
    ((n : ℤ) + 1) * (b ^ 2 - 4 * c) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n =
      (2 * (n : ℤ) + 3) * b * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) - ((n : ℤ) + 2) * ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 2)).coeff (n + 2) := by
  have hD := coeff_down b c n n
  have hL := T_half_low b c n
  have e0 : ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n := rfl
  have e1 : ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) = ((X ^ 2 + C b * X + C c : ℤ[X]) ^ (n + 1)).coeff (n + 1) := rfl
  linear_combination hD - ((n : ℤ) + 2) * hL

end

section
open Polynomial

lemma coeff_pair (j m : ℕ) (hm : m ≤ j) :
    ((X ^ 2 + 1 : ℤ[X]) ^ j).coeff (2 * m) = (j.choose m : ℤ) := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single m]
  · simp [← pow_mul, Nat.mul_comm]
  · intro l hl hne
    have hh : 2 * m ≠ 2 * l := by omega
    simp [← pow_mul, coeff_X_pow, hh, Ne.symm hh]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

lemma coeff_pair_odd (j m : ℕ) (hm : ¬ Even m) :
    ((X ^ 2 + 1 : ℤ[X]) ^ j).coeff m = 0 := by
  rw [add_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro l _
  have hh : m ≠ 2 * l := by intro h; exact hm ⟨l, by omega⟩
  simp [← pow_mul, coeff_X_pow, hh, Ne.symm hh]

lemma trinomial_coeff (n : ℕ) :
    ((X ^ 2 + C 1 * X + C 1 : ℤ[X]) ^ n).coeff n = (T n : ℤ) := by
  classical
  rw [show (X ^ 2 + C 1 * X + C 1 : ℤ[X]) = (X ^ 2 + 1) + X by simp; ring]
  rw [add_pow, finsetSum_coeff]
  unfold T
  push_cast
  rw [← Finset.sum_subset (show (Finset.range (n / 2 + 1)).image (fun j => 2 * j) ⊆
    Finset.range (n + 1) from by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_image (by intro i _ j _ h; change 2*i = 2*j at h; omega)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
    simp only [← C_eq_natCast, coeff_mul_C, coeff_mul_X_pow', if_pos (Nat.sub_le n _), Nat.sub_sub_self hj']
    rw [coeff_pair (2 * j) j (by omega : j ≤ 2 * j), mul_comm]
  · intro j hj hn
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have ho : ¬ Even j := by
      rintro ⟨k, hk⟩
      exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by omega⟩)
    simp only [← C_eq_natCast, coeff_mul_C, coeff_mul_X_pow', if_pos (Nat.sub_le n _), Nat.sub_sub_self hj',
      coeff_pair_odd j j ho, zero_mul]

lemma tri_rec (n : ℕ) :
    ((n : ℤ) + 2) * T (n + 2) = (2 * (n : ℤ) + 3) * T (n + 1) + 3 * ((n : ℤ) + 1) * T n := by
  have h := T_rec3 1 1 n
  rw [trinomial_coeff, trinomial_coeff, trinomial_coeff] at h
  norm_num at h
  linarith

lemma tr_zero : T 0 = 1 := by norm_num [T]
lemma tr_one : T 1 = 1 := by norm_num [T]

end

open MvPowerSeries
section
variable (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
variable (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)

include hix
lemma idx_zero (m k : ℕ) : ix m k 0 = m := by simp [hix]

lemma idx_one (m k : ℕ) : ix m k 1 = k := by simp [hix]

lemma idx_eta (d : Fin 2 →₀ ℕ) : ix (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact idx_zero ix hix _ _
  · exact idx_one ix hix _ _

lemma idx_succ_left (m k : ℕ) : ix (m + 1) k = Finsupp.single 0 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma idx_succ_right (m k : ℕ) : ix m (k + 1) = Finsupp.single 1 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma coeff_u_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix (m + 1) k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (ix m k) f := by
  rw [X_def, idx_succ_left ix hix, coeff_add_monomial_mul, one_mul]

lemma coeff_v_mul_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix m (k + 1)) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = coeff (ix m k) f := by
  rw [X_def, idx_succ_right ix hix, coeff_add_monomial_mul, one_mul]

lemma coeff_u_mul_zero (k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix 0 k) ((X 0 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 0
  simp [hix] at h0

lemma coeff_v_mul_zero (m : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix m 0) ((X 1 : MvPowerSeries (Fin 2) ℤ) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 1
  simp [hix] at h0

omit hix
lemma coeff_X_mul_pderiv (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((X i : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ i f) = (d i : ℤ) * coeff d f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, one_mul]
    have h1 : 1 ≤ d i := by simpa using h i
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le h
    rw [e]
    have e2 : (((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℤ) + 1 = (d i : ℤ) := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [e2]
    ring
  · have h1 : d i = 0 := by
      by_contra hne
      apply h
      intro j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h1]
    simp

variable (Db Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ))
variable (hDb : Db = -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1))
variable (hDa : Da = (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 -
  (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0)

include hDb in
lemma Db_u : Db (X 0) = 0 := by
  rw [hDb]
  change -((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 (X 0)) = 0
  rw [pderiv_X_of_ne (by decide), mul_zero, neg_zero]
include hDb in
lemma Db_v : Db (X 1) = -X 1 := by
  rw [hDb]
  change -((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 (X 1)) = -X 1
  rw [pderiv_X_self, mul_one]
include hDa in
lemma Da_u : Da (X 0) = -X 0 := by
  rw [hDa]
  change (X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 (X 0) - X 0 * pderiv ℤ 0 (X 0) = -X 0
  rw [pderiv_X_of_ne (by decide), pderiv_X_self, mul_zero, mul_one, zero_sub]
include hDa in
lemma Da_v : Da (X 1) = X 1 := by
  rw [hDa]
  change (X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 (X 1) - X 0 * pderiv ℤ 0 (X 1) = X 1
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero]
include hix hDb in
lemma coeff_Db (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix m k) (Db f) = -(k : ℤ) * coeff (ix m k) f := by
  rw [hDb]
  change coeff (ix m k) (-((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f)) = _
  rw [map_neg, coeff_X_mul_pderiv, idx_one ix hix]
  ring
include hix hDa in
lemma coeff_Da (m k : ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff (ix m k) (Da f) = ((k : ℤ) - m) * coeff (ix m k) f := by
  rw [hDa]
  change coeff (ix m k) ((X 1 : MvPowerSeries (Fin 2) ℤ) * pderiv ℤ 1 f - X 0 * pderiv ℤ 0 f) = _
  rw [map_sub, coeff_X_mul_pderiv, coeff_X_mul_pderiv, idx_one ix hix, idx_zero ix hix]
  ring
end
lemma coeff_ofNat_mul (d : Fin 2 →₀ ℕ) (n : ℕ) [n.AtLeastTwo] (F : MvPowerSeries (Fin 2) ℤ) :
    coeff d ((OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) * F) = (OfNat.ofNat n : ℤ) * coeff d F := by
  have e : (OfNat.ofNat n : MvPowerSeries (Fin 2) ℤ) = C (OfNat.ofNat n : ℤ) := (map_ofNat C n).symm
  rw [e, coeff_C_mul]


lemma coeff_num2 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (2 * f) = 2 * coeff d f := coeff_ofNat_mul d 2 f

lemma coeff_num3 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (3 * f) = 3 * coeff d f := coeff_ofNat_mul d 3 f

lemma coeff_num4 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (4 * f) = 4 * coeff d f := coeff_ofNat_mul d 4 f

lemma coeff_num6 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (6 * f) = 6 * coeff d f := coeff_ofNat_mul d 6 f

lemma coeff_num9 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (9 * f) = 9 * coeff d f := coeff_ofNat_mul d 9 f

lemma coeff_num11 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (11 * f) = 11 * coeff d f := coeff_ofNat_mul d 11 f

lemma coeff_num44 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (44 * f) = 44 * coeff d f := coeff_ofNat_mul d 44 f

lemma coeff_num210 (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) ℤ) :
    coeff d (210 * f) = 210 * coeff d f := coeff_ofNat_mul d 210 f


lemma alt_succ (w : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), w k * (-1) ^ (n + 1 - 1 - k) =
      w n - ∑ k ∈ Finset.range n, w k * (-1) ^ (n - 1 - k) := by
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [show (∑ k ∈ Finset.range n, w k * (-1) ^ (n - k)) =
      ∑ k ∈ Finset.range n, -(w k * (-1) ^ (n - 1 - k)) by
        apply Finset.sum_congr rfl
        intro k hk
        have := Finset.mem_range.mp hk
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
        ring]
  rw [Finset.sum_neg_distrib]
  ring

lemma a_recurrence (n : ℕ) :
    (2 * (n : ℚ) + 1) * (4 * a (n + 1)) =
      -(n : ℚ) * (2 * a n) + (105 * (n : ℚ) + 44) * (Nat.centralBinom n : ℚ) * T n := by
  let w (k : ℕ) : ℚ := ((105*k+44)*((2*k).choose k)^2*T k : ℕ)
  let S (l : ℕ) : ℚ := ∑ k ∈ Finset.range l, w k * (-1) ^ (l - 1 - k)
  have hd (l : ℕ) : a l = S l / (2 * (l : ℚ) * (Nat.centralBinom l : ℚ)) := rfl
  have hw : w n = (105 * (n : ℚ) + 44) * (Nat.centralBinom n : ℚ)^2 * T n := by
    dsimp [w]; push_cast; rfl
  have hs : S (n+1) = w n - S n := alt_succ w n
  have hC : (Nat.centralBinom n : ℚ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero n
  have hc : ((n : ℚ) + 1) * (Nat.centralBinom (n+1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hdn : 2 * ((n+1 : ℕ) : ℚ) * (Nat.centralBinom (n+1) : ℚ) ≠ 0 := by
    have := Nat.centralBinom_pos (n+1)
    positivity
  have hnext : a (n+1) * (4 * (2 * (n : ℚ)+1) * (Nat.centralBinom n : ℚ)) = S (n+1) := by
    rw [show 4*(2*(n : ℚ)+1)*(Nat.centralBinom n : ℚ) =
      2 * ((n+1 : ℕ) : ℚ) * (Nat.centralBinom (n+1) : ℚ) by push_cast; linear_combination -2 * hc]
    rw [hd, div_mul_cancel₀ _ hdn]
  have hprev : a n * (2 * (n : ℚ) * (Nat.centralBinom n : ℚ)) = S n := by
    by_cases h : n = 0
    · subst n; simp [S]
    · have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast h
      rw [hd, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hpos) hC)]
  apply mul_left_cancel₀ hC
  linear_combination hnext + hprev + hs + hw

lemma trinomial_pos (n : ℕ) : 0 < T n := by
  unfold T
  have h : n.choose (2 * 0) * (2 * 0).choose 0 ≤
      ∑ j ∈ Finset.range (n / 2 + 1), n.choose (2 * j) * (2 * j).choose j :=
    Finset.single_le_sum (f := fun j => n.choose (2*j)*(2*j).choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  exact Nat.succ_le_iff.mp (by simpa using h)

lemma trinomial_mono : Monotone T := by
  intro i j hij
  unfold T
  calc
    _ ≤ ∑ l ∈ Finset.range (i / 2 + 1), j.choose (2 * l) * (2 * l).choose l := by
      apply Finset.sum_le_sum
      intro l _
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hij)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

lemma alt_pos_of_strict (w : ℕ → ℚ) (hw : StrictMono w) (h0 : 0 < w 0) (n : ℕ) :
    0 < (∑ k ∈ Finset.range (n+1), w k * (-1)^(n+1-1-k)) ∧
      (∑ k ∈ Finset.range (n+1), w k * (-1)^(n+1-1-k)) ≤ w n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [alt_succ]
    have ht := hw (Nat.lt_succ_self n)
    constructor <;> linarith [ih.1, ih.2]

lemma a_positive (n : ℕ) : 0 < a (n+1) := by
  let w (k : ℕ) : ℚ := ((105*k+44)*((2*k).choose k)^2*T k : ℕ)
  have hw : StrictMono w := by
    apply strictMono_nat_of_lt_succ
    intro i
    have cbp := Nat.centralBinom_pos i
    have cbs : Nat.centralBinom i ≤ Nat.centralBinom (i+1) := by
      have hh := Nat.succ_mul_centralBinom_succ i
      apply Nat.le_of_mul_le_mul_left (c := i+1) _ (by omega)
      rw [hh]
      exact Nat.mul_le_mul_right _ (by omega)
    have tp := trinomial_pos i
    have tm := trinomial_mono (Nat.le_succ i)
    have hm : Nat.centralBinom i ^ 2 * T i ≤ Nat.centralBinom (i+1)^2 * T (i+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left cbs 2) tm
    have hc : (105*i+44) < (105*(i+1)+44) := by omega
    have hp : 0 < Nat.centralBinom i ^ 2 * T i := Nat.mul_pos (Nat.pow_pos cbp) tp
    have hi := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc hp)
      (Nat.mul_le_mul_left (105*(i+1)+44) hm)
    have hh : (105*i+44)*((2*i).choose i)^2*T i < (105*(i+1)+44)*((2*(i+1)).choose (i+1))^2*T (i+1) := by
      simpa only [Nat.centralBinom, Nat.mul_assoc] using hi
    dsimp [w]
    exact_mod_cast hh
  have h0 : 0 < w 0 := by norm_num [w, tr_zero]
  unfold a
  exact div_pos (alt_pos_of_strict w hw h0 n).1 (by
    have h := Nat.centralBinom_pos (n+1)
    change 0 < 2 * ((n+1 : ℕ) : ℚ) * (Nat.centralBinom (n+1) : ℚ)
    positivity)


section
variable (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
variable (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
variable (Db Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ))
variable (hDb : Db = -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1))
variable (hDa : Da = (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 -
  (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0)
variable (xi : MvPowerSeries (Fin 2) ℤ)
variable (hxi : ∀ m k, coeff (ix m k) xi =
  if k ≤ m then (T k : ℤ) * (Nat.centralBinom (m - k) : ℤ) else 0)

include hix hDb hxi in
lemma pde_b : Db ((1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * xi) =
    ((X 0 * X 1) + 3 * (X 0 * X 1)^2) * xi := by
  have e1 : (1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * xi =
      xi - 2 * (X 0 * (X 1 * xi)) - 3 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  have e2 : ((X 0 * X 1) + 3 * (X 0 * X 1)^2) * xi =
      X 0 * (X 1 * xi) + 3 * (X 0 * (X 1 * (X 0 * (X 1 * xi)))) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta ix hix d, coeff_Db ix hix Db hDb]
  simp only [map_sub, map_add, coeff_num2, coeff_num3, coeff_num4]
  generalize d 0 = m
  generalize d 1 = k
  rcases k with _ | _ | k
  · cases m <;> simp [coeff_u_mul_succ ix hix, coeff_u_mul_zero ix hix, coeff_v_mul_zero ix hix]
  · rcases m with _ | m
    · simp [coeff_u_mul_zero ix hix, hxi]
    · simp only [coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix, coeff_v_mul_zero ix hix,
        hxi, tr_zero, tr_one, Nat.succ_le_succ_iff, Nat.zero_le, Nat.sub_zero, Nat.add_sub_add_right, if_true, Nat.cast_one, one_mul,
        mul_zero, add_zero, sub_zero]
      norm_num [tr_one]
      <;> ring
  · rcases m with _ | _ | m
    · simp [coeff_u_mul_zero ix hix, hxi]
    · simp [coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix, coeff_u_mul_zero ix hix, hxi]
    · simp only [coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix, hxi]
      have hr := tri_rec k
      by_cases hkm : k ≤ m
      · have e3 : m + 1 + 1 - (k + 1 + 1) = m - k := by omega
        have e4 : m + 1 - (k + 1) = m - k := by omega
        rw [if_pos (by omega), if_pos (by omega), if_pos hkm, e3, e4]
        push_cast
        linear_combination -(Nat.centralBinom (m - k) : ℤ) * hr
      · rw [if_neg (by omega), if_neg (by omega), if_neg hkm]
        ring

lemma cb_rec (j : ℕ) : ((j : ℤ) + 1) * (Nat.centralBinom (j + 1) : ℤ) =
    2 * (2 * (j : ℤ) + 1) * (Nat.centralBinom j : ℤ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ j

include hix hDa hxi in
lemma pde_a : Da ((1 - 4 * X 0) * xi) = (2 * X 0) * xi := by
  have e1 : (1 - 4 * X 0) * xi = xi - 4 * (X 0 * xi) := by ring
  have e2 : (2 * X 0) * xi = 2 * (X 0 * xi) := by ring
  rw [e1, e2]
  ext d
  rw [← idx_eta ix hix d, coeff_Da ix hix Da hDa]
  simp only [map_sub, coeff_num2, coeff_num4]
  generalize d 0 = m
  generalize d 1 = k
  cases m with
  | zero =>
    simp only [coeff_u_mul_zero ix hix, hxi]
    cases k <;> simp
  | succ m =>
    rw [coeff_u_mul_succ ix hix, hxi, hxi]
    by_cases h : k ≤ m
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [if_pos (by omega), if_pos (by omega), show k + j + 1 - k = j + 1 by omega,
        show k + j - k = j by omega]
      push_cast
      linear_combination -(T k : ℤ) * cb_rec j
    · by_cases h' : k = m + 1
      · subst k
        rw [if_pos (by omega), if_neg (by omega)]
        simp
      · rw [if_neg (by omega), if_neg h]
        ring

include hix hDb hxi in
lemma ibp_b (H : MvPowerSeries (Fin 2) ℤ) (n m : ℕ) :
    coeff (ix m (n + 1)) (((1 - X 0 * X 1) * H +
      (1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * (C (n : ℤ) * H + Db H)) * xi) = 0 := by
  have key : ((1 - X 0 * X 1) * H +
      (1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * (C (n : ℤ) * H + Db H)) * xi =
      C ((n : ℤ) + 1) * (H * ((1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * xi)) +
        Db (H * ((1 - 2 * (X 0 * X 1) - 3 * (X 0 * X 1)^2) * xi)) := by
    rw [Derivation.leibniz, pde_b ix hix Db hDb xi hxi, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Db ix hix Db hDb, coeff_C_mul]
  push_cast
  ring

include hix hDa hxi in
lemma ibp_a (G : MvPowerSeries (Fin 2) ℤ) (n k : ℕ) :
    coeff (ix (k + n + 1) k) (((1 - 2 * X 0) * G +
      (1 - 4 * X 0) * (Da G + C (n : ℤ) * G)) * xi) = 0 := by
  have key : ((1 - 2 * X 0) * G + (1 - 4 * X 0) * (Da G + C (n : ℤ) * G)) * xi =
      C ((n : ℤ) + 1) * (G * ((1 - 4 * X 0) * xi)) + Da (G * ((1 - 4 * X 0) * xi)) := by
    rw [Derivation.leibniz, pde_a ix hix Da hDa xi hxi, map_add, map_one]
    simp only [smul_eq_mul]
    ring
  rw [key, map_add, coeff_Da ix hix Da hDa, coeff_C_mul]
  push_cast
  ring
end


section
variable {R : Type*} [CommRing R]

lemma derivative_inverse {Base : Type*} [CommSemiring Base] [Algebra Base R] (D : Derivation Base R R) (p z : R) (h : p * z = 1) :
    D z = -(D p) * z^2 := by
  have hh := congrArg D h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hh
  simp only [smul_eq_mul] at hh
  linear_combination z*hh - (D z)*h

lemma unit_cancel (p z x y : R) (h : p*z=1) (he : p*x=p*y) : x=y := by
  linear_combination z*he-(x-y)*h

end


section
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 1500000 in
lemma alg_e0 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    -6 * ik ^ 2 * r * (-3 * r ^ 2 - 2 * r + 1) - 6 * ik * (1 - r) = ik * (18 * r ^ 2 - 6) := by
  apply unit_cancel (1+r) _ _ _ hk
  apply unit_cancel (1+r) _ _ _ hk
  linear_combination (6 * ik * r * (r + 1) ^ 2 * (3 * r - 1)) * hk

set_option maxHeartbeats 1500000 in
lemma alg_c0 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    ik * (18 * r ^ 2 - 6) * (r * u + 4) + 12 * ik * (-3 * r ^ 2 - 2 * r + 1) = ik * (18 * r ^ 3 * u + 36 * r ^ 2 - 6 * r * u - 24 * r - 12) := by
  ring

set_option maxHeartbeats 1500000 in
lemma alg_e1 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    ip * (1 - r) * (5 * r + 10) + v * (ip * (1 - 2 * u) * (5 * r + 10) + (1 - 4 * u) * (5 * ip ^ 2 * r * v + 10 * ip ^ 2 * v)) + (-3 * r ^ 2 - 2 * r + 1) * (5 * ip ^ 2 * r ^ 2 - 5 * ip ^ 2 * r * v + 10 * ip ^ 2 * r - 10 * ip ^ 2 * v - 5 * ip * r) = ip * (-10 * r - 10) * (3 * r - 1) := by
  apply unit_cancel (1+r-v) _ _ _ hp
  apply unit_cancel (1+r-v) _ _ _ hp
  linear_combination (-5 * (r + 2) * (3 * ip * r ^ 4 - 6 * ip * r ^ 3 * v + 5 * ip * r ^ 3 + 3 * ip * r ^ 2 * v ^ 2 - 7 * ip * r ^ 2 * v + ip * r ^ 2 + 4 * ip * r * u * v ^ 2 + ip * r * v ^ 2 - ip * r - 4 * ip * u * v ^ 3 + 4 * ip * u * v ^ 2 + ip * v ^ 3 - 2 * ip * v ^ 2 + ip * v - 2 * r ^ 2 + 2 * r * u * v - 2 * r * v - 2 * r + 2 * u * v ^ 2 + 2 * u * v)) * hp + (-10 * (r + 2) * (r + v + 1)) * hr

set_option maxHeartbeats 1500000 in
lemma alg_c1 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    -2 * ip * v * (1 - 4 * u) * (5 * r + 10) + ip * (-10 * r - 10) * (3 * r - 1) * (r * u + 4) - 2 * ip * (5 * r + 10) * (-3 * r ^ 2 - 2 * r + 1) = -30 * r ^ 2 * u + 10 * r * u + 10 * r + 20 := by
  apply unit_cancel (1+r-v) _ _ _ hp
  linear_combination (-10 * (3 * r ^ 3 * u - 3 * r ^ 3 + 2 * r ^ 2 * u + 4 * r ^ 2 - 4 * r * u * v - r * u + r * v + 5 * r - 8 * u * v + 2 * v - 2)) * hp + (-10 * (r + 1) * (3 * r - 8)) * hr

set_option maxHeartbeats 1500000 in
lemma alg_e2 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    ik * iq * (1 - 2 * r) * (1 - r) * (2 * r - 4) * (4 * r + 1) + v * (iq * (1 - 3 * r) * (1 - 2 * u) * (12 - 6 * r) + (1 - 4 * u) * (-54 * iq ^ 2 * r ^ 3 * v + 72 * iq ^ 2 * r ^ 2 * v + 90 * iq ^ 2 * r * v - 36 * iq ^ 2 * v)) + (-3 * r ^ 2 - 2 * r + 1) * (-16 * ik ^ 2 * iq * r ^ 4 + 36 * ik ^ 2 * iq * r ^ 3 - 6 * ik ^ 2 * iq * r ^ 2 - 4 * ik ^ 2 * iq * r - 128 * ik * iq ^ 2 * r ^ 5 - 96 * ik * iq ^ 2 * r ^ 4 * v + 352 * ik * iq ^ 2 * r ^ 4 + 168 * ik * iq ^ 2 * r ^ 3 * v - 192 * ik * iq ^ 2 * r ^ 3 + 72 * ik * iq ^ 2 * r ^ 2 * v - 8 * ik * iq ^ 2 * r ^ 2 - 42 * ik * iq ^ 2 * r * v + 16 * ik * iq ^ 2 * r - 12 * ik * iq ^ 2 * v + 48 * ik * iq * r ^ 3 - 72 * ik * iq * r ^ 2 + 6 * ik * iq * r) = -4 * ik * iq * (2 * r - 1) ^ 2 * (2 * r + 1) * (4 * r + 1) := by
  apply unit_cancel (1-4*r+4*r^2+3*v+3*v*r) _ _ _ hq
  apply unit_cancel (1-4*r+4*r^2+3*v+3*v*r) _ _ _ hq
  apply unit_cancel (1+r) _ _ _ hk
  apply unit_cancel (1+r) _ _ _ hk
  linear_combination (2 * (r - 2) * (r + 1) ^ 2 * (3 * r - 1) * (32 * ik ^ 2 * r ^ 6 + 24 * ik ^ 2 * r ^ 5 * v - 8 * ik ^ 2 * r ^ 5 + 42 * ik ^ 2 * r ^ 4 * v - 28 * ik ^ 2 * r ^ 4 + 9 * ik ^ 2 * r ^ 3 * v + 14 * ik ^ 2 * r ^ 3 - 12 * ik ^ 2 * r ^ 2 * v + ik ^ 2 * r ^ 2 - 3 * ik ^ 2 * r * v - ik ^ 2 * r + 256 * ik * iq * r ^ 7 + 384 * ik * iq * r ^ 6 * v - 192 * ik * iq * r ^ 6 + 144 * ik * iq * r ^ 5 * v ^ 2 + 288 * ik * iq * r ^ 5 * v - 192 * ik * iq * r ^ 5 + 324 * ik * iq * r ^ 4 * v ^ 2 - 288 * ik * iq * r ^ 4 * v + 224 * ik * iq * r ^ 4 + 180 * ik * iq * r ^ 3 * v ^ 2 - 132 * ik * iq * r ^ 3 * v - 48 * ik * iq * r ^ 3 - 45 * ik * iq * r ^ 2 * v ^ 2 + 72 * ik * iq * r ^ 2 * v - 12 * ik * iq * r ^ 2 - 54 * ik * iq * r * v ^ 2 + 9 * ik * iq * r * v + 4 * ik * iq * r - 9 * ik * iq * v ^ 2 - 3 * ik * iq * v - 32 * ik * r ^ 5 - 24 * ik * r ^ 4 * v + 64 * ik * r ^ 4 - 48 * ik * r ^ 3 * v - 12 * ik * r ^ 3 - 27 * ik * r ^ 2 * v - 20 * ik * r ^ 2 - 6 * ik * r * v + 7 * ik * r - 3 * ik * v + 144 * iq * r ^ 3 * u * v ^ 2 - 36 * iq * r ^ 3 * v ^ 2 + 108 * iq * r ^ 2 * u * v ^ 3 - 27 * iq * r ^ 2 * v ^ 3 + 216 * iq * r * u * v ^ 3 - 108 * iq * r * u * v ^ 2 - 54 * iq * r * v ^ 3 + 27 * iq * r * v ^ 2 + 108 * iq * u * v ^ 3 + 36 * iq * u * v ^ 2 - 27 * iq * v ^ 3 - 9 * iq * v ^ 2 - 24 * r ^ 2 * u * v + 12 * r ^ 2 * v + 18 * r * u * v ^ 2 + 24 * r * u * v - 12 * r * v + 18 * u * v ^ 2 - 6 * u * v + 3 * v)) * hq + (2 * (r - 2) * (r + 1) ^ 2 * (3 * r - 1) * (32 * ik * r ^ 5 + 24 * ik * r ^ 4 * v - 40 * ik * r ^ 4 + 18 * ik * r ^ 3 * v + 12 * ik * r ^ 3 - 9 * ik * r ^ 2 * v + 2 * ik * r ^ 2 - 3 * ik * r * v - ik * r + 24 * r ^ 3 - 30 * r ^ 2 * v - 24 * r ^ 2 - 6 * r * v + 6 * r - 3 * v)) * hk + (-12 * (r - 2) * (r + 1) ^ 2 * (3 * r - 1) * (4 * r ^ 2 - 3 * r * v - 4 * r - 3 * v + 1)) * hr

set_option maxHeartbeats 1500000 in
lemma alg_c2 (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    -2 * ik * iq * (1 - 2 * r) * (2 * r - 4) * (4 * r + 1) * (-3 * r ^ 2 - 2 * r + 1) - 4 * ik * iq * (2 * r - 1) ^ 2 * (2 * r + 1) * (4 * r + 1) * (r * u + 4) - 2 * iq * v * (1 - 3 * r) * (1 - 4 * u) * (12 - 6 * r) = ik * (-32 * r ^ 3 * u - 24 * r ^ 2 * u - 12 * r ^ 2 - 4 * r * u + 28 * r - 8) := by
  apply unit_cancel (1-4*r+4*r^2+3*v+3*v*r) _ _ _ hq
  apply unit_cancel (1+r) _ _ _ hk
  linear_combination (-4 * (r + 1) * (32 * ik * r ^ 5 * u + 24 * ik * r ^ 5 - 8 * ik * r ^ 4 * u + 90 * ik * r ^ 4 - 12 * ik * r ^ 3 * u - 67 * ik * r ^ 3 + 2 * ik * r ^ 2 * u - 18 * ik * r ^ 2 + ik * r * u + 9 * ik * r + 2 * ik - 36 * r ^ 2 * u * v + 9 * r ^ 2 * v + 84 * r * u * v - 21 * r * v - 24 * u * v + 6 * v)) * hq + (-12 * (r + 1) * (8 * r ^ 4 - 8 * r ^ 3 * u * v + 18 * r ^ 3 - 6 * r ^ 2 * u * v - 3 * r ^ 2 * v - 27 * r ^ 2 - r * u * v + 7 * r * v + 8 * r - 2 * v)) * hk + (12 * (r + 1) * (2 * r - 1) * (4 * r ^ 2 + 11 * r - 8)) * hr

set_option maxHeartbeats 1500000 in
lemma alg_J (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    -4 * ik * iq * (2 * r - 1) ^ 2 * (2 * r + 1) * (4 * r + 1) + ik * (18 * r ^ 2 - 6) + ip * (-10 * r - 10) * (3 * r - 1) + 44 * r = 2 * v * (ip * (-20 * r + 5 * v) - iq * (-24 * r ^ 2 + 18 * r * v - 60 * r + 18 * v) + 11) := by
  apply unit_cancel (1+r-v) _ _ _ hp
  apply unit_cancel (1-4*r+4*r^2+3*v+3*v*r) _ _ _ hq
  apply unit_cancel (1+r) _ _ _ hk
  linear_combination (-10 * (r + 1) * (r - v + 1) * (3 * r - v - 1) * (4 * r ^ 2 + 3 * r * v - 4 * r + 3 * v + 1)) * hp + (-4 * (r + 1) * (r - v + 1) * (32 * ik * r ^ 4 - 8 * ik * r ^ 3 - 12 * ik * r ^ 2 + 2 * ik * r + ik + 12 * r ^ 2 * v - 9 * r * v ^ 2 + 30 * r * v - 9 * v ^ 2)) * hq + (-2 * (r + 1) * (r - v + 1) * (28 * r ^ 3 - 27 * r ^ 2 * v - 8 * r ^ 2 - 13 * r + 9 * v + 5)) * hk

set_option maxHeartbeats 1500000 in
lemma alg_rhs (u v r ip iq ik : R) (hr : u*v = r)
    (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1) :
    ik * (18 * r ^ 3 * u + 36 * r ^ 2 - 6 * r * u - 24 * r - 12) + ik * (-32 * r ^ 3 * u - 24 * r ^ 2 * u - 12 * r ^ 2 - 4 * r * u + 28 * r - 8) - 30 * r ^ 2 * u + 10 * r * u + 44 * r * (r * u + 4) + 10 * r + 20 = 210 * r := by
  apply unit_cancel (1+r) _ _ _ hk
  linear_combination (-2 * (r + 1) * (7 * r ^ 2 * u + 5 * r * u - 12 * r + 10)) * hk

variable {Base : Type*} [CommSemiring Base] [Algebra Base R]
variable (Da Db : Derivation Base R R)
variable (u v r ip iq ik : R) (hr : u*v = r)
variable (hp : (1+r-v)*ip=1) (hq : (1-4*r+4*r^2+3*v+3*v*r)*iq=1) (hk : (1+r)*ik=1)

include hr hp hq hk in
lemma rational_certificate
    (Da_u : Da u = -u) (Da_v : Da v = v)
    (Db_u : Db u = 0) (Db_v : Db v = -v) :
    let G : R := ip * (5 * r + 10) + iq * (1 - 3 * r) * (12 - 6 * r)
    let H : R := ik * iq * (1 - 2 * r) * (2 * r - 4) * (4 * r + 1) - 6 * ik + ip * (5 * r + 10)
    let J : R := ip * (-20 * r + 5 * v) - iq * (-24 * r ^ 2 + 18 * r * v - 60 * r + 18 * v) + 11
    let E : R := 44*r+v*((1-2*u)*G+(1-4*u)*Da G)+(1-r)*H+(1-2*r-3*r^2)*Db H
    E = 2*v*J ∧ (4+u*r)*E - 2*(v*(1-4*u)*G+(1-2*r-3*r^2)*H) = 210*r := by
  have Da_r : Da r = 0 := by
    rw [← hr, Derivation.leibniz, Da_u, Da_v, smul_eq_mul, smul_eq_mul]
    ring
  have Db_r : Db r = -r := by
    nth_rw 1 [← hr]
    rw [Derivation.leibniz, Db_u, Db_v, smul_eq_mul, smul_eq_mul, ← hr] <;> ring
  have Da_p : Da ip = v*ip^2 := by
    rw [derivative_inverse Da _ _ hp]
    simp only [map_sub, map_add, Derivation.map_one_eq_zero, Da_r, Da_v]
    ring
  have Db_p : Db ip = (r-v)*ip^2 := by
    rw [derivative_inverse Db _ _ hp]
    simp only [map_sub, map_add, Derivation.map_one_eq_zero, Db_r, Db_v]
    ring
  have d2 (D : Derivation Base R R) : D 2 = 0 := D.map_natCast 2
  have d3 (D : Derivation Base R R) : D 3 = 0 := D.map_natCast 3
  have d4 (D : Derivation Base R R) : D 4 = 0 := D.map_natCast 4
  have d5 (D : Derivation Base R R) : D 5 = 0 := D.map_natCast 5
  have d6 (D : Derivation Base R R) : D 6 = 0 := D.map_natCast 6
  have d10 (D : Derivation Base R R) : D 10 = 0 := D.map_natCast 10
  have d12 (D : Derivation Base R R) : D 12 = 0 := D.map_natCast 12
  have Da_q : Da iq = -(3*v+3*v*r)*iq^2 := by
    rw [derivative_inverse Da _ _ hq]
    simp [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, Da_r, Da_v, smul_eq_mul, d3, d4]
    <;> ring
  have Db_q : Db iq = (-4*r+8*r^2+3*v+6*v*r)*iq^2 := by
    rw [derivative_inverse Db _ _ hq]
    simp [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, Db_r, Db_v, smul_eq_mul, d3, d4]
    <;> ring
  have Db_k : Db ik = r*ik^2 := by
    rw [derivative_inverse Db _ _ hk]
    simp [map_add, Db_r]
  have e0 : v*((1-2*u)*(0)+(1-4*u)*Da (0)) +
      (1-r)*(-6 * ik)+(1-2*r-3*r^2)*Db (-6 * ik) = ik * (18 * r ^ 2 - 6) := by
    simp [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Da_r, Db_r, Da_v, Db_v, Da_p, Da_q, Db_p, Db_q, Db_k, smul_eq_mul, d2, d3, d4, d5, d6, d10, d12]
    linear_combination alg_e0 u v r ip iq ik hr hp hq hk
  have c0 : (4+u*r)*(ik * (18 * r ^ 2 - 6)) - 2*(v*(1-4*u)*(0)+(1-2*r-3*r^2)*(-6 * ik)) = ik * (18 * r ^ 3 * u + 36 * r ^ 2 - 6 * r * u - 24 * r - 12) := by
    linear_combination alg_c0 u v r ip iq ik hr hp hq hk
  have e1 : v*((1-2*u)*(ip * (5 * r + 10))+(1-4*u)*Da (ip * (5 * r + 10))) +
      (1-r)*(ip * (5 * r + 10))+(1-2*r-3*r^2)*Db (ip * (5 * r + 10)) = ip * (-10 * r - 10) * (3 * r - 1) := by
    simp [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Da_r, Db_r, Da_v, Db_v, Da_p, Da_q, Db_p, Db_q, Db_k, smul_eq_mul, d2, d3, d4, d5, d6, d10, d12]
    linear_combination alg_e1 u v r ip iq ik hr hp hq hk
  have c1 : (4+u*r)*(ip * (-10 * r - 10) * (3 * r - 1)) - 2*(v*(1-4*u)*(ip * (5 * r + 10))+(1-2*r-3*r^2)*(ip * (5 * r + 10))) = -30 * r ^ 2 * u + 10 * r * u + 10 * r + 20 := by
    linear_combination alg_c1 u v r ip iq ik hr hp hq hk
  have e2 : v*((1-2*u)*(iq * (1 - 3 * r) * (12 - 6 * r))+(1-4*u)*Da (iq * (1 - 3 * r) * (12 - 6 * r))) +
      (1-r)*(ik * iq * (1 - 2 * r) * (2 * r - 4) * (4 * r + 1))+(1-2*r-3*r^2)*Db (ik * iq * (1 - 2 * r) * (2 * r - 4) * (4 * r + 1)) = -4 * ik * iq * (2 * r - 1) ^ 2 * (2 * r + 1) * (4 * r + 1) := by
    simp [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Da_r, Db_r, Da_v, Db_v, Da_p, Da_q, Db_p, Db_q, Db_k, smul_eq_mul, d2, d3, d4, d5, d6, d10, d12]
    linear_combination alg_e2 u v r ip iq ik hr hp hq hk
  have c2 : (4+u*r)*(-4 * ik * iq * (2 * r - 1) ^ 2 * (2 * r + 1) * (4 * r + 1)) - 2*(v*(1-4*u)*(iq * (1 - 3 * r) * (12 - 6 * r))+(1-2*r-3*r^2)*(ik * iq * (1 - 2 * r) * (2 * r - 4) * (4 * r + 1))) = ik * (-32 * r ^ 3 * u - 24 * r ^ 2 * u - 12 * r ^ 2 - 4 * r * u + 28 * r - 8) := by
    linear_combination alg_c2 u v r ip iq ik hr hp hq hk
  dsimp only
  have hd0 : Db (-6*ik) = -Db (6*ik) := by
    rw [neg_mul, map_neg]
  simp only [map_zero, hd0] at e0
  simp only [map_add, map_sub]
  constructor
  · linear_combination e0 + e1 + e2 + alg_J u v r ip iq ik hr hp hq hk
  · linear_combination (4+u*r)*(e0 + e1 + e2) + c0 + c1 + c2 + alg_rhs u v r ip iq ik hr hp hq hk

end


section
variable (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
variable (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
variable (Db Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ))
variable (hDb : Db = -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1))
variable (hDa : Da = (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 -
  (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0)
variable (xi : MvPowerSeries (Fin 2) ℤ)
variable (hxi : ∀ m k, coeff (ix m k) xi =
  if k ≤ m then (T k : ℤ) * (Nat.centralBinom (m - k) : ℤ) else 0)
include hix

include hxi in
lemma coeff_r_xi (n : ℕ) :
    coeff (ix (2*n+1) (n+1)) ((X 0 * X 1) * xi) = (T n : ℤ) * (Nat.centralBinom n : ℤ) := by
  rw [mul_assoc, coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix, hxi,
    if_pos (by omega), show 2*n-n=n by omega]

include hDb hDa hxi in
lemma cert_moment (G H E S : MvPowerSeries (Fin 2) ℤ)
    (hE : E = 44*(X 0*X 1) + X 1*((1-2*X 0)*G+(1-4*X 0)*Da G) +
      (1-X 0*X 1)*H + (1-2*(X 0*X 1)-3*(X 0*X 1)^2)*Db H)
    (hS : S = X 1*(1-4*X 0)*G+(1-2*(X 0*X 1)-3*(X 0*X 1)^2)*H)
    (n : ℕ) : (coeff (ix (2*n+1) (n+1))) (E*xi) + (n : ℤ)*(coeff (ix (2*n+1) (n+1))) (S*xi) =
      44*((T n : ℤ)*(Nat.centralBinom n : ℤ)) := by
  let r : MvPowerSeries (Fin 2) ℤ := X 0*X 1
  let U : MvPowerSeries (Fin 2) ℤ := (1-2*X 0)*G+(1-4*X 0)*(Da G+C (n : ℤ)*G)
  let V : MvPowerSeries (Fin 2) ℤ := (1-r)*H+(1-2*r-3*r^2)*(C (n : ℤ)*H+Db H)
  have iA := ibp_a ix hix Da hDa xi hxi G n n
  rw [show n+n+1=2*n+1 by omega] at iA
  have iB := ibp_b ix hix Db hDb xi hxi H n (2*n+1)
  have hi : coeff (ix (2*n+1) (n+1)) ((X 1*U)*xi+V*xi)=0 := by
    rw [map_add, mul_assoc, coeff_v_mul_succ ix hix]
    rw [show coeff (ix (2*n+1) n) (U*xi)=0 from iA,
      show coeff (ix (2*n+1) (n+1)) (V*xi)=0 from iB, add_zero]
  have h : (X 1*U)*xi+V*xi = E*xi+C (n : ℤ)*(S*xi)-44*(r*xi) := by
    rw [hE,hS]
    dsimp [U,V,r]
    ring
  rw [h, map_sub, map_add, coeff_C_mul, coeff_num44,
    show r = X 0*X 1 from rfl, coeff_r_xi ix hix xi hxi] at hi
  exact sub_eq_zero.mp hi

include hDb hDa hxi in
lemma coeff_matches (G H E S : MvPowerSeries (Fin 2) ℤ)
    (hE : E = 44*(X 0*X 1) + X 1*((1-2*X 0)*G+(1-4*X 0)*Da G) +
      (1-X 0*X 1)*H + (1-2*(X 0*X 1)-3*(X 0*X 1)^2)*Db H)
    (hS : S = X 1*(1-4*X 0)*G+(1-2*(X 0*X 1)-3*(X 0*X 1)^2)*H)
    (hc : (4+X 0*(X 0*X 1))*E-2*S = 210*(X 0*X 1)) (n : ℕ) :
    ((coeff (ix (2*n+1) (n+1)) (E*xi) : ℤ) : ℚ) = 4*a (n+1) := by
  have hc' : 4*(E*xi) + X 0*(X 0*(X 1*(E*xi))) - 2*(S*xi) = 210*((X 0*X 1)*xi) := by
    linear_combination xi*hc
  induction n with
  | zero =>
    have hb := cert_moment ix hix Db Da hDb hDa xi hxi G H E S hE hS 0
    simp [tr_zero] at hb
    have ha := a_recurrence 0
    norm_num [tr_zero] at ha
    exact (by exact_mod_cast hb : ((coeff (ix 1 1) (E * xi) : ℤ) : ℚ) = 44).trans ha.symm
  | succ n ih =>
    let d := ix (2*(n+1)+1) (n+1+1)
    have hb := cert_moment ix hix Db Da hDb hDa xi hxi G H E S hE hS (n+1)
    change coeff d (E*xi) + ((n+1 : ℕ) : ℤ)*coeff d (S*xi) = _ at hb
    have hs := congrArg (coeff d) hc'
    simp only [map_add, map_sub, coeff_num2, coeff_num4, coeff_num210] at hs
    change 4*coeff d (E*xi) + coeff (ix ((2*n+1)+1+1) (n+1+1))
      (X 0*(X 0*(X 1*(E*xi)))) - 2*coeff d (S*xi) = 210*coeff d ((X 0*X 1)*xi) at hs
    rw [coeff_u_mul_succ ix hix, coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix] at hs
    have hsc : coeff d ((X 0*X 1)*xi) = (T (n+1) : ℤ)*(Nat.centralBinom (n+1) : ℤ) :=
      coeff_r_xi ix hix xi hxi (n+1)
    rw [hsc] at hs
    have hr : (4*((n+1 : ℕ) : ℤ)+2)*coeff d (E*xi) + ((n+1 : ℕ) : ℤ)*coeff (ix (2*n+1) (n+1)) (E*xi) =
       (210*((n+1 : ℕ) : ℤ)+88)*((T (n+1) : ℤ)*(Nat.centralBinom (n+1) : ℤ)) := by
      linear_combination ((n+1 : ℕ) : ℤ)*hs+2*hb
    have hrat : (4*((n+1 : ℕ) : ℚ)+2)*((coeff d (E*xi) : ℤ) : ℚ) + ((n+1 : ℕ) : ℚ) *
        ((coeff (ix (2*n+1) (n+1)) (E*xi) : ℤ) : ℚ) =
       (210*((n+1 : ℕ) : ℚ)+88)*((T (n+1) : ℚ)*(Nat.centralBinom (n+1) : ℚ)) := by exact_mod_cast hr
    rw [ih] at hrat
    have hp : (4*((n+1 : ℕ) : ℚ)+2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    linear_combination hrat - 2*a_recurrence (n+1)

omit hix in
include hxi in
lemma xi_even (m k : ℕ) (h : k < m) : (2 : ℤ) ∣ coeff (ix m k) xi := by
  rw [hxi, if_pos h.le]
  have hd : (2 : ℤ) ∣ (Nat.centralBinom (m-k) : ℤ) := by
    exact_mod_cast Nat.two_dvd_centralBinom_of_one_le (by omega : 0 < m-k)
  exact dvd_mul_of_dvd_right hd _

include hxi in
lemma J_even (ip iq : MvPowerSeries (Fin 2) ℤ)
    (hp : (1+X 0*X 1-X 1)*ip=1) (m k : ℕ) (hm : k < m) :
    (2 : ℤ) ∣ coeff (ix m k) ((11+ip*(-20*(X 0*X 1)+5*X 1) -
      iq*(-24*(X 0*X 1)^2+18*(X 0*X 1)*X 1-60*(X 0*X 1)+18*X 1))*xi) := by
  let r : MvPowerSeries (Fin 2) ℤ := X 0*X 1
  let J0 : MvPowerSeries (Fin 2) ℤ := (11+ip*(-20*r+5*X 1))*xi
  have he : J0+ X 0*(X 1*J0) - X 1*J0 = xi*11 - 9*(X 0*(X 1*xi)) - 6*(X 1*xi) := by
    dsimp [J0,r]
    linear_combination ((-20*(X 0*X 1)+5*X 1)*xi)*hp
  have hmain (j i : ℕ) (hi : j < i) : (2 : ℤ) ∣ coeff (ix i j) J0 := by
    induction j generalizing i with
    | zero =>
      have h := congrArg (coeff (ix i 0)) he
      rcases i with _ | i
      · omega
      · rw [show xi*11=11*xi by ring] at h
        simp only [map_add, map_sub, coeff_num6, coeff_num9, coeff_num11, coeff_u_mul_succ ix hix,
          coeff_v_mul_zero ix hix, mul_zero, sub_zero, add_zero] at h
        rw [h]
        exact dvd_mul_of_dvd_right (xi_even ix xi hxi _ _ hi) _
    | succ j ih =>
      obtain ⟨i,rfl⟩ : ∃ t, i=t+1 := ⟨i-1, by omega⟩
      have h := congrArg (coeff (ix (i+1) (j+1))) he
      rw [show xi*11=11*xi by ring] at h
      simp only [map_add, map_sub, coeff_num6, coeff_num9, coeff_num11, coeff_u_mul_succ ix hix, coeff_v_mul_succ ix hix] at h
      have hx := xi_even ix xi hxi (i+1) (j+1) hi
      have hy := xi_even ix xi hxi i j (by omega)
      have h0 := ih i (by omega)
      have h1 := ih (i+1) (by omega)
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      obtain ⟨z,h0⟩ := h0
      obtain ⟨w,h1⟩ := h1
      rw [hx,hy,h0,h1] at h
      refine ⟨11*x - 9*y - 3*coeff (ix (i+1) j) xi-z+w,?_⟩
      linarith
  have hsplit : ((11+ip*(-20*r+5*X 1) - iq*(-24*r^2+18*r*X 1-60*r+18*X 1))*xi) =
      J0 - 2*(iq*(-12*r^2+9*r*X 1-30*r+9*X 1)*xi) := by
    dsimp [J0]
    ring
  change (2 : ℤ) ∣ coeff (ix m k) ((11+ip*(-20*r+5*X 1) -
      iq*(-24*r^2+18*r*X 1-60*r+18*X 1))*xi)
  rw [hsplit,map_sub,coeff_num2]
  exact dvd_sub (hmain k m hm) (dvd_mul_right _ _)
end

set_option maxHeartbeats 1500000 in
lemma positive_integer (n : ℕ) : ∃ m : ℕ, 0 < m ∧ a (n+1) = m := by
  let ix (m k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  let xi : MvPowerSeries (Fin 2) ℤ := fun d =>
    if d 1 ≤ d 0 then (T (d 1) : ℤ)*(Nat.centralBinom (d 0-d 1) : ℤ) else 0
  have hxi (m k : ℕ) : coeff (ix m k) xi = if k ≤ m then (T k : ℤ)*(Nat.centralBinom (m-k) : ℤ) else 0 := by
    change (if ix m k 1 ≤ ix m k 0 then (T (ix m k 1) : ℤ)*(Nat.centralBinom (ix m k 0-ix m k 1) : ℤ) else 0) = _
    simp [ix]
  let Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 - (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0
  let Db : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1)
  let u : MvPowerSeries (Fin 2) ℤ := X 0
  let v : MvPowerSeries (Fin 2) ℤ := X 1
  let r := u*v
  let p := 1+r-v
  let q := 1-4*r+4*r^2+3*v+3*v*r
  let k := 1+r
  let ip := invOfUnit p (1 : ℤˣ)
  let iq := invOfUnit q (1 : ℤˣ)
  let ik := invOfUnit k (1 : ℤˣ)
  have hp : p*ip=1 := mul_invOfUnit p 1 (by simp [p,r,u,v])
  have hq : q*iq=1 := mul_invOfUnit q 1 (by simp [q,r,u,v])
  have hk : k*ik=1 := mul_invOfUnit k 1 (by simp [k,r,u,v])
  let G := ip*(5*r+10)+iq*(1-3*r)*(12-6*r)
  let H := ik*iq*(1-2*r)*(2*r-4)*(4*r+1)-6*ik+ip*(5*r+10)
  let J := ip*(-20*r+5*v)-iq*(-24*r^2+18*r*v-60*r+18*v)+11
  let E := 44*r+v*((1-2*u)*G+(1-4*u)*Da G)+(1-r)*H+(1-2*r-3*r^2)*Db H
  let S := v*(1-4*u)*G+(1-2*r-3*r^2)*H
  have da0 : Da u = -u := Da_u Da rfl
  have da1 : Da v = v := Da_v Da rfl
  have db0 : Db u = 0 := Db_u Db rfl
  have db1 : Db v = -v := Db_v Db rfl
  have hc := rational_certificate (Base := ℤ) Da Db u v r ip iq ik rfl hp hq hk da0 da1 db0 db1
  have hJ : E=2*v*J := hc.1
  have hC : (4+u*r)*E-2*S=210*r := hc.2
  have hn := coeff_matches ix (fun _ _ => rfl) Db Da rfl rfl xi hxi G H E S rfl rfl hC n
  have h := J_even ix (fun _ _ => rfl) xi hxi ip iq hp (2*n+1) n (by omega)
  have h' : (2 : ℤ) ∣ coeff (ix (2*n+1) n) (J*xi) := by
    have hs : J = 11+ip*(-20*(X 0*X 1)+5*X 1)-
       iq*(-24*(X 0*X 1)^2+18*(X 0*X 1)*X 1-60*(X 0*X 1)+18*X 1) := by
      dsimp [J,r,v,u]
      ring
    rwa [hs]
  obtain ⟨z,hz⟩ := h'
  have he : E*xi = 2*(X 1*(J*xi)) := by rw [hJ]; change 2*X 1*J*xi= _; ring
  rw [he,coeff_num2,coeff_v_mul_succ ix (fun _ _ => rfl),hz] at hn
  push_cast at hn
  have ha : a (n+1) = (z : ℚ) := by linarith
  have hpos := a_positive n
  rw [ha] at hpos
  have hzpos : 0 < z := by exact_mod_cast hpos
  refine ⟨z.toNat,by omega,?_⟩
  rw [ha]
  exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm

def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p % 3 = 1 → ∃ z : ℤ, a p = z ∧
  ((p : ℤ)^2 ∣ z - (5+6*jacobiSym p 3*(2-3^(p-1))))

def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p % 3 = 2 → ∃ z : ℤ, a p = z ∧
  ((p : ℤ)^2 ∣ z - (5+6*jacobiSym p 3*(2-3^(p-1))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a181147.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    exact positive_integer k
  · intro p hp h3
    have hn : p % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    by_cases h : p % 3 = 1
    · exact h1 p hp h3 h
    · exact h2 p hp h3 (by omega)

end OMA.R_oeis_a181147_R1
