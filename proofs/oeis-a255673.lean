import OMAStatements.S_oeis_a255673

open Polynomial OMA.S_oeis_a255673

private noncomputable abbrev P : ℚ[X] := 1 + X + X^2
private noncomputable abbrev c (d n : ℕ) := (P^d).coeff n

/-- Coefficient recurrence from differentiating the trinomial power. -/
private lemma weighted (d n : ℕ) :
    (d+1 : ℚ) * (c d (n+1) + 2*c d n) = (n+2 : ℚ)*c (d+1) (n+2) := by
  have h : derivative (P^(d+1)) = C (d+1 : ℚ) * (P^d + P^d*X*C 2) := by
    rw [derivative_pow_succ, show derivative P = 1 + C 2*X by simp only [P, derivative_add, derivative_one, derivative_X, derivative_X_sq, zero_add]]
    ring
  have e := congrArg (fun f : ℚ[X] => f.coeff (n+1)) h
  simp only [coeff_derivative, coeff_C_mul, coeff_add, coeff_mul_C, coeff_mul_X,
    Nat.cast_add_one] at e
  linear_combination -e

private lemma c_zero (d : ℕ) : c d 0 = 1 := by
  change constantCoeff (P^d) = 1
  rw [map_pow]
  suffices h : constantCoeff P = 1 by rw [h, one_pow]
  change (1+X+X^2 : ℚ[X]).coeff 0 = 1
  norm_num [coeff_X_pow, coeff_X, coeff_one]

private lemma c_one (d : ℕ) : c d 1 = (d : ℚ) := by
  induction d with
  | zero => norm_num [c, coeff_one]
  | succ d ih =>
    change (P^(d+1)).coeff 1 = _
    rw [pow_succ, mul_coeff_one]
    change c d 0 * P.coeff 1 + c d 1 * P.coeff 0 = _
    rw [c_zero, ih]
    norm_num [P, coeff_X_pow, coeff_X, coeff_one]
    ring

private lemma balance {d m s a b g u v w z : ℚ} (hp : 0 < d) (hd : d = 3*m+s)
    (A : d*a = s*u) (B : d*b = (s+3)*v) (G : d*g = (s+6)*w)
    (Z : z = u+v+w) (H : (d+1)*(v+2*w) = m*z) :
    (d+1)*(a+b+g) = (s+1)*z := by
  apply mul_left_cancel₀ hp.ne'
  subst d z
  linear_combination (3*m+s+1)*(A+B+G) + 3*H

/-- Induction on the coefficient index and exponent follows the three terms of the
functional equation. The derivative recurrence balances their weights. -/
private lemma power_formula (A : PowerSeries ℚ)
    (hA : A = 1 + PowerSeries.X*A^3 + PowerSeries.X^2*A^6) (n k : ℕ) :
    ((3*n+k : ℕ) : ℚ) * PowerSeries.coeff n (A^k) = k*c (3*n+k) n := by
  have h0 : PowerSeries.constantCoeff A = 1 := by
    simpa using congrArg PowerSeries.constantCoeff hA
  have h1 : PowerSeries.coeff 1 A = 1 := by
    simpa [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
      PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff 1) hA
  induction n using Nat.strong_induction_on generalizing k with
  | h n hn =>
    match n with
    | 0 => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, c_zero]
    | 1 => simp [PowerSeries.coeff_one_pow, h1, h0, c_one, mul_comm]
    | t+2 =>
      induction k with
      | zero => simp [PowerSeries.coeff_one]
      | succ s ih =>
        let D := 3*(t+2)+s
        have hpow : A^(s+1) = A^s + PowerSeries.X*A^(s+3) + PowerSeries.X^2*A^(s+6) := by
          calc A^(s+1) = A^s*A := pow_succ _ _
               _ = A^s*(1+PowerSeries.X*A^3+PowerSeries.X^2*A^6) := congrArg (A^s*·) hA
               _ = _ := by rw [pow_add, pow_add]; ring
        have ha := congrArg (PowerSeries.coeff (t+2)) hpow
        simp only [map_add, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_succ_X_mul] at ha
        have hb := hn (t+1) (by omega) (s+3)
        have hg := hn t (by omega) (s+6)
        rw [show 3*(t+1)+(s+3)=D by dsimp [D]; omega, Nat.cast_add s 3, Nat.cast_ofNat] at hb
        rw [show 3*t+(s+6)=D by dsimp [D]; omega, Nat.cast_add s 6, Nat.cast_ofNat] at hg
        have hc : c (D+1) (t+2) = c D (t+2) + c D (t+1) + c D t := by
          simp only [c, pow_succ P D, P, mul_add, mul_one, coeff_add,
            coeff_mul_X_pow, coeff_mul_X]
        change ((D+1 : ℕ) : ℚ)*_ = ((s+1 : ℕ) : ℚ)*c (D+1) (t+2)
        rw [Nat.cast_succ, Nat.cast_succ, ha]
        exact balance (d := (D:ℚ)) (by dsimp [D]; positivity)
          (by dsimp [D]; push_cast; ring) ih hb hg hc (weighted D t)

private lemma positive_form (n : ℕ) : c (3*n+4) (n+1) =
    ∑ j ∈ Finset.range (3*n+5),
      binomZ j (2*(j:ℤ)-5*n-7) * ((3*n+4).choose j : ℚ) := by
  rw [c, P, add_pow (1+X) (X^2), finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [← C_eq_natCast, coeff_mul_C, ← pow_mul, coeff_mul_X_pow', coeff_one_add_X_pow, binomZ]
  split_ifs <;> first | rfl | omega | congr 3; omega

private lemma signed_form (n : ℕ) : c (3*n+1) n =
    ∑ k ∈ Finset.range (n+1), (-1:ℚ)^k * ((3*n+1).choose k : ℚ) *
      ((6*n+2-2*k).choose (n-k) : ℚ) := by
  rw [c, show P = -X + (1+X)^2 by unfold P; ring, add_pow, finsetSum_coeff]
  have negX (k : ℕ) : (-X : ℚ[X])^k = C ((-1 : ℚ)^k) * X^k := by
    rw [neg_pow, map_pow, map_neg, map_one]
  simp_rw [coeff_mul_natCast, negX, mul_assoc, coeff_C_mul, ← pow_mul,
    coeff_X_pow_mul', coeff_one_add_X_pow]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro k hk
    have h := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_range] at h
    simp [show ¬ k ≤ n by omega]
  · intro k hk
    have h : k ≤ n := by simpa using hk
    simp [h, show 2*(3*n+1-k) = 6*n+2-2*k by omega]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a255673.main := by
  intro A hA
  have e (n : ℕ) : (3*(n:ℚ)+1)*PowerSeries.coeff n A = c (3*n+1) n := by
    simpa using power_formula A hA n 1
  constructor <;> intro n
  · have h := e (n+1)
    rw [show 3*(n+1)+1=3*n+4 by omega, positive_form, Nat.cast_add_one] at h
    apply (eq_div_iff (by positivity)).2
    linear_combination h
  · rw [← signed_form, ← e]
    field_simp [show (3*(n:ℚ)+1) ≠ 0 by positivity]
