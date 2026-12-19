import OMAReductions.R_oeis_a036968_R1
import Mathlib


/-!
Fu, Lin, and Sun proved this identity in *Permanent identities, combinatorial sequences,
and permutation statistics*, https://arxiv.org/abs/2109.11506, Section 2.1.

This formalization evaluates the alternating Ferrers permanent using the central factorial
recurrence. Its signed inverse-binomial series satisfies the differential equation of the
second derivative of `X tanh(X/2)`, which yields the Bernoulli-number formula.
-/

namespace A036968

/-- The central factorial numbers with squares on the diagonal of the recurrence. -/
def q0 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => q0 m r + (r + 1)^2 * q0 m (r + 1)

theorem q1 {m r : ℕ} (h : m < r) : q0 m r = 0 := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => exact (Nat.lt_irrefl 0 h).elim
    | succ r => rfl
  | succ m ih =>
    cases r with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ r =>
      have h' := Nat.lt_of_succ_lt_succ h
      simp [q0, ih h', ih (Nat.lt_trans h' (Nat.lt_succ_self r))]

end A036968

open PowerSeries

namespace A036968

noncomputable section

abbrev q2 := ℚ⟦X⟧

abbrev q3 := PowerSeries.derivative ℚ

def q4 : q2 := rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)

def q5 : q2 := rescale (-(1 / 2) : ℚ) (PowerSeries.exp ℚ)

def q6 : q2 := q4 - q5

def q7 : q2 := C (1 / 2 : ℚ) * (q4 + q5)

theorem q8 : q4 * q5 = 1 := by
  unfold q4 q5
  rw [exp_mul_exp_eq_exp_add]
  norm_num [rescale_zero]

theorem q9 : q4 ^ 2 = PowerSeries.exp ℚ := by
  rw [pow_two, q4, exp_mul_exp_eq_exp_add]
  norm_num

private theorem q10 (a : ℚ) : constantCoeff (rescale a (PowerSeries.exp ℚ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_exp]
  norm_num

theorem q11 : constantCoeff q6 = 0 := by
  simp [q6, q4, q5, q10]

theorem q12 : constantCoeff q7 = 1 := by
  norm_num [q7, q4, q5, q10]

theorem q13 : coeff 1 q6 = 1 := by
  norm_num [q6, q4, q5, coeff_rescale, coeff_exp]

theorem q14 (a : ℚ) :
    q3 (rescale a (PowerSeries.exp ℚ)) = C a * rescale a (PowerSeries.exp ℚ) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem q15 : q3 q6 = q7 := by
  unfold q6 q7 q4 q5
  rw [map_sub, q14, q14, map_neg]
  ring

theorem q16 : q3 q7 = C (1 / 4 : ℚ) * q6 := by
  unfold q6 q7 q4 q5
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, map_add,
    q14, q14, map_neg]
  change C (1 / 2 : ℚ) * _ = _
  rw [show (C (1 / 4 : ℚ) : q2) = (C (1 / 2 : ℚ))^2 by rw [← map_pow]; norm_num]
  ring

theorem q17 : q7^2 = 1 + C (1 / 4 : ℚ) * q6^2 := by
  unfold q7 q6
  rw [show (C (1 / 4 : ℚ) : q2) = (C (1 / 2 : ℚ))^2 by rw [← map_pow]; norm_num]
  have h : (4 : q2) * (C (1 / 2 : ℚ))^2 = 1 := by
    rw [← map_ofNat C 4, ← map_pow, ← map_mul]
    norm_num
  linear_combination (4 * (C (1 / 2 : ℚ))^2) * q8 + h

theorem q18 : q7 * q7⁻¹ = 1 := q7.mul_inv_cancel (by rw [q12]; norm_num)

theorem q19 (f g : q2) : q3 (f * g) = q3 f * g + f * q3 g := by
  rw [q3.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end

end A036968

open PowerSeries

namespace A036968

noncomputable section

def q20 : q2 := C (1 / 2 : ℚ) * q6 * q7⁻¹

/-- The exponential generating function whose even coefficients give the signed
Genocchi numbers after multiplying by the corresponding factorial. -/
def q21 : q2 := q3 (q3 (X * q20))

private theorem q22 : (C (1 / 4 : ℚ) : q2) = (C (1 / 2 : ℚ)) ^ 2 := by
  rw [← map_pow]
  norm_num

private theorem q23 : (2 : q2) * C (1 / 2 : ℚ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

theorem q24 : q3 q20 = C (1 / 2 : ℚ) * (q7⁻¹)^2 := by
  unfold q20
  rw [q19, q19, derivative_C, zero_mul, zero_add, q15, derivative_inv', q16]
  have hc : q7^2 * (q7⁻¹)^2 = 1 := by rw [← mul_pow, q18, one_pow]
  have hu : C (1 / 4 : ℚ) * q6^2 * (q7⁻¹)^2 = 1 - (q7⁻¹)^2 := by
    calc
      _ = (q7^2 - 1) * (q7⁻¹)^2 := by rw [q17]; ring
      _ = 1 - (q7⁻¹)^2 := by rw [sub_mul, hc, one_mul]
  linear_combination (C (1 / 2 : ℚ)) * q18 - (C (1 / 2 : ℚ)) * hu

theorem q25 : q21 = (q7⁻¹)^2 - X * C (1 / 4 : ℚ) * q6 * (q7⁻¹)^3 := by
  unfold q21
  rw [q19, derivative_X, one_mul, q24, map_add, q24,
    q19, derivative_X, one_mul, q19, derivative_C, zero_mul, zero_add, derivative_pow,
    derivative_inv', q16, q22]
  linear_combination (q7⁻¹)^2 * q23 -
    X * q6 * (q7⁻¹)^3 * (C (1 / 2 : ℚ))^2 * q23

theorem q26 : (2 * q7 * q6) * q3 q21 + (q6^2 - 2) * q21 + 2 = 0 := by
  have hD : q3 q21 = -(3 * C (1 / 4 : ℚ) * q6 * (q7⁻¹)^3) -
      X * C (1 / 4 : ℚ) * q7 * (q7⁻¹)^3 +
      3 * X * (C (1 / 4 : ℚ))^2 * q6^2 * (q7⁻¹)^4 := by
    rw [q25, map_sub, derivative_pow, derivative_inv', q16,
      q19, q19, q19, derivative_X, one_mul, derivative_C, mul_zero, add_zero,
      q15, derivative_pow, derivative_inv', q16]
    norm_num
    ring
  let q : q2 := C (1 / 4 : ℚ)
  let i := q7⁻¹
  have hquarter : 4 * q = 1 := by
    dsimp [q]
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hhyper : q7 ^ 2 = 1 + q * q6 ^ 2 := q17
  have hInv : q7 * i = 1 := q18
  have hInvSq : q7^2 * i^2 = 1 := by rw [← mul_pow, hInv, one_pow]
  have hconstant : (q6^2-2) - 6*q*q6^2 = -2*q7^2 := by
    linear_combination 2 * hhyper - q6^2 * hquarter
  have hx : -2*q*q7^2 + 6*q^2*q6^2 - q*q6^2 + 2*q = 0 := by
    linear_combination -2*q*hhyper + q*q6^2*hquarter
  rw [hD, q25]
  change (2*q7*q6)*(-(3*q*q6*i^3) - X*q*q7*i^3 + 3*X*q^2*q6^2*i^4) +
    (q6^2-2)*(i^2-X*q*q6*i^3)+2 = 0
  calc
    _ = (((q6^2-2)-6*q*q6^2)*i^2 + 2) +
        X*q6*i^3*(-2*q*q7^2 + 6*q^2*q6^2 - q*q6^2 + 2*q) := by
      linear_combination (-6*q*q6^2*i^2 + 6*X*q^2*q6^3*i^3) * hInv
    _ = -2 * (q7^2 * i^2) + 2 := by rw [hconstant, hx]; ring
    _ = 0 := by rw [hInvSq]; ring

theorem q27 : coeff 1 q21 = 0 := by
  have h : constantCoeff (q3 q21) = 0 := by
    rw [q25, map_sub, derivative_pow, derivative_inv', q16,
      q19, q19, q19, derivative_X, one_mul, derivative_C, mul_zero, add_zero]
    simp [q11]
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h
  simpa using h

private def q28 : q2 := 2 * (bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ))

private theorem q29 : q28 * (PowerSeries.exp ℚ + 1) = 2 * X := by
  let B := bernoulliPowerSeries ℚ
  let E := PowerSeries.exp ℚ
  have hB : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB2 : rescale (2 : ℚ) B * (E^2 - 1) = 2 * X := by
    have h := congrArg (rescale (2 : ℚ)) hB
    have he : rescale (2 : ℚ) E = E^2 := (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    rw [map_mul, map_sub, map_one, he, rescale_X, map_ofNat] at h
    exact h
  have hne : E - 1 ≠ 0 := by
    intro hf
    have h1 := congrArg (coeff 1) hf
    norm_num [E, coeff_exp] at h1
  apply mul_right_cancel₀ hne
  change 2 * (B - rescale (2 : ℚ) B) * (E + 1) * (E - 1) = (2 * X) * (E - 1)
  linear_combination 2 * (E + 1) * hB - 2 * hB2

private theorem q30 : q20 * (PowerSeries.exp ℚ + 1) = PowerSeries.exp ℚ - 1 := by
  have hc : q4 * (2 * q7) = PowerSeries.exp ℚ + 1 := by
    unfold q7
    calc
      _ = q4 * ((2 * C (1 / 2 : ℚ)) * (q4 + q5)) := by ring
      _ = q4 ^ 2 + q4 * q5 := by rw [q23]; ring
      _ = _ := by rw [q9, q8]
  rw [← hc]
  unfold q20 q6
  linear_combination (C (1 / 2 : ℚ)) * 2 * (q4 - q5) * q4 * q18 +
    (q4 - q5) * q4 * q23 + q9 - q8

theorem q31 : X * q20 = X - q28 := by
  let E := PowerSeries.exp ℚ
  have hne : E + 1 ≠ 0 := by
    intro h
    have h0 := congrArg constantCoeff h
    norm_num [E] at h0
  apply mul_right_cancel₀ hne
  have h1 : q20 * (E + 1) = E - 1 := q30
  have h2 : q28 * (E + 1) = 2 * X := q29
  linear_combination X * h1 + h2

theorem q32 (n : ℕ) : coeff n q28 = OMA.S_oeis_a036968.a n / (n.factorial : ℚ) := by
  unfold q28 OMA.S_oeis_a036968.a
  rw [← map_ofNat C 2, coeff_C_mul, map_sub, coeff_rescale]
  simp [bernoulliPowerSeries]
  ring

theorem q33 (n : ℕ) :
    coeff n q21 * (n.factorial : ℚ) = -OMA.S_oeis_a036968.a (n + 2) := by
  rw [q21, q31, coeff_derivative, coeff_derivative, map_sub, q32]
  have hc : coeff (n + 1 + 1) (X : q2) = 0 := by simp [coeff_X]
  rw [hc, zero_sub]
  rw [show n+1+1=n+2 by omega]
  simp only [show n + 2 = (n+1).succ by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

end

end A036968

open PowerSeries

namespace A036968

noncomputable section

private theorem q34 (k : ℕ) : q3 (q6 ^ (k+1)) = C ((k : ℚ)+1) * q6^k * q7 := by
  rw [derivative_pow, show k+1-1=k by omega, q15, map_add, map_one, map_natCast]
  push_cast
  rfl

private theorem q35 (r : ℕ) : q3 (q3 ((q6^2)^(r+1))) =
    C ((2*(r : ℚ)+2)*(2*(r : ℚ)+1)) * (q6^2)^r +
      C (((r : ℚ)+1)^2) * (q6^2)^(r+1) := by
  simp only [← pow_mul]
  rw [show 2*(r+1)=2*r+1+1 by omega, q34 (2*r+1), q19, q19,
    derivative_C, zero_mul, zero_add, q34 (2*r), q16,
    show 2*r+1+1=2*r+2 by omega, pow_add q6 (2*r) 2, pow_add q6 (2*r) 1, pow_one]
  have hquarter : C (1 / 4 : ℚ) * 4 = (1 : q2) := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hc : q7^2 = 1 + C (1 / 4 : ℚ) * q6^2 := q17
  push_cast
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
  linear_combination (2*C (r : ℚ)+2)*(2*C (r : ℚ)+1)*q6^(2*r) * hc +
    (C (r : ℚ)+1)^2*q6^(2*r)*q6^2 * hquarter

theorem q36 (m : ℕ) :
    ((2*(m+1)).factorial : ℚ) = (2*(m : ℚ)+2) * (2*(m : ℚ)+1) * ((2*m).factorial : ℚ) := by
  rw [show 2*(m+1)=(2*m+1).succ by omega, Nat.factorial_succ (2*m+1),
    show 2*m+1=(2*m).succ by omega, Nat.factorial_succ (2*m)]
  push_cast
  ring

def q37 (m r : ℕ) : ℚ :=
  coeff (2*m) ((q6^2)^r) * ((2*m).factorial : ℚ) / ((2*r).factorial : ℚ)

private theorem q38 (m r : ℕ) :
    q37 (m+1) (r+1) = q37 m r + ((r : ℚ)+1)^2 * q37 m (r+1) := by
  have h := congrArg (coeff (2*m)) (q35 r)
  simp only [coeff_derivative, map_add, coeff_C_mul] at h
  rw [show 2*m+1+1=2*(m+1) by omega] at h
  push_cast at h
  have h' : coeff (2*(m+1)) ((q6^2)^(r+1)) * ((2*(m:ℚ)+2)*(2*(m:ℚ)+1)) =
    ((2*(r:ℚ)+2)*(2*(r:ℚ)+1))*coeff (2*m) ((q6^2)^r) +
      ((r:ℚ)+1)^2*coeff (2*m) ((q6^2)^(r+1)) := by
    linear_combination h
  unfold q37
  calc
    _ = (coeff (2*(m+1)) ((q6^2)^(r+1)) * ((2*(m:ℚ)+2)*(2*(m:ℚ)+1))) *
          (((2*m).factorial : ℚ) / ((2*(r+1)).factorial : ℚ)) := by
      rw [q36 m]
      ring
    _ = _ := by
      rw [h', q36 r]
      have hr0 : ((2*r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*r)
      have hr1 : 2 * (r:ℚ) + 1 ≠ 0 := by positivity
      have hr2 : 2 * (r:ℚ) + 2 ≠ 0 := by positivity
      field_simp

theorem q39 (m r : ℕ) : q37 m r = (q0 m r : ℚ) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => norm_num [q37, q0]
    | succ r =>
      simp [q37, q0, coeff_zero_eq_constantCoeff, q11]
  | succ m ih =>
    cases r with
    | zero => simp [q37, q0, coeff_one]
    | succ r =>
      rw [q38, ih, ih, q0]
      push_cast
      rfl

end

end A036968

open PowerSeries Finset

namespace A036968

noncomputable section

private def q40 (r : ℕ) : ℚ :=
  (-1 : ℚ)^r * (r.factorial : ℚ)^2 / ((2*r).factorial : ℚ)

private theorem q41 : q40 0 = 1 := by norm_num [q40]

private theorem q42 (r : ℕ) :
    (4 * (r : ℚ) + 2) * q40 (r+1) = -((r : ℚ) + 1) * q40 r := by
  unfold q40
  rw [show 2*(r+1)=(2*r+1).succ by omega, Nat.factorial_succ (2*r+1)]
  rw [show 2*r+1=(2*r).succ by omega, Nat.factorial_succ (2*r), Nat.factorial_succ r]
  push_cast
  rw [pow_succ (-1 : ℚ) r]
  have hr : (r : ℚ) + 1 ≠ 0 := by positivity
  have hr1 : 2 * (r : ℚ) + 1 ≠ 0 := by positivity
  have hr2 : 2 * (r : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hf : ((2*r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*r)
  field_simp
  ring

private def q43 : q2 := mk q40

private theorem q44 (n : ℕ) (f : q2) : coeff (n+1) (X*f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

private theorem q45 : ((4 + X) * X) * q3 q43 + (X - 2) * q43 + 2 = 0 := by
  rw [show ((4 + X) * X) * q3 q43 + (X - 2) * q43 + 2 =
     4 * (X * q3 q43) + X * (X * q3 q43) + X*q43 - 2*q43 + 2 by ring]
  ext n
  by_cases hn : n = 0
  · subst n
    simp [coeff_zero_eq_constantCoeff, q43, q41]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcross : coeff (r + 1) (X * (X * q3 q43)) = (r : ℚ) * q40 r := by
    rw [q44]
    cases r with
    | zero => simp [coeff_zero_X_mul]
    | succ r => simp [coeff_derivative, q43, mul_comm]
  rw [map_add, map_sub, map_add, map_add, hcross]
  rw [← map_ofNat C 4, ← map_ofNat C 2]
  simp only [coeff_C_mul, q44, coeff_derivative, q43, coeff_mk, coeff_C,
    Nat.succ_ne_zero, if_false, add_zero, map_zero]
  linear_combination q42 r

private theorem q46 : HasSubst (q6^2) :=
  HasSubst.of_constantCoeff_zero' (by simp [q11])

private def q47 : q2 := q43.subst (q6^2)

private theorem q48 : (2 * q7 * q6) * q3 q47 + (q6^2 - 2) * q47 + 2 = 0 := by
  let hom : q2 →ₐ[ℚ] q2 := PowerSeries.substAlgHom q46
  have h := congrArg hom q45
  have hX : hom (X : q2) = q6^2 := PowerSeries.substAlgHom_X q46
  have hK : hom q43 = q47 := by
    change (PowerSeries.substAlgHom (R := ℚ) q46) q43 = q47
    rw [PowerSeries.coe_substAlgHom q46]
    rfl
  have hD : hom (q3 q43) = (q3 q43).subst (q6^2) := by
    change (PowerSeries.substAlgHom (R := ℚ) q46) (q3 q43) = _
    rw [PowerSeries.coe_substAlgHom q46]
  simp only [map_add, map_mul, map_sub, map_ofNat, hX, hK, hD, map_zero] at h
  have hder : q3 q47 = (q3 q43).subst (q6^2) * (2*q6*q7) := by
    rw [q47, derivative_subst q46, derivative_pow, q15]
    norm_num [mul_assoc]
  have hquarter : (4 : q2) * C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hquad : (4 : q2) * q7^2 = 4 + q6^2 := by
    rw [q17, mul_add, mul_one, ← mul_assoc, hquarter, one_mul]
  rw [hder]
  calc
    _ = (4*q7^2)*q6^2*(q3 q43).subst (q6^2) + (q6^2-2)*q47+2 := by ring
    _ = 0 := by rw [hquad]; exact h

private theorem q49 {n r : ℕ} (h : n < r) : coeff n (q6 ^ r) = 0 := by
  obtain ⟨v, hv⟩ := (X_dvd_iff (φ := q6)).mpr q11
  rw [hv, mul_pow, mul_comm, coeff_mul_X_pow', if_neg (by omega : ¬ r ≤ n)]

private theorem q50 {m r : ℕ} (h : m < r) :
    coeff (2*m) ((q6^2)^r) = 0 := by
  rw [← pow_mul]
  exact q49 (by omega)

private theorem q51 (n r : ℕ) (h : n < 2*r) :
    coeff n ((q6^2)^r) = 0 := by
  rw [← pow_mul]
  exact q49 h

private theorem q52 : coeff 1 q47 = 0 := by
  rw [q47, coeff_subst' q46]
  apply finsum_eq_zero_of_forall_eq_zero
  intro r
  cases r with
  | zero => simp
  | succ r => rw [q51 1 _ (by omega), smul_zero]

private theorem q53 (m : ℕ) :
    coeff (2*m) q47 = ∑ r ∈ range (m+1), q40 r * coeff (2*m) ((q6^2)^r) := by
  rw [q47, coeff_subst' q46]
  simp only [q43, coeff_mk, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  rw [Function.mem_support] at hr
  by_contra! hh
  change r ∉ range (m+1) at hh
  rw [mem_range] at hh
  exact hr (by rw [q50 (by omega : m < r), mul_zero])

private theorem q54 : constantCoeff (2 : q2) = 2 := by
  exact map_ofNat PowerSeries.constantCoeff 2

private theorem q55 {f : q2}
    (h : (2*q7*q6)*q3 f+(q6^2-2)*f+2=0) : constantCoeff f = 1 := by
  have h0 := congrArg PowerSeries.constantCoeff h
  simp [q11, q54] at h0
  linarith

private theorem q56 : coeff 1 ((2 : q2)*q7*q6) = 2 := by
  rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_mul]
  simp [Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff,
    q12, q11, q13]

private theorem q57 : q47 = q21 := by
  let gap := q47 - q21
  have hODE : (2*q7*q6)*q3 gap+(q6^2-2)*gap = 0 := by
    dsimp [gap]
    rw [map_sub]
    linear_combination q48 - q26
  have each (n : ℕ) : coeff n gap = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 2
      · interval_cases n
        · simp [gap, q55 q48, q55 q26]
        · simp [gap, q52, q27]
      have hn : 2 ≤ n := by omega
      have hl : coeff n ((2*q7*q6)*q3 gap) = 2 * ((n : ℚ) * coeff n gap) := by
        rw [coeff_mul, sum_eq_single (1,n-1)]
        · simp only [q56, coeff_derivative, show n-1+1=n by omega]
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          ring
        · rintro ⟨i,j⟩ hij hne
          have hs : i + j = n := mem_antidiagonal.mp hij
          by_cases hi : i = 0
          · subst i
            simp [coeff_zero_eq_constantCoeff, q11]
          have hic : i ≠ 1 := by
            intro he
            subst i
            exact hne (Prod.ext rfl (by omega))
          rw [coeff_derivative, ih (j+1) (by omega), zero_mul, mul_zero]
        · intro hh
          exact (hh (mem_antidiagonal.mpr (by simp; omega))).elim
      have hr : coeff n ((q6^2-2)*gap) = -2 * coeff n gap := by
        rw [coeff_mul, sum_eq_single (0,n)]
        · simp [coeff_zero_eq_constantCoeff, q11, q54]
        · rintro ⟨i,j⟩ hij hne
          have hs : i + j = n := mem_antidiagonal.mp hij
          have hi : i ≠ 0 := by
            intro he
            subst i
            exact hne (Prod.ext rfl (by omega))
          rw [ih j (by omega), mul_zero]
        · intro hh
          exact (hh (mem_antidiagonal.mpr (by simp))).elim
      have he := congrArg (coeff n) hODE
      simp only [map_add, map_zero, hl, hr] at he
      have prodzero : (2 * ((n : ℚ) - 1)) * coeff n gap = 0 := by
        linear_combination he
      have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      exact (mul_eq_zero.mp prodzero).resolve_left (by linarith)
  apply PowerSeries.ext
  intro n
  exact sub_eq_zero.mp (by simpa only [gap, map_sub] using each n)

theorem q58 (m : ℕ) : -OMA.S_oeis_a036968.a (2*m+2) =
    ∑ r ∈ range (m+1), (-1 : ℚ)^r * (r.factorial : ℚ)^2 * (q0 m r : ℚ) := by
  rw [← q33 (2*m), ← q57, q53, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro r _
  rw [← q39 m r]
  unfold q40 q37
  ring

end

end A036968

namespace A036968

open Equiv Finset

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Expansion of a permanent at the initial column. -/
theorem q59 {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ i : Fin (n+1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id, Matrix.submatrix_apply]
  · calc
      _ = A j.succ 0 * ((A.submatrix j.succ.succAbove Fin.succ).submatrix j.cycleRange id).permanent := by
        rw [Matrix.permanent, mul_sum]
        apply sum_congr rfl
        intro σ _
        simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
          Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Matrix.submatrix_apply, id_eq]
      _ = _ := by rw [Matrix.permanent_permute_cols]

/-- Expansion of a permanent at the initial row. -/
theorem q60 {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ j : Fin (n+1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, q59]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix]

/-- A permanent can be written with the permutation acting on columns. -/
theorem q61 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    A.permanent = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  rw [← Matrix.permanent_transpose A, Matrix.permanent]
  rfl

/-- Zero rows give a zero permanent. -/
theorem q62 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i : ι) (hi : ∀ j, A i j = 0) : A.permanent = 0 := by
  rw [q61]
  apply sum_eq_zero
  intro σ _
  exact prod_eq_zero (mem_univ i) (hi (σ i))

/-- The permanent of the all-one matrix is the factorial of its dimension. -/
theorem q63 (n : ℕ) :
    (Matrix.of (fun _ _ : Fin n => (1 : R))).permanent = (n.factorial : R) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- Permuting the entries independently in both index sets preserves the permanent. -/
theorem q64 {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β R) :
    (A.submatrix e e).permanent = A.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

/-- Pull a scalar from every row of a matrix. -/
theorem q65 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (f : ι → R) :
    (Matrix.of (fun i j => f i * A i j)).permanent = (∏ i, f i) * A.permanent := by
  rw [q61, q61, mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, prod_mul_distrib]

end Semiring

/-- Subtracting one row from another subtracts their individual permanents. -/
theorem q66 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i : ι) (v w : ι → ℤ) :
    (A.updateRow i (v-w)).permanent = (A.updateRow i v).permanent - (A.updateRow i w).permanent := by
  simp only [q61, ← mul_prod_erase _ _ (mem_univ i), Matrix.updateRow_self]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  have hj (q6 : ι → ℤ) : (∏ j ∈ (univ.erase i), A.updateRow i q6 j (σ j)) =
      ∏ j ∈ (univ.erase i), A j (σ j) := by
    apply prod_congr rfl
    intro j hj
    rw [Matrix.updateRow_ne (ne_of_mem_erase hj)]
  rw [hj, hj, hj, Pi.sub_apply, sub_mul]

end A036968

namespace A036968

open Finset Equiv

/-- The alternating half-line restrictions, followed by the carried all-one rows. -/
def q67 (m r i j : ℕ) : ℤ :=
  if i < 2*m then
    if i%2=0 then if r+i ≤ j then 1 else 0
    else if j < r+i then 1 else 0
  else 1

/-- Matrix with `m` alternating row pairs and `r` carried all-one rows. -/
def q68 (n m r : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => q67 m r i.val j.val

def q69 (m r : ℕ) : ℤ := (q68 (r+2*m) m r).permanent

@[simp] theorem blockPermanent_zero (r : ℕ) : q69 0 r = (r.factorial : ℤ) := by
  simpa [q69, q68, q67] using (q63 (R := ℤ) r)

private def q70 (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  q68 (r+2*m+2) (m+1) r

private def q71 (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (q70 m r).updateRow 0 (fun _ => 1)

private def q72 (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (q70 m r).updateRow 0 (fun j => if j.val<r then 1 else 0)

private theorem q73 (m r : ℕ) (j : Fin (r+2*m+2)) :
    q70 m r ⟨1, by omega⟩ j = if j.val < r+1 then 1 else 0 := by
  simp [q70, q68, q67, show 1<2*(m+1) by omega]

private theorem q74 (m r : ℕ) :
    (q70 m r).permanent = (q71 m r).permanent - (q72 m r).permanent := by
  have he : q70 m r = (q70 m r).updateRow 0
      ((fun _ => (1 : ℤ)) - (fun j : Fin (r+2*m+2) => if j.val<r then 1 else 0)) := by
    ext i j
    by_cases hi : i=0
    · subst i
      rw [Matrix.updateRow_self, Pi.sub_apply]
      by_cases hj : j.val < r
      · simp [q70, q68, q67, show 0 < 2*(m+1) by omega, hj,
          Nat.not_le_of_gt hj]
      · simp [q70, q68, q67, show 0 < 2*(m+1) by omega, hj,
          Nat.le_of_not_gt hj]
    · rw [Matrix.updateRow_ne hi]
  unfold q71 q72
  rw [← q66, ← he]

/-- Deleting a column below a given threshold lowers the threshold by one. -/
theorem q75 {n t : ℕ} (pivot : Fin (n+1)) (j : Fin n) (h : pivot.val<t) :
    (pivot.succAbove j).val < t ↔ j.val < t-1 := by
  by_cases hlt : j.castSucc < pivot
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have := Fin.lt_def.mp hlt
    simp only [Fin.val_castSucc] at this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
    simp only [Fin.val_succ]
    omega

private theorem q76 (m r q6 i x y : ℕ)
    (h : x < r+i+2 ↔ y < q6+i) : q67 (m+1) r (i+2) x = q67 m q6 i y := by
  have hr : i+2 < 2*(m+1) ↔ i < 2*m := by omega
  have hp : (i+2)%2=i%2 := by omega
  have ht : r+(i+2)=r+i+2 := by omega
  have hle : r+i+2 ≤ x ↔ q6+i ≤ y := by omega
  simp [q67, hr, hp, ht, h, hle]

private theorem q77 (n t : ℕ) (ht : t≤n) (q7 : ℤ) :
    (∑ j : Fin n, if j.val<t then q7 else 0) = (t : ℤ)*q7 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<t then q7 else 0) n, ← sum_filter]
  have hf : (range n).filter (fun j => j<t) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

private theorem q78 (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r)
    (k : Fin (r+2*m+1)) (hk : k.val<r) :
    ((q72 m r).submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove =
      q68 (r+2*m) m r := by
  ext i q7
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  unfold q72
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero _)]
  change q67 (m+1) r (i.val+2) (j.succAbove (k.succAbove q7)).val =
    q67 m r i.val q7.val
  apply q76
  have hj' : j.val<r+i.val+2 := by omega
  have hk' : k.val<r+i.val+2-1 := by omega
  rw [q75 _ _ hj', q75 _ _ hk']
  simp

private theorem q79 (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r) :
    ((q72 m r).submatrix Fin.succ j.succAbove).permanent = (r : ℤ)*q69 m r := by
  rw [q60]
  trans ∑ k : Fin (r+2*m+1), if k.val<r then q69 m r else 0
  · apply sum_congr rfl
    intro k _
    have hc : (j.succAbove k).val < r+1 ↔ k.val<r := by
      simpa using q75 j k (show j.val<r+1 by omega)
    have he : ((q72 m r).submatrix Fin.succ j.succAbove) 0 k =
        if k.val<r then 1 else 0 := by
      rw [Matrix.submatrix_apply, q72, Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      change q70 m r ⟨1, by omega⟩ (j.succAbove k) = _
      simp only [q73, hc]
    rw [he]
    split_ifs with hk
    · rw [one_mul, q78 _ _ _ hj _ hk]
      rfl
    · rw [zero_mul]
  · exact q77 _ _ (by omega) _

private theorem q80 (m r : ℕ) :
    (q72 m r).permanent = (r : ℤ)^2 * q69 m r := by
  rw [q60]
  trans ∑ j : Fin (r+2*m+2), if j.val<r then (r : ℤ)*q69 m r else 0
  · apply sum_congr rfl
    intro j _
    rw [q72, Matrix.updateRow_self]
    split_ifs with hj
    · rw [one_mul, ← q72, q79 m r j hj]
    · rw [zero_mul]
  · rw [q77 _ _ (by omega), pow_two, mul_assoc]

private def q81 (n : ℕ) : Perm (Fin (n+2)) := Equiv.swap 0 ⟨1, by omega⟩

private theorem q82 (n : ℕ) (i : Fin n) :
    q81 n i.succ.succ = i.succ.succ := by
  unfold q81
  apply swap_apply_of_ne_of_ne
  · exact Fin.succ_ne_zero _
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ] at this
    omega

private theorem q83 (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val <r+1) :
    ((((q71 m r).submatrix (q81 (r+2*m)) id).submatrix Fin.succ j.succAbove).submatrix
      (finRotate (r+2*m+1)) id) = q68 (r+2*m+1) m (r+1) := by
  ext i q7
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hi : i=Fin.last (r+2*m)
  · subst i
    rw [finRotate_last]
    change (q71 m r) (q81 (r+2*m) ⟨1, by omega⟩) (j.succAbove q7) = _
    rw [q81, swap_apply_right, q71, Matrix.updateRow_self]
    simp [q68, q67, show ¬ r+2*m<2*m by omega]
  · have hi' : i.val < r+2*m := by
      have h := i.isLt
      rw [Fin.ext_iff, Fin.val_last] at hi
      omega
    let i' : Fin (r+2*m) := ⟨i.val, hi'⟩
    have hrot : finRotate (r+2*m+1) i = i'.succ :=
      Fin.ext (by rw [coe_finRotate_of_ne_last hi]; rfl)
    rw [hrot, q82, q71,
      Matrix.updateRow_ne (Fin.succ_ne_zero _)]
    change q67 (m+1) r (i.val+2) (j.succAbove q7).val = q67 m (r+1) i.val q7.val
    apply q76
    have hc := q75 j q7 (show j.val<r+i.val+2 by omega)
    rw [show r+i.val+2-1=r+1+i.val by omega] at hc
    exact hc

private theorem q84 (m r : ℕ) :
    (q71 m r).permanent = (r+1 : ℕ) * q69 m (r+1) := by
  rw [← Matrix.permanent_permute_cols (q81 (r+2*m)) (q71 m r), q60]
  trans ∑ j : Fin (r+2*m+2), if j.val<r+1 then q69 m (r+1) else 0
  · apply sum_congr rfl
    intro j _
    rw [Matrix.submatrix_apply, id_eq]
    have he : (q71 m r) (q81 (r+2*m) 0) j = if j.val<r+1 then 1 else 0 := by
      have hne : (⟨1, by omega⟩ : Fin (r+2*m+2)) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        change (1 : ℕ) = 0 at hv
        omega
      rw [q81, swap_apply_left, q71, Matrix.updateRow_ne hne, q73]
    rw [he]
    split_ifs with hj
    · rw [one_mul, ← Matrix.permanent_permute_cols (finRotate (r+2*m+1)), q83 m r j hj]
      unfold q69
      exact congrArg (fun n => (q68 n m (r+1)).permanent) (by omega)
    · rw [zero_mul]
  · exact q77 _ _ (by omega) _

/-- Each alternating q124 either transfers one all-one row or uses two restricted columns. -/
theorem q85 (m r : ℕ) :
    q69 (m+1) r = (r+1 : ℕ)*q69 m (r+1) - (r : ℤ)^2 * q69 m r := by
  change (q70 m r).permanent = _
  rw [q74, q84, q80]

end A036968

namespace A036968

open Finset

/-- The floor matrix in the statement, written with zero-based indices. -/
def q86 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (2*((i : ℤ)+1)-((j : ℤ)+1))/(n : ℤ)

theorem q87 (m : ℕ) (hm : 0 < m) :
    (q86 (2*m)).permanent = 0 := by
  apply q62 _ (⟨m-1, by omega⟩ : Fin (2*m))
  intro j
  change (2*((((m-1 : ℕ) : ℤ))+1)-((j.val : ℤ)+1))/((2*m : ℕ) : ℤ) = 0
  have hj := j.isLt
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private def q88 (m i : ℕ) : ℤ := if i < m then -1 else 1

private def q89 (m : ℕ) : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℤ :=
  Matrix.of fun i j => q88 m i.val * q86 (2*m+1) i j

private theorem q90 {m : ℕ} (i j : Fin (2*m+1)) (hi : i.val < m) :
    q89 m i j = if 2*i.val+1 < j.val then 1 else 0 := by
  have hj := j.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change q88 m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [q88, if_pos hi]
  split_ifs with h
  · rw [show (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) = -1 from
      (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [neg_one_mul]; omega)]
    decide
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), mul_zero]

private theorem q91 {m : ℕ} (i j : Fin (2*m+1)) (hi : m ≤ i.val) :
    q89 m i j = if 2*m+j.val ≤ 2*i.val then 1 else 0 := by
  have hj := j.isLt
  have hi' := i.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change q88 m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [q88, if_neg (Nat.not_lt.mpr hi), one_mul]
  split_ifs with h
  · exact (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [one_mul]; omega)
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem q92 (m : ℕ) :
    (q86 (2*m+1)).permanent = (-1 : ℤ)^m * (q89 m).permanent := by
  have he : q86 (2*m+1) = Matrix.of (fun i j =>
      q88 m i.val * q89 m i j) := by
    ext i j
    change q86 (2*m+1) i j = q88 m i.val *
      (q88 m i.val * q86 (2*m+1) i j)
    by_cases h : i.val < m <;> simp [q88,h]
  rw [he, q65, Fin.prod_univ_eq_prod_range (q88 m)]
  simp only [q88]
  have hfilter : (range (2*m+1)).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← prod_filter, hfilter, prod_const, card_range]

/-- Move the two forced rows to the front, and interleave the remaining two row types. -/
private def q93 (k i : ℕ) : ℕ :=
  if i=0 then k
  else if i=1 then k+1
  else if i-2 < 2*k then
    if (i-2)%2=0 then (i-2)/2 else k+2+(i-2)/2
  else 2*k+2

private def q94 (k : ℕ) (i : Fin (2*k+3)) : Fin (2*k+3) :=
  ⟨q93 k i.val, by have := i.isLt; unfold q93; split_ifs <;> omega⟩

private theorem q95 (k : ℕ) : Function.Injective (q94 k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  change q93 k i.val = q93 k j.val at he
  unfold q93 at he
  split_ifs at he <;> omega

private noncomputable def q96 (k : ℕ) : Equiv.Perm (Fin (2*k+3)) :=
  Equiv.ofBijective (q94 k) (Finite.injective_iff_bijective.mp (q95 k))

private noncomputable def q97 (k : ℕ) :
    Matrix (Fin (2*k+3)) (Fin (2*k+3)) ℤ :=
  (q89 (k+1)).submatrix (q96 k) id

private theorem q98 (k : ℕ) (i j : Fin (2*k+3)) :
    q97 k i j = q89 (k+1) (q94 k i) j := rfl

private theorem q99 {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1))
    (h : ∀ j, A 0 j = if j=p then 1 else 0) :
    A.permanent = (A.submatrix Fin.succ p.succAbove).permanent := by
  rw [q60, sum_eq_single p]
  · rw [h, if_pos rfl, one_mul]
  · intro j _ hj
    rw [h, if_neg hj, zero_mul]
  · simp

private theorem q100 (k : ℕ) (j : Fin (2*k+3)) :
    q97 k 0 j = if j=Fin.last (2*k+2) then 1 else 0 := by
  rw [q98, q90 _ _ (by simp [q94, q93])]
  have hj := j.isLt
  have ht : 2*(q94 k 0).val+1 < j.val ↔ j=Fin.last (2*k+2) := by
    rw [Fin.ext_iff]
    simp [q94, q93]
    omega
  simp only [ht]

private theorem q101 (k : ℕ) (j : Fin (2*k+2)) :
    ((q97 k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove) 0 j =
      if j=0 then 1 else 0 := by
  rw [Matrix.submatrix_apply, Fin.succAbove_last, q98,
    q91 _ _ (by simp [q94, q93])]
  have ht : 2*(k+1)+j.castSucc.val ≤ 2*(q94 k (0 : Fin (2*k+2)).succ).val ↔ j=0 := by
    rw [Fin.ext_iff]
    simp [q94, q93]
  simp only [ht]

private theorem q102 (k : ℕ) :
    (((q97 k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove).submatrix
      Fin.succ (0 : Fin (2*k+2)).succAbove) = q68 (2*k+1) k 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, q98]
  change q89 (k+1) (q94 k i.succ.succ) j.succ.castSucc = q67 k 1 i.val j.val
  have hi := i.isLt
  have hj := j.isLt
  have hv : (q94 k i.succ.succ).val =
      if i.val < 2*k then if i.val%2=0 then i.val/2 else k+2+i.val/2 else 2*k+2 := by
    simp [q94, q93]
  by_cases he : i.val<2*k
  · by_cases hp : i.val%2=0
    · simp only [he, hp, if_true] at hv
      rw [q90 _ _ (by omega)]
      simp only [q67, he, hp, if_true, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(i.val/2)+1 < j.val+1 ↔ 1+i.val ≤ j.val := by omega
      simp only [ht]
    · simp only [he, hp, if_true, if_false] at hv
      rw [q91 _ _ (by omega)]
      simp only [q67, he, hp, if_true, if_false, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(k+1)+(j.val+1) ≤ 2*(k+2+i.val/2) ↔ j.val<1+i.val := by omega
      simp only [ht]
  · rw [if_neg he] at hv
    rw [q91 _ _ (by omega)]
    simp only [q67, he, if_false, hv, Fin.val_castSucc, Fin.val_succ]
    exact if_pos (by omega)

theorem q103 (m : ℕ) :
    (q86 (2*m+1)).permanent = (-1 : ℤ)^m * q69 m 0 := by
  cases m with
  | zero =>
    change (q86 1).permanent = (-1 : ℤ)^0 * q69 0 0
    rw [Matrix.permanent_unique, pow_zero, one_mul, blockPermanent_zero]
    decide
  | succ k =>
    rw [q92]
    congr 1
    rw [← Matrix.permanent_permute_cols (q96 k) (q89 (k+1))]
    change (q97 k).permanent = _
    rw [q99 _ (Fin.last (2*k+2)) (q100 k),
      q99 _ (0 : Fin (2*k+2)) (q101 k), q102,
      q85]
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero]
    exact congrArg (fun n => (q68 n k 1).permanent) (by omega)

end A036968

namespace A036968

open Finset

private def q104 (m r : ℕ) : ℤ :=
  (-1 : ℤ)^r * (r.factorial : ℤ) * (q0 m r : ℤ)

private theorem q105 (m r : ℕ) :
    q104 (m+1) (r+1) =
      ((r+1 : ℕ) : ℤ)^2 * q104 m (r+1) -
        ((r+1 : ℕ) : ℤ) * q104 m r := by
  simp only [q104, q0, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.factorial_succ, pow_succ, Nat.cast_one]
  ring

private theorem q106 {m r : ℕ} (h : m<r) : q104 m r = 0 := by
  simp [q104, q1 h]

private theorem q107 (m d : ℕ) :
    (∑ r ∈ range (d+2), q104 (d+1) r * q69 m r) =
      -(∑ r ∈ range (d+1), q104 d r * q69 (m+1) r) := by
  rw [sum_range_succ' _ (d+1)]
  have hz : q104 (d+1) 0 = 0 := by simp [q104, q0]
  simp only [hz, zero_mul, add_zero, q105, sub_mul, sum_sub_distrib]
  have hshift :
      (∑ r ∈ range (d+1), ((r+1 : ℕ) : ℤ)^2 * q104 d (r+1) *
        q69 m (r+1)) =
      ∑ r ∈ range (d+1), (r : ℤ)^2 * q104 d r * q69 m r := by
    let f (r : ℕ) : ℤ := (r : ℤ)^2 * q104 d r * q69 m r
    change (∑ r ∈ range (d+1), f (r+1)) = ∑ r ∈ range (d+1), f r
    have h0 : f 0 = 0 := by simp [f]
    have hlast : f (d+1) = 0 := by simp [f, q106 (Nat.lt_succ_self _)]
    calc
      _ = (∑ r ∈ range (d+1), f (r+1)) + f 0 := by rw [h0, add_zero]
      _ = ∑ r ∈ range (d+2), f r := (sum_range_succ' f (d+1)).symm
      _ = _ := by rw [sum_range_succ, hlast, add_zero]
  rw [hshift, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro r _
  rw [q85]
  ring

private theorem q108 (m d : ℕ) :
    (∑ r ∈ range (d+1), q104 d r * q69 m r) =
      (-1 : ℤ)^d * q69 (m+d) 0 := by
  induction d generalizing m with
  | zero => simp [q104, q0]
  | succ d ih =>
    rw [q107, ih, pow_succ, show m+1+d=m+(d+1) by omega]
    ring

theorem q109 (m : ℕ) :
    (-1 : ℤ)^m * q69 m 0 =
      ∑ r ∈ range (m+1), (-1 : ℤ)^r * (r.factorial : ℤ)^2 * (q0 m r : ℤ) := by
  calc
    _ = ∑ r ∈ range (m+1), q104 m r * q69 0 r := by
      simpa only [Nat.zero_add] using (q108 0 m).symm
    _ = _ := ?_
  simp only [blockPermanent_zero, q104]
  apply sum_congr rfl
  intro r _
  ring

end A036968

namespace A036968

open Finset

theorem q110 (m : ℕ) :
    (q86 (2*m+1)).permanent =
      ∑ r ∈ range (m+1), (-1 : ℤ)^r * (r.factorial : ℤ)^2 * (q0 m r : ℤ) := by
  rw [q103, q109]

end A036968

open OMA.S_oeis_a036968 A036968

theorem OMA.root : type_of% @OMA.S_oeis_a036968.main := by
  intro n hn
  change -a (n + 1) = ((q86 n).permanent : ℚ)
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    have h : n = 2 * m := by omega
    subst n
    rw [h] at hn ⊢
    rw [q87 m (by omega), Int.cast_zero]
    have hb : bernoulli (2*m+1) = 0 := bernoulli_eq_zero_of_odd ⟨m, by omega⟩ (by omega)
    simp [a, hb]
  · obtain ⟨m, hm⟩ := ho
    subst n
    rw [show 2*m+1+1=2*m+2 by omega, q58, q110]
    push_cast
    rfl

section A036968_H2

open Finset OMA.S_oeis_a036968

namespace Gen

theorem q111 : a 0 = 0 := by simp [a]

theorem q112 : a 1 = 1 := by unfold a; rw [bernoulli_one]; norm_num

theorem q113 : a 2 = -1 := by unfold a; rw [bernoulli_two]; norm_num

theorem q114 (n : ℕ) : a (2 * n + 3) = 0 := by
  unfold a
  rw [bernoulli_eq_zero_of_odd ⟨n + 1, by ring⟩ (by omega), mul_zero]

theorem q115 : (PowerSeries.mk fun n => a n / (n.factorial : ℚ)) * (PowerSeries.exp ℚ + 1)
    = PowerSeries.X + PowerSeries.X := by
  have hB : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hR : PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)
      = PowerSeries.X + PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) hB
    have he : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 := by
      have h2 := PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2
      rw [h2]; norm_num
    rw [map_mul, map_sub, he, map_one] at h
    rw [h]
    ext n
    rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_X]
    split_ifs with hn
    · subst hn; norm_num
    · simp
  have hG : (PowerSeries.mk fun n => a n / (n.factorial : ℚ)) = bernoulliPowerSeries ℚ + bernoulliPowerSeries ℚ
      - (PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) := by
    ext n
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, bernoulliPowerSeries, a]
    ring
  have hne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_exp] at h1
  apply mul_right_cancel₀ hne
  rw [hG]
  calc _ = (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1)
        + (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1)
        - (PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)
          + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1)) := by ring
    _ = _ := by rw [hB, hR]; ring

theorem q116 (n : ℕ) (hn : 2 ≤ n) :
    ∑ l ∈ range (n + 1), (n.choose l : ℚ) * a l = - a n := by
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have e : PowerSeries.coeff n ((PowerSeries.mk fun n => a n / (n.factorial : ℚ)) * PowerSeries.exp ℚ)
      = (∑ l ∈ range (n + 1), (n.choose l : ℚ) * a l) / (n.factorial : ℚ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl2 : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 : ((n - l).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (l.factorial : ℚ) ≠ 0 := by positivity
    simp [PowerSeries.coeff_exp, Nat.cast_choose ℚ hl2]
    field_simp
  have h := congrArg (PowerSeries.coeff n) q115
  rw [mul_add, mul_one, map_add, e, map_add, PowerSeries.coeff_X, if_neg (by omega), add_zero,
    PowerSeries.coeff_mk, ← add_div, div_eq_zero_iff] at h
  rcases h with h | h
  · linarith
  · exact absurd h hf

def q117 : ℕ → ℕ → ℚ
  | i, 0 => a i
  | i, j + 1 => q117 i j + q117 (i + 1) j

theorem q118 (i : ℕ) : q117 i 0 = a i := by rw [q117]

theorem q119 (i j : ℕ) : q117 i (j + 1) = q117 i j + q117 (i + 1) j := by rw [q117]

theorem q120 : ∀ j i : ℕ, q117 i j = ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + l) := by
  intro j
  induction j with
  | zero => intro i; simp [q117]
  | succ j ih =>
    intro i
    have h1 : ∑ l ∈ range (j + 1 + 1), ((j + 1).choose l : ℚ) * a (i + l)
        = ∑ l ∈ range (j + 1), (((j.choose l : ℚ) + (j.choose (l + 1) : ℚ)) * a (i + (l + 1))) + a i := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Nat.choose_succ_succ']; push_cast; ring
      · simp
    have h2 : ∑ l ∈ range (j + 1), (j.choose (l + 1) : ℚ) * a (i + (l + 1))
        = ∑ l ∈ range j, (j.choose (l + 1) : ℚ) * a (i + (l + 1)) := by
      rw [Finset.sum_range_succ]; simp [Nat.choose_succ_self]
    have h3 : ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + l)
        = ∑ l ∈ range j, (j.choose (l + 1) : ℚ) * a (i + (l + 1)) + a i := by
      rw [Finset.sum_range_succ']; simp
    have h4 : ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + 1 + l)
        = ∑ l ∈ range (j + 1), (j.choose l : ℚ) * a (i + (l + 1)) :=
      Finset.sum_congr rfl fun l _ => by rw [show i + 1 + l = i + (l + 1) by ring]
    rw [q119, ih, ih, h1, h3, h4, ← h2]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

theorem q121 (n : ℕ) (hn : 2 ≤ n) : q117 0 n = - a n := by
  rw [q120]; simpa using q116 n hn

theorem q122 (n : ℕ) : ∑ p ∈ antidiagonal n, q117 p.2 p.1 = q117 0 (n + 1) - q117 (n + 1) 0 := by
  have h1 := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => q117 p.2 p.1) (n := n)
  have h2 := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => q117 p.2 p.1) (n := n)
  have h3 : ∀ p : ℕ × ℕ, q117 p.2 (p.1 + 1) = q117 p.2 p.1 + q117 (p.2 + 1) p.1 := fun p => q119 _ _
  dsimp only at h1 h2
  simp only [h3, Finset.sum_add_distrib] at h1
  linarith

theorem q123 : ∀ n : ℕ, ∑ p ∈ antidiagonal n, (-1 : ℚ) ^ p.1 * q117 p.2 p.1 = 0 := by
  intro n
  induction n with
  | zero => simp [q117, q111]
  | succ n ih =>
    have h1 := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => (-1 : ℚ) ^ p.1 * q117 p.2 p.1) (n := n)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => (-1 : ℚ) ^ p.1 * q117 p.2 p.1) (n := n)
    have h3 : ∀ p : ℕ × ℕ, (-1 : ℚ) ^ (p.1 + 1) * q117 p.2 (p.1 + 1)
        = -((-1 : ℚ) ^ p.1 * q117 p.2 p.1) - (-1 : ℚ) ^ p.1 * q117 (p.2 + 1) p.1 := fun p => by
      rw [q119, pow_succ]; ring
    dsimp only at h1 h2
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ih, pow_zero, one_mul] at h1
    have hz : q117 (n + 1) 0 + (-1 : ℚ) ^ (n + 1) * q117 0 (n + 1) = 0 := by
      rcases n with _ | n
      · simp [q117, q111, q112]
      · rw [q121 _ (by omega), q118]
        rcases Nat.even_or_odd (n + 1 + 1) with he | ho
        · rw [he.neg_one_pow]; ring
        · obtain ⟨k, hk⟩ := ho
          have e : n + 1 + 1 = 2 * (k - 1) + 3 := by omega
          rw [e, q114]; ring
    linarith

theorem q124 {R : Type*} [CommRing R] (g : ℕ → R) (M : ℕ) :
    ∑ k ∈ range (2 * M), g k = ∑ l ∈ range M, (g (2 * l) + g (2 * l + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem q125 (m : ℕ) : ∑ l ∈ range (m + 1), q117 (2 * m + 2 - 2 * l) (2 * l + 1) = - a (2 * m + 4) := by
  have conv : ∀ f : ℕ × ℕ → ℚ, ∑ p ∈ antidiagonal (2 * m + 3), f p
      = ∑ l ∈ range (m + 2), (f (2 * l, 2 * m + 3 - 2 * l) + f (2 * l + 1, 2 * m + 3 - (2 * l + 1))) := fun f => by
    have h := q124 (fun k => f (k, 2 * m + 3 - k)) (m + 2)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show 2 * (m + 2) = (2 * m + 3) + 1 by ring] at h
    exact h
  have hA := q122 (2 * m + 3)
  have hAlt := q123 (2 * m + 3)
  rw [conv] at hA hAlt
  rw [show 2 * m + 3 + 1 = 2 * m + 4 by ring, q121 _ (by omega), q118] at hA
  have h3 : ∀ l : ℕ, (-1 : ℚ) ^ (2 * l) = 1 := fun l => by simp
  have h4 : ∀ l : ℕ, (-1 : ℚ) ^ (2 * l + 1) = -1 := fun l => by rw [pow_succ, h3]; ring
  simp only [h3, h4, Finset.sum_add_distrib, one_mul, neg_one_mul, Finset.sum_neg_distrib] at hA hAlt
  have hO : ∑ l ∈ range (m + 2), q117 (2 * m + 3 - (2 * l + 1)) (2 * l + 1)
      = ∑ l ∈ range (m + 1), q117 (2 * m + 2 - 2 * l) (2 * l + 1) := by
    rw [Finset.sum_range_succ, show 2 * m + 3 - (2 * (m + 1) + 1) = 0 by omega, q121 _ (by omega),
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring, q114, neg_zero, add_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [show 2 * m + 3 - (2 * l + 1) = 2 * m + 2 - 2 * l by omega]
  rw [← hO]; linarith

theorem q126 (N : ℕ) : ∀ k : ℕ, k ≤ N + 1 →
    q117 (N + 1 - k) (k + 1) = q117 (N + 1) 1 + ∑ i ∈ range k, q117 (N - i) (i + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega), show N + 1 - (k + 1) = N - k by omega,
      show N + 1 - k = N - k + 1 by omega, q119 (N - k) (k + 1)]
    ring

theorem q127 (i : ℕ) : q117 i 1 = a i + a (i + 1) := by simp [q117]

def q128 (m : ℕ) (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if k % 2 = 0 then q128 m r k + ∑ i ∈ Icc k (2 * m + 1), r i
      else q128 m r k - ∑ i ∈ Icc 1 (k - 1), r i

def q129 : ℕ → ℕ → ℤ
  | 0 => fun k => if k = 1 then 1 else 0
  | m + 1 => q128 m (q129 m)

theorem q130 (m : ℕ) : q129 m 0 = 0 := by cases m <;> simp [q129, q128]

theorem q131 (m k : ℕ) : q129 (m + 1) (k + 1) =
    if k % 2 = 0 then q129 (m + 1) k + ∑ i ∈ Icc k (2 * m + 1), q129 m i
      else q129 (m + 1) k - ∑ i ∈ Icc 1 (k - 1), q129 m i := by rfl

theorem q132 (f : ℕ → ℤ) (p q : ℕ) (h : p ≤ q + 1) :
    ∑ i ∈ Icc p q, f i = ∑ i ∈ range (q + 1), f i - ∑ i ∈ range p, f i := by
  have e : Icc p q = Ico p (q + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sub f h]

def q133 (m k : ℕ) : ℤ := ∑ i ∈ range k, q129 m i

theorem q134 (m j : ℕ) (h : j ≤ m + 1) :
    q129 (m + 1) (2 * j + 1) = q129 (m + 1) (2 * j) + q133 m (2 * m + 2) - q133 m (2 * j) := by
  rw [q131, if_pos (by omega), q132 _ _ _ (by omega), show 2 * m + 1 + 1 = 2 * m + 2 from rfl]
  unfold q133
  ring

theorem q135 (m j : ℕ) : q129 (m + 1) (2 * j + 2) = q129 (m + 1) (2 * j + 1) - q133 m (2 * j + 1) := by
  rw [show 2 * j + 2 = 2 * j + 1 + 1 from rfl, q131, if_neg (by omega), Nat.add_sub_cancel,
    q132 _ _ _ (by omega), Finset.sum_range_one, q130, sub_zero]
  unfold q133
  ring

theorem q136 (m k : ℕ) (h : k ≤ 2 * m + 1) :
    q129 (m + 1) (k + 2) = q129 (m + 1) k + q133 m (2 * m + 2) - q133 m k - q133 m (k + 1) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [q135, q134 m j (by omega)]
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 from rfl, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
      q134 m (j + 1) (by omega), show 2 * (j + 1) = 2 * j + 2 by ring, q135]
    ring

theorem q137 (m : ℕ) : ∀ k : ℕ, q133 m k + q133 m (k + 1) = ∑ i ∈ range k, (q129 m i + q129 m (i + 1)) := by
  intro k
  induction k with
  | zero => simp [q133, q130]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold q133
    simp only [Finset.sum_range_succ]
    ring

theorem q138 (m : ℕ) (ih : ∀ k : ℕ, k ≤ 2 * m →
    ((q129 m k + q129 m (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1) * q117 (2 * m + 2 - k) (k + 1)) :
    ((q133 m (2 * m + 2) : ℤ) : ℚ) = (-1) ^ m * a (2 * m + 4) := by
  have e : ∀ l ∈ range (m + 1), ((q129 m (2 * l) : ℚ) + (q129 m (2 * l + 1) : ℚ))
      = (-1) ^ (m + 1) * q117 (2 * m + 2 - 2 * l) (2 * l + 1) := fun l hl => by
    have h := ih (2 * l) (by have := Finset.mem_range.mp hl; omega)
    push_cast at h
    exact h
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]
  unfold q133
  rw [q124]
  push_cast
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, q125]
  ring

theorem q139 : ∀ m k : ℕ, k ≤ 2 * m →
    ((q129 m k + q129 m (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1) * q117 (2 * m + 2 - k) (k + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    show ((q129 0 0 + q129 0 1 : ℤ) : ℚ) = (-1) ^ (0 + 1) * q117 2 1
    have e0 : q129 0 0 = 0 := q130 0
    have e1 : q129 0 1 = 1 := by simp [q129]
    rw [e0, e1, q127, q113, show a (2 + 1) = 0 from q114 0]
    norm_num
  | succ m ih =>
    have hS := q138 m ih
    have hstep : ∀ k : ℕ, k ≤ 2 * m + 1 →
        ((q129 (m + 1) (k + 1) + q129 (m + 1) (k + 1 + 1) : ℤ) : ℚ)
          - ((q129 (m + 1) k + q129 (m + 1) (k + 1) : ℤ) : ℚ)
          = (-1) ^ (m + 1 + 1) * q117 (2 * m + 3 - k) (k + 1) := by
      intro k hk
      have h1 := q136 m k hk
      have h2 := q137 m k
      have h1q : ((q129 (m + 1) (k + 1 + 1) : ℤ) : ℚ) = (q129 (m + 1) k : ℚ) + (q133 m (2 * m + 2) : ℚ)
          - ((q133 m k : ℚ) + (q133 m (k + 1) : ℚ)) := by
        rw [show k + 1 + 1 = k + 2 from rfl, h1]; push_cast; ring
      have h2q : (q133 m k : ℚ) + (q133 m (k + 1) : ℚ)
          = ((∑ i ∈ range k, (q129 m i + q129 m (i + 1)) : ℤ) : ℚ) := by
        rw [← h2, Int.cast_add]
      have h3 : ((∑ i ∈ range k, (q129 m i + q129 m (i + 1)) : ℤ) : ℚ)
          = (-1) ^ (m + 1) * ∑ i ∈ range k, q117 (2 * m + 2 - i) (i + 1) := by
        rw [Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => ih i (by have := Finset.mem_range.mp hi; omega)
      have h4 := q126 (2 * m + 2) k (by omega)
      rw [show 2 * m + 2 + 1 - k = 2 * m + 3 - k by omega, show 2 * m + 2 + 1 = 2 * m + 3 by ring,
        q127 (2 * m + 3), q114 m, show 2 * m + 3 + 1 = 2 * m + 4 by ring] at h4
      push_cast
      linear_combination h1q - h2q - h3 + hS - (-1) ^ m * h4
    have key : ∀ k : ℕ, k ≤ 2 * m + 2 →
        ((q129 (m + 1) k + q129 (m + 1) (k + 1) : ℤ) : ℚ) = (-1) ^ (m + 1 + 1) * q117 (2 * m + 4 - k) (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        show ((q129 (m + 1) 0 + q129 (m + 1) 1 : ℤ) : ℚ) = (-1) ^ (m + 1 + 1) * q117 (2 * m + 4) 1
        have h : q129 (m + 1) 1 = q133 m (2 * m + 2) := by
          have h0 := q134 m 0 (by omega)
          simpa [q130, q133] using h0
        rw [q130, zero_add, h, hS, q127, show 2 * m + 4 + 1 = 2 * (m + 1) + 3 by ring, q114]
        ring
      | succ k ihk =>
        intro hk
        have h5 := hstep k (by omega)
        have h6 := ihk (by omega)
        have h7 : q117 (2 * m + 4 - (k + 1)) (k + 1 + 1)
            = q117 (2 * m + 3 - k) (k + 1) + q117 (2 * m + 4 - k) (k + 1) := by
          rw [q119, show 2 * m + 4 - (k + 1) = 2 * m + 3 - k by omega,
            show 2 * m + 3 - k + 1 = 2 * m + 4 - k by omega]
        rw [h7]
        push_cast at h5 h6 ⊢
        linear_combination h5 + h6
    intro k hk
    rw [show 2 * (m + 1) + 2 - k = 2 * m + 4 - k by omega]
    exact key k (by omega)

theorem q140 : OMA.R_oeis_a036968_R1.H2 := by
  refine ⟨q129, q130, by simp [q129], ?_, ?_, ?_⟩
  · intro m j _
    rw [q131 m (2 * j), if_pos (by omega)]
  · intro m j _
    rw [show 2 * j + 2 = 2 * j + 1 + 1 from rfl, q131 m (2 * j + 1), if_neg (by omega),
      Nat.add_sub_cancel]
  · intro m
    have h := q138 m (q139 m)
    have e : (∑ k ∈ Icc 1 (2 * m + 1), q129 m k) = ∑ i ∈ range (2 * m + 1 + 1), q129 m i := by
      rw [q132 _ _ _ (by omega), Finset.sum_range_one, q130, sub_zero]
    have e2 : q133 m (2 * m + 2) = ∑ i ∈ range (2 * m + 1 + 1), q129 m i := rfl
    rw [e, ← e2, h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]

end Gen

private theorem q141 : OMA.R_oeis_a036968_R1.H2 := Gen.q140

end A036968_H2

namespace A036968Uniq

private lemma q142 {K1 K2 : ℕ → ℕ → ℤ}
    (h10 : ∀ m, K1 m 0 = 0) (h11 : K1 0 1 = 1)
    (h1odd : ∀ m j, j ≤ m + 1 → K1 (m + 1) (2 * j + 1) =
      K1 (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K1 m i)
    (h1even : ∀ m j, j ≤ m → K1 (m + 1) (2 * j + 2) =
      K1 (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K1 m i)
    (h20 : ∀ m, K2 m 0 = 0) (h21 : K2 0 1 = 1)
    (h2odd : ∀ m j, j ≤ m + 1 → K2 (m + 1) (2 * j + 1) =
      K2 (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K2 m i)
    (h2even : ∀ m j, j ≤ m → K2 (m + 1) (2 * j + 2) =
      K2 (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K2 m i) :
    ∀ m k, k ≤ 2 * m + 1 → K1 m k = K2 m k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    interval_cases k
    · exact (h10 0).trans (h20 0).symm
    · exact h11.trans h21.symm
  | succ m ih =>
    intro k hk
    induction k with
    | zero => exact (h10 (m + 1)).trans (h20 (m + 1)).symm
    | succ k ihk =>
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ m + 1 := by omega
        have heq1 : j + j + 1 = 2 * j + 1 := by omega
        have heq2 : j + j = 2 * j := by omega
        rw [heq1, h1odd m j hj, h2odd m j hj, ← heq2, ihk (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        exact ih i (Finset.mem_Icc.mp hi).2
      · have hj : j ≤ m := by omega
        have heq1 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
        rw [heq1, h1even m j hj, h2even m j hj, ihk (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        exact ih i (le_trans (Finset.mem_Icc.mp hi).2 (by omega))

end A036968Uniq

theorem OMA.solution : OMA.R_oeis_a036968_R1.H1 := by
  intro q43 hK0 hK1 hKodd hKeven m
  obtain ⟨K0, h00, h01, h0odd, h0even, h0a⟩ := q141
  have hsum : ∑ k ∈ Finset.Icc 1 (2 * m + 1), q43 m k =
      ∑ k ∈ Finset.Icc 1 (2 * m + 1), K0 m k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact A036968Uniq.q142 hK0 hK1 hKodd hKeven h00 h01 h0odd h0even m k (Finset.mem_Icc.mp hk).2
  have hperm := OMA.root (2 * m + 3) (by omega)
  have hcast : ((OMA.S_oeis_a036968.M (2 * m + 3)).permanent : ℚ) =
      (((-1 : ℤ) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (2 * m + 1), q43 m k : ℤ) : ℚ) := by
    rw [← hperm, show 2 * m + 3 + 1 = 2 * m + 4 by omega, h0a m, hsum]
    push_cast
    rw [pow_succ]
    ring
  exact Int.cast_injective hcast
