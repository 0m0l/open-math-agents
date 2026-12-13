import OMAStatements.S_mo_243820

open MeasureTheory Set Filter FourierTransform Convolution
open scoped BigOperators Topology

noncomputable section

namespace OMA.Mo243820

open Polynomial

private def primitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun k a ↦ monomial (k + 1) (a / (k + 1 : ℝ))

private lemma primitive_zero (p : ℝ[X]) : (primitive p).eval 0 = 0 := by
  simp [primitive, Polynomial.sum, Polynomial.eval_finsetSum, eval_monomial]

private lemma primitive_deriv (p : ℝ[X]) : (primitive p).derivative = p := by
  unfold primitive
  rw [Polynomial.sum, map_sum]
  conv_rhs => rw [← p.sum_monomial_eq, Polynomial.sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [derivative_monomial, Nat.add_sub_cancel]
  push_cast
  congr 1
  field_simp

/-- The tail polynomials have constant term one and satisfy
`P'_(n+1) + P'_n = 2 P_n`. -/
private def P : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 1 + primitive (C 2 * P n - (P n).derivative)

private lemma P_zero (n : ℕ) : (P n).eval 0 = 1 := by
  cases n <;> simp [P, primitive_zero]

private lemma P_deriv (n : ℕ) :
    (P (n+1)).derivative + (P n).derivative = C 2 * P n := by
  simp [P, primitive_deriv]

private def H (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (Int.castRingHom ℝ)

private lemma H_zero : H 0 = 1 := by simp [H]

private lemma H_succ (n : ℕ) : H (n + 1) = X * H n - (H n).derivative := by
  unfold H
  rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.derivative_map]

private lemma H_deriv (n : ℕ) : (H (n+1)).derivative = C (n+1 : ℝ) * H n := by
  induction n with
  | zero => simp [H_succ, H_zero]
  | succ n ih =>
    calc
      (H (n+2)).derivative = H (n+1) + C (n+1 : ℝ) * (X * H n - (H n).derivative) := by
        conv_lhs => rw [H_succ]
        rw [derivative_sub, derivative_mul, derivative_X, one_mul, ih, derivative_mul,
          derivative_C, zero_mul, zero_add]
        ring
      _ = _ := by
        rw [← H_succ]
        push_cast
        change H (n+1) + C (n+1 : ℝ) * H (n+1) = C ((n+1 : ℝ) + 1) * H (n+1)
        rw [map_add (C : ℝ →+* ℝ[X]) (n+1 : ℝ) 1, map_one, add_mul, one_mul, add_comm]

/-- The normalized Hermite squares satisfy the tail recurrence after
the substitution `s = u²/2`. -/
private def D (n : ℕ) : ℝ[X] := C ((n.factorial : ℝ)⁻¹) * H n ^ 2

private lemma D_deriv_prod (n : ℕ) :
    (D (n+1)).derivative = C (2 / (n.factorial : ℝ)) * H (n+1) * H n := by
  rw [D, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, H_deriv,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hc : C (((n + 1 : ℝ) * (n.factorial : ℝ))⁻¹) * C 2 * C (n + 1 : ℝ) =
      C (2 / (n.factorial : ℝ)) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hc]
  ring

private lemma D_deriv (n : ℕ) :
    (D (n+1)).derivative + (D n).derivative = C 2 * X * D n := by
  cases n with
  | zero => norm_num [D, H_succ, H_zero, ← map_add]
  | succ n =>
    rw [D_deriv_prod, D_deriv_prod]
    have hc : C (2 / (n.factorial : ℝ)) =
        C (2 / ((n+1).factorial : ℝ)) * C (n+1 : ℝ) := by
      rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      congr 1
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hc, show H (n+1+1) = X * H (n+1) - C (n+1 : ℝ) * H n by
      rw [H_succ, H_deriv], D]
    have hh : C (2 / ((n+1).factorial : ℝ)) = C 2 * C (((n+1).factorial : ℝ)⁻¹) := by
      rw [← map_mul, div_eq_mul_inv]
    rw [hh]
    ring

private def A : PowerSeries ℝ := PowerSeries.mk fun n ↦ (D n).eval 0

private lemma A_nonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n A := by
  simp only [A, PowerSeries.coeff_mk, D, eval_mul, eval_C, eval_pow]
  positivity

private lemma A_zero : PowerSeries.coeff 0 A = 1 := by
  simp [A, D, H_zero]

private lemma A_one : PowerSeries.coeff 1 A = 0 := by
  simp [A, D, H_succ, H_zero]

private lemma A_recur (n : ℕ) :
    (n + 2 : ℝ) * PowerSeries.coeff (n+2) A =
      (n + 1 : ℝ) * PowerSeries.coeff n A := by
  have he : (H (n+2)).eval 0 = -(n+1 : ℝ) * (H n).eval 0 := by
    rw [show n+2 = (n+1)+1 by omega, H_succ, H_deriv]
    simp
    ring
  simp only [A, PowerSeries.coeff_mk, D, eval_mul, eval_C, eval_pow, he]
  rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hm : (n + 1 + 1 : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma A_deriv :
    (1 - PowerSeries.X ^ 2) * PowerSeries.derivative ℝ A = PowerSeries.X * A := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, mul_comm
    (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp [A_one]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero => have h := A_recur 0; norm_num at h ⊢; linarith
    | succ n =>
      rw [if_pos (by omega), show n.succ.succ - 2 = n by omega,
        PowerSeries.coeff_derivative]
      push_cast
      have h := A_recur (n+1)
      push_cast at h
      linarith

private def W : PowerSeries ℝ := (1 + PowerSeries.X) * A

private lemma W_succ (n : ℕ) :
    PowerSeries.coeff (n+1) W = PowerSeries.coeff (n+1) A + PowerSeries.coeff n A := by
  simp [W, add_mul, PowerSeries.coeff_succ_X_mul]

private lemma W_zero : PowerSeries.coeff 0 W = 1 := by
  simp [W, A, D, H_zero]

private lemma W_pos (n : ℕ) : 0 < PowerSeries.coeff n W := by
  have he (k : ℕ) : 0 < PowerSeries.coeff (2*k) A := by
    induction k with
    | zero => simp [A_zero]
    | succ k ih =>
      rw [show 2 * (k+1) = 2*k+2 by omega]
      have h := A_recur (2*k)
      have h₁ : 0 < ((2*k : ℕ) : ℝ) + 1 := by positivity
      have h₂ : 0 < ((2*k : ℕ) : ℝ) + 2 := by positivity
      apply pos_of_mul_pos_left (b := ((2*k : ℕ) : ℝ) + 2) _ h₂.le
      rw [mul_comm, h]
      exact mul_pos h₁ ih
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero => simp [hk, W_zero]
    | succ k =>
      rw [show n = (2*k+1)+1 by omega, W_succ]
      apply add_pos_of_pos_of_nonneg _ (A_nonneg _)
      rw [show (2*k+1)+1 = 2*(k+1) by omega]
      exact he (k+1)
  · rw [hk, W_succ]
    exact add_pos_of_nonneg_of_pos (A_nonneg _) (he k)

private lemma WA_coeff (n : ℕ) : PowerSeries.coeff n (W * A) = 1 := by
  let B := (1 - PowerSeries.X ^ 2) * A ^ 2
  have hB : PowerSeries.derivative ℝ B = 0 := by
    change PowerSeries.derivative ℝ ((1 - PowerSeries.X ^ 2) * A ^ 2) = 0
    simp only [map_sub, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_one, pow_two, smul_eq_mul, mul_one, zero_sub]
    linear_combination 2 * A * A_deriv
  have hB1 : B = 1 := by
    ext k
    cases k with
    | zero => simp [B, pow_two, A, D, H_zero]
    | succ k =>
      have h := congrArg (PowerSeries.coeff k) hB
      simp only [PowerSeries.coeff_derivative, map_zero] at h
      have hn : (k + 1 : ℝ) ≠ 0 := by positivity
      simpa [PowerSeries.coeff_one] using (mul_eq_zero.mp h).resolve_right hn
  have hh : (1 - PowerSeries.X) * (W * A) = 1 := by
    calc
      (1 - PowerSeries.X) * (W * A) = B := by unfold B W; ring
      _ = 1 := hB1
  induction n with
  | zero => simp [W, A, D, H_zero]
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff (n+1)) hh
    apply sub_eq_zero.mp
    simpa [sub_mul, PowerSeries.coeff_succ_X_mul, ih, PowerSeries.coeff_one] using h

/-- The coefficient convolution with positive weights preserves the Hermite
recurrence and gives constant term one. -/
private def Q (n : ℕ) : ℝ[X] :=
  PowerSeries.coeff n ((PowerSeries.map (C : ℝ →+* ℝ[X]) W) *
    PowerSeries.mk D)

private lemma Q_eval (n : ℕ) (u : ℝ) :
    (Q n).eval u = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff ij.1 W * (D ij.2).eval u := by
  change Polynomial.evalRingHom u _ = _
  rw [Q, PowerSeries.coeff_mul, map_sum]
  simp [PowerSeries.coeff_map, PowerSeries.coeff_mk]

private lemma Q_zero_eval (n : ℕ) : (Q n).eval 0 = 1 := by
  rw [← WA_coeff n, PowerSeries.coeff_mul, Q_eval]
  simp [A]

private lemma Q_pos (n : ℕ) (u : ℝ) : 0 < (Q n).eval u := by
  rw [Q_eval]
  have h (k : ℕ) : 0 ≤ (D k).eval u := by
    simp only [D, eval_mul, eval_C, eval_pow]
    positivity
  apply Finset.sum_pos' (fun ij _ ↦ mul_nonneg (W_pos _).le (h _))
  refine ⟨(n, 0), by simp, ?_⟩
  simpa [D, H_zero] using W_pos n

private def dS (f : PowerSeries ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).derivative

private lemma dS_weight (f : PowerSeries ℝ[X]) :
    dS (PowerSeries.map (C : ℝ →+* ℝ[X]) W * f) =
      PowerSeries.map (C : ℝ →+* ℝ[X]) W * dS f := by
  ext n
  simp only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
    PowerSeries.coeff_map, derivative_mul, derivative_C, zero_mul, zero_add]

private lemma D_series :
    (1 + PowerSeries.X) * dS (PowerSeries.mk D) =
      PowerSeries.C (C 2 * X) * PowerSeries.X * PowerSeries.mk D := by
  ext n
  cases n with
  | zero => simp [dS, D, H_zero, add_mul, mul_assoc]
  | succ n =>
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, dS,
      PowerSeries.coeff_mk]
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, D_deriv]

private lemma Q_deriv (n : ℕ) :
    (Q (n+1)).derivative + (Q n).derivative = C 2 * X * Q n := by
  let w := PowerSeries.map (C : ℝ →+* ℝ[X]) W
  have h : (1 + PowerSeries.X) * dS (w * PowerSeries.mk D) =
      PowerSeries.C (C 2 * X) * (PowerSeries.X * (w * PowerSeries.mk D)) := by
    rw [show w = PowerSeries.map (C : ℝ →+* ℝ[X]) W by rfl, dS_weight]
    linear_combination PowerSeries.map (C : ℝ →+* ℝ[X]) W * D_series
  have hc := congrArg (PowerSeries.coeff (n+1)) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hc
  simpa only [w, Q, dS, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk] using hc

private lemma P_comp_Q (n : ℕ) : (P n).comp (C (1/2) * X ^ 2) = Q n := by
  let S : ℝ[X] := C (1/2) * X ^ 2
  change (P n).comp S = Q n
  have hS : S.derivative = X := by
    simp [S, derivative_pow]
    rw [← mul_assoc, ← map_mul]
    norm_num
  induction n with
  | zero =>
    rw [P, Q, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_mk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, W_zero]
    simp [D, H_zero]
  | succ n ih =>
    have hp := congrArg (fun p : ℝ[X] ↦ p.comp S * X) (P_deriv n)
    simp only [add_comp, mul_comp, C_comp, add_mul] at hp
    have hh : ((P (n+1)).comp S - Q (n+1)).derivative = 0 := by
      rw [derivative_sub, derivative_comp, hS]
      have hi := congrArg Polynomial.derivative ih
      rw [derivative_comp, hS] at hi
      linear_combination hp - Q_deriv n - hi + C 2 * X * ih
    have hz : (((P (n+1)).comp S) - Q (n+1)).eval 0 = 0 := by
      simp [eval_comp, S, P_zero, Q_zero_eval]
    exact sub_eq_zero.mp (by rw [eq_C_of_derivative_eq_zero hh, coeff_zero_eq_eval_zero, hz, C_0])

private lemma P_pos (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < (P n).eval s := by
  have h := Q_pos n (Real.sqrt (2*s))
  rwa [← P_comp_Q, eval_comp, eval_mul, eval_C, eval_pow, eval_X,
    Real.sq_sqrt (by positivity), show (1/2 : ℝ) * (2*s) = s by ring] at h

private def eP (p : ℝ[X]) (c : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (c * (s : ℂ)) * ((p.eval s : ℝ) : ℂ)

private lemma eP_add (p q : ℝ[X]) (c : ℂ) :
    eP (p + q) c = fun s ↦ eP p c s + eP q c s := by
  funext s
  simp [eP, mul_add]

private lemma eP_sub (p q : ℝ[X]) (c : ℂ) :
    eP (p - q) c = fun s ↦ eP p c s - eP q c s := by
  funext s
  simp [eP, mul_sub]

private lemma eP_int (p : ℝ[X]) {c : ℂ} (hc : c.re = -1) :
    IntegrableOn (eP p c) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eP_add]; exact hp.add hq
  | monomial k a =>
    have hk : IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-s)) (Ioi 0) := by
      simpa only [Real.rpow_one, Real.rpow_natCast] using
        (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
    refine (hk.const_mul |a|).mono' (g := fun s ↦ |a| * (s ^ k * Real.exp (-s)))
      (by unfold eP; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
    simp [eP, eval_monomial, Complex.norm_exp, Complex.mul_re, hc, Real.norm_eq_abs,
      abs_of_nonneg hs', mul_comm, mul_left_comm]

private lemma eP_lim (p : ℝ[X]) {c : ℂ} (hc : c.re = -1) :
    Tendsto (eP p c) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eP_add]; simpa using hp.add hq
  | monomial k a =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul |a| :
      Tendsto (fun s : ℝ ↦ |a| * (s ^ k * Real.exp (-s))) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp [eP, eval_monomial, Complex.norm_exp, Complex.mul_re, hc,
      Real.norm_eq_abs, abs_of_nonneg hs, mul_comm, mul_left_comm]

private lemma eP_deriv (p : ℝ[X]) (c : ℂ) (s : ℝ) :
    HasDerivAt (eP p c) (eP p.derivative c s + c * eP p c s) s := by
  have h := ((hasDerivAt_id (x := s)).ofReal_comp.const_mul c).cexp
  have h' := h.mul (p.hasDerivAt s).ofReal_comp
  simp only [id_eq, Complex.ofReal_one, mul_one] at h'
  have ha : Complex.exp (c * (s : ℂ)) * c * ((p.eval s : ℝ) : ℂ) +
      Complex.exp (c * (s : ℂ)) * ((p.derivative.eval s : ℝ) : ℂ) =
        eP p.derivative c s + c * eP p c s := by unfold eP; ring
  rw [ha] at h'
  exact h'

private def L (p : ℝ[X]) (c : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), eP p c s

private lemma L_add (p q : ℝ[X]) {c : ℂ} (hc : c.re = -1) :
    L (p + q) c = L p c + L q c := by
  simp only [L, eP_add]
  exact integral_add (eP_int p hc) (eP_int q hc)

private lemma L_sub (p q : ℝ[X]) {c : ℂ} (hc : c.re = -1) :
    L (p - q) c = L p c - L q c := by
  simp only [L, eP_sub]
  exact integral_sub (eP_int p hc) (eP_int q hc)

private lemma L_C_mul (p : ℝ[X]) (a : ℝ) (c : ℂ) :
    L (C a * p) c = (a : ℂ) * L p c := by
  simp only [L, eP, eval_mul, eval_C, Complex.ofReal_mul]
  rw [← integral_const_mul]
  congr with s
  ring

private lemma L_deriv (p : ℝ[X]) {c : ℂ} (hc : c.re = -1) :
    L p.derivative c + c * L p c = -((p.eval 0 : ℝ) : ℂ) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s (_ : s ∈ Ici (0 : ℝ)) ↦ eP_deriv p c s)
    ((eP_int p.derivative hc).add ((eP_int p hc).const_mul c)) (eP_lim p hc)
  rw [integral_add (eP_int p.derivative hc) ((eP_int p hc).const_mul c),
    integral_const_mul] at h
  simpa [L, eP] using h

private lemma L_one {c : ℂ} (hc : c.re = -1) : L 1 c = -1 / c := by
  have h : c.re < 0 := by rw [hc]; norm_num
  simpa [L, eP, one_div] using integral_exp_mul_complex_Ioi h 0

private def z (t : ℝ) : ℂ := (t : ℂ) * Complex.I

private def R (n : ℕ) (t : ℝ) : ℂ :=
  (1 - z t) ^ n / (1 + z t) ^ (n + 1)

private lemma z_re (t : ℝ) : (z t).re = 0 := by simp [z, Complex.mul_re]

private lemma one_add_z_ne (t : ℝ) : 1 + z t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [z_re] at h'

/-- The density is the negative derivative of the exponential tail on the
positive half-line. -/
private def density (n : ℕ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (eP (P n - (P n).derivative) (-1))

private lemma density_int (n : ℕ) : Integrable (density n) := by
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (eP_int _ (by simp))

private lemma L_density (n : ℕ) (t : ℝ) :
    L (P n - (P n).derivative) (-1 - z t) = R n t := by
  let c := -1 - z t
  change L (P n - (P n).derivative) c = R n t
  have hc : c.re = -1 := by simp [c, z_re]
  have hform (k : ℕ) : L (P k - (P k).derivative) c = 1 - z t * L (P k) c := by
    rw [L_sub _ _ hc]
    have h := L_deriv (P k) hc
    rw [P_zero, Complex.ofReal_one] at h
    dsimp [c] at h
    linear_combination -h
  have hrec (k : ℕ) : (1 + z t) * L (P (k+1)) c =
      2 + (1 - z t) * L (P k) c := by
    have h := congrArg (fun p ↦ L p c) (P_deriv k)
    rw [L_add _ _ hc, L_C_mul] at h
    push_cast at h
    have h₁ := L_deriv (P (k+1)) hc
    have h₂ := L_deriv (P k) hc
    simp only [P_zero, Complex.ofReal_one] at h₁ h₂
    dsimp [c] at h₁ h₂
    linear_combination h - h₁ - h₂
  induction n with
  | zero =>
    rw [show P 0 - (P 0).derivative = 1 by simp [P], L_one hc]
    rw [show c = -(1 + z t) by dsimp [c]; ring]
    simp only [R, pow_zero, zero_add, pow_one]
    rw [div_neg, neg_div, neg_neg, one_div]
  | succ n ih =>
    apply (mul_left_cancel₀ (one_add_z_ne t))
    calc
      (1 + z t) * L (P (n+1) - (P (n+1)).derivative) c =
          (1 - z t) * L (P n - (P n).derivative) c := by
        rw [hform, hform]
        linear_combination -z t * hrec n
      _ = (1 + z t) * R (n+1) t := by
        rw [ih]
        unfold R
        rw [pow_succ (1-z t) n, pow_succ (1+z t) (n+1)]
        field_simp [one_add_z_ne t]

private lemma fourier_density (n : ℕ) (w : ℝ) :
    𝓕 (density n) w = R n (2 * Real.pi * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← L_density]
  unfold L
  rw [← integral_indicator measurableSet_Ioi]
  congr with s
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · simp only [density, indicator_of_mem hs, eP, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold z
    push_cast
    ring
  · simp [density, hs]

private lemma exp_z_re (u : ℝ) : (Complex.exp (z u)).re = Real.cos u := by
  exact Complex.exp_ofReal_mul_I_re u

private lemma exp_z_im (u : ℝ) : (Complex.exp (z u)).im = Real.sin u := by
  exact Complex.exp_ofReal_mul_I_im u

private lemma R_polar (n : ℕ) (t : ℝ) :
    R n t = Complex.exp (z (-((1 + 2 * (n : ℝ)) * Real.arctan t))) /
      (Real.sqrt (1 + t ^ 2) : ℂ) := by
  let r := Real.sqrt (1 + t ^ 2)
  let e := Complex.exp (z (-Real.arctan t))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr2 : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have he : e = (1 - z t) / (r : ℂ) := by
    dsimp only [e]
    apply Complex.ext
    · rw [exp_z_re, Real.cos_neg, Real.cos_arctan, Complex.div_ofReal_re]
      simp [z, r, Complex.mul_re]
    · rw [exp_z_im, Real.sin_neg, Real.sin_arctan, Complex.div_ofReal_im]
      simp [z, r, Complex.mul_im, neg_div]
  have huv : (1 - z t) * (1 + z t) = (r : ℂ)^2 := by
    rw [← Complex.ofReal_pow, hr2]
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im, pow_two]
  have heu : e * (1 + z t) = (r : ℂ) := by
    rw [he, div_mul_eq_mul_div, huv]
    field_simp
  have hu := one_add_z_ne t
  have hratio : (1 - z t) / (1 + z t) = e^2 := by
    apply (div_eq_iff hu).2
    rw [pow_two, mul_assoc, heu, he]
    field_simp
  have hinv : (1 + z t)⁻¹ = e / (r : ℂ) := by
    apply (eq_div_iff hr').2
    rw [← heu]
    field_simp
  calc
    R n t = ((1 - z t) / (1 + z t))^n * (1 + z t)⁻¹ := by
      unfold R
      rw [div_pow, pow_succ]
      field_simp
    _ = e ^ (2*n+1) / (r : ℂ) := by
      rw [hratio, hinv, pow_succ e (2*n), pow_mul]
      ring
    _ = _ := by
      unfold e
      rw [← Complex.exp_nat_mul]
      congr 2
      unfold z
      push_cast
      ring

private lemma R_re (n : ℕ) (t : ℝ) :
    (R n t).re = Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan t) /
      Real.sqrt (1 + t ^ 2) := by
  rw [R_polar, Complex.div_ofReal_re, exp_z_re, Real.cos_neg]

private lemma R_norm (n : ℕ) (t : ℝ) :
    ‖R n t‖ = (Real.sqrt (1 + t ^ 2))⁻¹ := by
  rw [R_polar, norm_div, Complex.norm_exp, z_re, Real.exp_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_div]

private def K (n : ℕ) (x : ℝ) (t : ℝ) : ℂ :=
  (Real.sinc t : ℂ) * R n (x*t)

private lemma K_int (n : ℕ) (x : ℝ) (hx : 0 < x) : Integrable (K n x) := by
  have hc : Integrable (fun t : ℝ ↦ (2 * (1 + x⁻¹)) * (1+t^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  apply hc.mono' (g := fun t : ℝ ↦ (2 * (1 + x⁻¹)) * (1+t^2)⁻¹)
  · unfold K R z
    fun_prop
  · filter_upwards with t
    have hr0 : 0 < Real.sqrt (1 + (x*t)^2) := Real.sqrt_pos.2 (by positivity)
    have hr : (Real.sqrt (1 + (x*t)^2)) ^ 2 = 1 + (x*t)^2 :=
      Real.sq_sqrt (by positivity)
    rw [K, norm_mul, Complex.norm_real, Real.norm_eq_abs, R_norm]
    by_cases ht : |t| ≤ 1
    · have h1 : 1 ≤ Real.sqrt (1 + (x*t)^2) := by nlinarith [sq_nonneg (x*t)]
      have h2 : t^2 ≤ 1 := by
        rw [← sq_abs t]
        simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
      calc
        |Real.sinc t| * (Real.sqrt (1 + (x*t)^2))⁻¹ ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sinc_le_one t) (by simpa using inv_anti₀ zero_lt_one h1)
            (by positivity) zero_le_one
        _ ≤ _ := by
          rw [mul_one, ← div_eq_mul_inv]
          apply (le_div_iff₀ (by positivity)).2
          nlinarith [inv_nonneg.mpr hx.le]
    · have ht' : 1 < |t| := lt_of_not_ge ht
      have ht0 : t ≠ 0 := by intro h; subst t; norm_num at ht'
      have hta : 0 < |t| := by positivity
      have h2 : 1 ≤ t^2 := by
        rw [← sq_abs t]
        simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) ht'.le 2
      have hxabs : x * |t| ≤ Real.sqrt (1 + (x*t)^2) := by
        have hh : (x * |t|)^2 = (x*t)^2 := by rw [mul_pow, sq_abs, mul_pow]
        nlinarith
      rw [Real.sinc_of_ne_zero ht0, abs_div]
      calc
        |Real.sin t| / |t| * (Real.sqrt (1 + (x*t)^2))⁻¹ ≤
            (1 / |t|) * (x * |t|)⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hta.le)
            (inv_anti₀ (by positivity) hxabs) (by positivity) (by positivity)
        _ = x⁻¹ / t^2 := by
          rw [← sq_abs t]
          field_simp
        _ ≤ _ := by
          rw [← div_eq_mul_inv]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          have hi : 0 ≤ x⁻¹ := by positivity
          have hh := mul_nonneg hi (sub_nonneg.mpr h2)
          nlinarith

private def box (a : ℝ) : ℝ → ℂ :=
  (Icc (-a) a).indicator (fun _ ↦ 1)

private lemma box_int (a : ℝ) : Integrable (box a) := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact continuous_const.integrableOn_Icc

private lemma fourier_box {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (box a) w = (2 * a : ℂ) * (Real.sinc (2 * Real.pi * a * w) : ℂ) := by
  let d := -2 * Real.pi * w
  have he : 𝓕 (box a) w = ∫ s in -a..a, Complex.exp (z (d*s)) := by
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr with s
    by_cases hs : s ∈ Icc (-a) a
    · simp only [box, indicator_of_mem hs, smul_eq_mul, mul_one, z]
      congr 3
      dsimp [d]
      ring
    · simp [box, hs]
  rw [he]
  by_cases hd : d = 0
  · have hw : w = 0 := by
      have hp := Real.pi_ne_zero
      dsimp [d] at hd
      exact (mul_eq_zero.mp hd).resolve_left (by positivity)
    simp [hw, d, z, Complex.real_smul]
    ring
  · rw [intervalIntegral.integral_comp_mul_left (fun s ↦ Complex.exp (z s)) hd, mul_neg]
    unfold z
    rw [integral_exp_mul_I_eq_sinc]
    have harg : d * a = -(2 * Real.pi * a * w) := by dsimp [d]; ring
    rw [Complex.real_smul]
    push_cast
    rw [show Real.sinc (d*a) = Real.sinc (2*Real.pi*a*w) by
      rw [harg, Real.sinc_neg]]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp

private def window (n : ℕ) (a : ℝ) : ℝ → ℂ :=
  density n ⋆[ContinuousLinearMap.mul ℂ ℂ] box a

private lemma window_eval (n : ℕ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    window n a y = ∫ s in y-a..y+a, density n s := by
  rw [window, convolution_def, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr with s
  have hs : y-s ∈ Icc (-a) a ↔ s ∈ Icc (y-a) (y+a) := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [ContinuousLinearMap.mul_apply', box]
  rw [indicator_apply, indicator_apply]
  by_cases ht : s ∈ Icc (y-a) (y+a) <;> simp [ht, hs]

private lemma window_cont (n : ℕ) {a : ℝ} (ha : 0 < a) : Continuous (window n a) := by
  let F : ℝ → ℂ := fun y ↦ ∫ s in (0 : ℝ)..y, density n s
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ ↦ (density_int n).intervalIntegrable) 0
  have h : window n a = fun y ↦ F (y+a) - F (y-a) := by
    funext y
    rw [window_eval n ha]
    exact (intervalIntegral.integral_interval_sub_left (density_int n).intervalIntegrable
      (density_int n).intervalIntegrable).symm
  rw [h]
  fun_prop

private lemma window_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    window n a 0 = ((1 - Real.exp (-a) * (P n).eval a : ℝ) : ℂ) := by
  rw [window_eval n ha, zero_sub, zero_add, intervalIntegral.integral_of_le (by linarith),
    density, setIntegral_indicator measurableSet_Ioi]
  have hs : Ioc (-a) a ∩ Ioi (0 : ℝ) = Ioc 0 a := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor <;> intro h
    · exact ⟨h.2, h.1.2⟩
    · exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
  rw [hs, ← intervalIntegral.integral_of_le ha.le]
  have hh : ∀ s : ℝ, HasDerivAt (fun u ↦ -eP (P n) (-1) u)
      (eP (P n - (P n).derivative) (-1) s) s := by
    intro s
    have h := (eP_deriv (P n) (-1) s).neg
    have he : -(eP (P n).derivative (-1) s + (-1) * eP (P n) (-1) s) =
        eP (P n - (P n).derivative) (-1) s := by
      rw [eP_sub]
      dsimp
      ring
    rw [he] at h
    exact h
  have hcont : Continuous (eP (P n - (P n).derivative) (-1)) := by unfold eP; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hh s)
    (hcont.intervalIntegrable _ _)]
  simp [eP, P_zero, Complex.ofReal_exp]
  ring

/-- Fourier inversion of the density convolved with an interval indicator
recovers its mass on the interval. -/
private lemma window_integral (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (1 / Real.pi : ℂ) * (∫ t, K n x t) = window n (1/x) 0 := by
  let a : ℝ := 1/x
  let b : ℝ := 2*Real.pi*a
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hx' : x ≠ 0 := hx.ne'
  have ht : 𝓕 (window n a) = fun w : ℝ ↦ (2 * a : ℂ) * K n x (b*w) := by
    funext w
    rw [window, Real.fourier_mul_convolution_eq (density_int n) (box_int a),
      fourier_density, fourier_box ha]
    have h : x * (b * w) = 2 * Real.pi * w := by
      dsimp [a, b]
      field_simp
    simp only [K, h, b]
    ring
  have hI : Integrable (window n a) :=
    (density_int n).integrable_convolution _ (box_int a)
  have hF : Integrable (𝓕 (window n a)) := by
    rw [ht]
    exact ((K_int n x hx).comp_mul_left' hb.ne').const_mul _
  have hh := hI.fourierInv_fourier_eq hF (window_cont n ha).continuousAt (v := (0 : ℝ))
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at hh
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hh
  rw [ht, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hb), Complex.real_smul] at hh
  change _ = window n a 0
  rw [← hh, ← mul_assoc]
  congr 1
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  change (1 : ℂ) / (Real.pi : ℂ) = 2 * (a : ℂ) * (b : ℂ)⁻¹
  rw [show (b : ℂ) = 2 * (Real.pi : ℂ) * (a : ℂ) by unfold b; push_cast; ring]
  field_simp

private lemma K_re (n : ℕ) (x t : ℝ) :
    (K n x t).re = Real.sinc t *
      (Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x*t)) /
        Real.sqrt (1 + (x*t)^2)) := by
  simpa [K, Complex.mul_re] using congrArg (fun y : ℝ ↦ Real.sinc t * y) (R_re n (x*t))

private lemma K_re_even (n : ℕ) (x : ℝ) : Function.Even (fun t ↦ (K n x t).re) := by
  intro t
  change (K n x (-t)).re = (K n x t).re
  rw [K_re, K_re, Real.sinc_neg, mul_neg, Real.arctan_neg, mul_neg, Real.cos_neg, neg_sq]

private lemma integral_identity (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (2 / Real.pi) * (∫ t in Ioi (0 : ℝ),
      Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
        Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t))) =
      1 - Real.exp (-(1 / x)) * (P n).eval (1 / x) := by
  have h := window_integral n x hx
  rw [window_zero n (by positivity)] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.one_re, Complex.one_im, zero_div, zero_mul, sub_zero] at h'
  have hri : (∫ t, (K n x t).re) = (∫ t, K n x t).re := integral_re (K_int n x hx)
  rw [← hri] at h'
  have he : (∫ t, (K n x t).re) = 2 * ∫ t in Ioi (0 : ℝ), (K n x t).re := by
    rw [← integral_comp_abs (f := fun t ↦ (K n x t).re)]
    congr with t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      exact (K_re_even n x t).symm
  rw [he, ← mul_assoc] at h'
  have hc : (∫ t in Ioi (0 : ℝ), (K n x t).re) = ∫ t in Ioi (0 : ℝ),
      Real.sin t / (t * Real.sqrt (1 + t ^ 2 * x ^ 2)) *
        Real.cos ((1 + 2 * (n : ℝ)) * Real.arctan (x * t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [K_re, Real.sinc_of_ne_zero (mem_Ioi.mp ht).ne',
      show (x*t)^2 = t^2*x^2 by ring]
    ring
  rw [hc] at h'
  convert h' using 1
  ring

end OMA.Mo243820

theorem OMA.solution : type_of% @OMA.S_mo_243820.main := by
  intro n x hx
  rw [OMA.Mo243820.integral_identity n x hx]
  exact sub_lt_self _ (mul_pos (Real.exp_pos _) (OMA.Mo243820.P_pos n (by positivity)))
