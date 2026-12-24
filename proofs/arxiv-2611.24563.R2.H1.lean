import OMAReductions.R_arxiv_2611_24563_R2
import Mathlib

open scoped BigOperators

namespace R2H1

abbrev R := Polynomial ℚ
abbrev PS := PowerSeries R

noncomputable def sig : R := 1 + Polynomial.X
noncomputable def rho : R := Polynomial.X

noncomputable def F : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, a, j, r => if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0
  | n + 1, a, j, r =>
    if 0 ≤ a ∧ 0 ≤ j ∧ a + 2 * j ≤ (n : ℤ) + 1 ∧ 0 ≤ r ∧ a + r ≤ (n : ℤ) + 1 then
      ((n : ℤ) + a + r) * (a * F n (a - 1) j r +
        (F n a j r + F n a j (r - 1) + F n a (j - 1) r + F n a (j - 1) (r - 1))) +
        (F n (a + 1) (j - 1) r + F n (a + 1) (j - 1) (r - 1))
    else 0

lemma F_zero (a j r : ℤ) : F 0 a j r = if a = 0 ∧ j = 0 ∧ r = 0 then 1 else 0 := rfl

lemma F_succ (n : ℕ) (a j r : ℤ) : F (n + 1) a j r =
    if 0 ≤ a ∧ 0 ≤ j ∧ a + 2 * j ≤ (n : ℤ) + 1 ∧ 0 ≤ r ∧ a + r ≤ (n : ℤ) + 1 then
      ((n : ℤ) + a + r) * (a * F n (a - 1) j r +
        (F n a j r + F n a j (r - 1) + F n a (j - 1) r + F n a (j - 1) (r - 1))) +
        (F n (a + 1) (j - 1) r + F n (a + 1) (j - 1) (r - 1))
    else 0 := rfl

lemma F_eq_zero_of_out (n : ℕ) (a j r : ℤ)
    (h : ¬ (0 ≤ a ∧ 0 ≤ j ∧ a + 2 * j ≤ (n : ℤ) ∧ 0 ≤ r ∧ a + r ≤ (n : ℤ))) :
    F n a j r = 0 := by
  cases n with
  | zero =>
    rw [F_zero]
    split_ifs with h0
    · omega
    · rfl
  | succ n =>
    rw [F_succ]
    split_ifs with h0
    · exfalso; apply h; push_cast; omega
    · rfl

lemma coeff_X_mul' {A : Type*} [CommSemiring A] (p : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * p) = PowerSeries.coeff n p := by
  have h := PowerSeries.coeff_X_pow_mul p 1 n
  simp only [pow_one] at h
  exact h

lemma coeff_zero_X_mul' {A : Type*} [CommSemiring A] (p : PowerSeries A) :
    PowerSeries.coeff 0 (PowerSeries.X * p) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

lemma deriv_mul {A : Type*} [CommSemiring A] (f g : PowerSeries A) :
    PowerSeries.derivative A (f * g) =
      f * PowerSeries.derivative A g + g * PowerSeries.derivative A f := by
  have h := (PowerSeries.derivative A).leibniz f g
  simp only [smul_eq_mul] at h
  exact h

lemma deriv_one {A : Type*} [CommSemiring A] : PowerSeries.derivative A (1 : PowerSeries A) = 0 :=
  (PowerSeries.derivative A).map_one_eq_zero

noncomputable def geomSum (m : ℕ) : R :=
  ∑ i ∈ Finset.range (m + 1), (Polynomial.X : R) ^ i

lemma geomSum_succ_eq (m : ℕ) :
    sig * geomSum (m + 1) - rho * geomSum m = geomSum (m + 2) := by
  unfold sig rho geomSum
  have h1 : ∑ i ∈ Finset.range (m + 2), (Polynomial.X : R) ^ i =
      (∑ i ∈ Finset.range (m + 1), (Polynomial.X : R) ^ i) + (Polynomial.X : R) ^ (m + 1) :=
    Finset.sum_range_succ (fun i => (Polynomial.X : R) ^ i) (m + 1)
  have h2 : ∑ i ∈ Finset.range (m + 3), (Polynomial.X : R) ^ i =
      (∑ i ∈ Finset.range (m + 2), (Polynomial.X : R) ^ i) + (Polynomial.X : R) ^ (m + 2) :=
    Finset.sum_range_succ (fun i => (Polynomial.X : R) ^ i) (m + 2)
  rw [h2, add_mul, one_mul, h1]
  ring

lemma one_sub_X_mul_geomSum (m : ℕ) :
    (1 - (Polynomial.X : R)) * geomSum m = 1 - (Polynomial.X : R) ^ (m + 1) := by
  unfold geomSum
  simpa [mul_comm] using geom_sum_mul_neg (Polynomial.X : R) (m + 1)

noncomputable def gSer : PS :=
  PowerSeries.mk fun m => ((-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)) • geomSum m

lemma coeff_gSer (m : ℕ) :
    PowerSeries.coeff m gSer = ((-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)) • geomSum m := by
  simp [gSer]

lemma constantCoeff_gSer : PowerSeries.constantCoeff gSer = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_gSer]
  simp [geomSum]

lemma isUnit_gSer : IsUnit gSer := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_gSer]
  exact isUnit_one

noncomputable def gInv : PS := ↑(isUnit_gSer.unit⁻¹)

lemma gSer_mul_gInv : gSer * gInv = 1 := by simp [gInv]
lemma gInv_mul_gSer : gInv * gSer = 1 := by simp [gInv]

lemma constantCoeff_gInv : PowerSeries.constantCoeff gInv = 1 := by
  have h := congrArg PowerSeries.constantCoeff gSer_mul_gInv
  simp only [map_mul, map_one, constantCoeff_gSer, one_mul] at h
  exact h

noncomputable def zSer : PS := PowerSeries.X * gSer

noncomputable def lSer : PS :=
  PowerSeries.mk fun m => if m = 0 then 0 else ((m : ℚ)⁻¹) • PowerSeries.coeff (m - 1) zSer

lemma coeff_lSer (m : ℕ) :
    PowerSeries.coeff m lSer = if m = 0 then 0 else ((m : ℚ)⁻¹) • PowerSeries.coeff (m - 1) zSer := by
  simp [lSer]

lemma natCast_eq_C (n : ℕ) : (n : R) = Polynomial.C (n : ℚ) := by simp

lemma derivative_lSer : PowerSeries.derivative R lSer = zSer := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_derivative, coeff_lSer]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [← Polynomial.C_mul', mul_comm _ ((m : R) + 1), ← mul_assoc]
  have hcast : ((m : R) + 1) = Polynomial.C ((m + 1 : ℕ) : ℚ) := by
    rw [← Nat.cast_succ, natCast_eq_C]
  rw [hcast, ← map_mul]
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, map_one, one_mul]

lemma derivative_zSer :
    PowerSeries.derivative R zSer = 1 - PowerSeries.C sig * zSer - PowerSeries.C rho * lSer := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_derivative, map_sub, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_lSer]
  cases m with
  | zero =>
    simp [zSer, coeff_zero_X_mul', coeff_gSer, geomSum]
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Nat.add_sub_cancel]
      simp only [zSer, coeff_X_mul', coeff_zero_X_mul', smul_zero, mul_zero,
        sub_zero, coeff_gSer, geomSum]
      simp only [Nat.factorial, pow_one, pow_zero, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, sig]
      rw [← Polynomial.C_mul', ← Polynomial.C_mul']
      have hcast : (((1 : ℕ) : R) + 1) = Polynomial.C (2 : ℚ) := by
        rw [← Nat.cast_succ, natCast_eq_C]; norm_num
      rw [hcast]
      have h2 : Polynomial.C (-1 / ((Nat.succ 1 * (Nat.succ 0 * 1) : ℕ) : ℚ)) * (1 + Polynomial.X) * Polynomial.C (2 : ℚ) =
          Polynomial.C ((-1 / ((Nat.succ 1 * (Nat.succ 0 * 1) : ℕ) : ℚ)) * 2) * (1 + Polynomial.X) := by
        rw [Polynomial.C_mul]; ring
      rw [h2]; norm_num
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Nat.add_sub_cancel]
      simp only [zSer, coeff_X_mul', coeff_gSer]
      have hfac1 : ((m + 3).factorial : ℚ) = ((m + 3 : ℕ) : ℚ) * ((m + 2).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (m + 2)
      have hfac2 : ((m + 2).factorial : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      have hcast1 : ((m + 2 : ℕ) : R) + 1 = Polynomial.C ((m + 3 : ℕ) : ℚ) := by
        rw [← Nat.cast_succ, natCast_eq_C]
      simp only [← Polynomial.C_mul']
      rw [show m + 1 + 1 = m + 2 by omega]
      rw [hcast1]
      have hstep := geomSum_succ_eq m
      have hLHS :
          Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 3).factorial : ℚ)) * geomSum (m + 2) *
            Polynomial.C ((m + 3 : ℕ) : ℚ) =
          Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * geomSum (m + 2) := by
        rw [mul_comm _ (Polynomial.C ((m + 3 : ℕ) : ℚ)), ← mul_assoc, ← Polynomial.C_mul]
        congr 1; congr 1
        rw [hfac1]; field_simp
      have hRHS1 : -(sig * (Polynomial.C ((-1 : ℚ) ^ (m + 1) / ((m + 2).factorial : ℚ)) * geomSum (m + 1))) =
          Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * (sig * geomSum (m + 1)) := by
        rw [pow_succ (-1 : ℚ) (m + 1), mul_neg, mul_one, neg_div, map_neg]
        ring
      have hRHS2 : -(rho * (Polynomial.C ((m + 2 : ℕ) : ℚ)⁻¹ *
          (Polynomial.C ((-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)) * geomSum m))) =
          -(Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * (rho * geomSum m)) := by
        have hq : ((m + 2 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)) =
            (-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ) := by
          rw [hfac2, pow_add, pow_two]; field_simp
        rw [← mul_assoc (Polynomial.C ((m + 2 : ℕ) : ℚ)⁻¹), ← Polynomial.C_mul, hq]
        ring
      calc
        Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 3).factorial : ℚ)) * geomSum (m + 2) *
            Polynomial.C ((m + 3 : ℕ) : ℚ)
          = Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * (sig * geomSum (m + 1) - rho * geomSum m) := by
            rw [hLHS, hstep]
        _ = Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * (sig * geomSum (m + 1)) -
            Polynomial.C ((-1 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ)) * (rho * geomSum m) := by ring
        _ = -(sig * (Polynomial.C ((-1 : ℚ) ^ (m + 1) / ((m + 2).factorial : ℚ)) * geomSum (m + 1))) -
            rho * (Polynomial.C ((m + 2 : ℕ) : ℚ)⁻¹ *
              (Polynomial.C ((-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)) * geomSum m)) := by
            rw [hRHS1, sub_eq_add_neg, sub_eq_add_neg, hRHS2]

noncomputable def expNegSig : PS :=
  PowerSeries.mk fun m => ((-1 : ℚ) ^ m / (m.factorial : ℚ)) • sig ^ m

lemma coeff_expNegSig (m : ℕ) :
    PowerSeries.coeff m expNegSig = ((-1 : ℚ) ^ m / (m.factorial : ℚ)) • sig ^ m := by
  simp [expNegSig]

lemma constantCoeff_expNegSig : PowerSeries.constantCoeff expNegSig = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expNegSig]
  simp

lemma derivative_expNegSig :
    PowerSeries.derivative R expNegSig = -(PowerSeries.C sig * expNegSig) := by
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_C_mul, coeff_expNegSig, coeff_expNegSig]
  have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  have hcast : ((m : R) + 1) = Polynomial.C ((m + 1 : ℕ) : ℚ) := by
    rw [← Nat.cast_succ, natCast_eq_C]
  simp only [← Polynomial.C_mul']
  rw [hcast, pow_succ sig m, pow_succ (-1 : ℚ) m]
  have hq : (-1 : ℚ) ^ m * (-1) / ((m + 1).factorial : ℚ) * ((m + 1 : ℕ) : ℚ) =
      -((-1 : ℚ) ^ m / (m.factorial : ℚ)) := by
    rw [hfac]; field_simp
  calc
    Polynomial.C ((-1 : ℚ) ^ m * -1 / ↑(m + 1).factorial) * (sig ^ m * sig) *
        Polynomial.C ↑(m + 1)
      = Polynomial.C ((-1 : ℚ) ^ m * -1 / ↑(m + 1).factorial * ↑(m + 1)) * (sig ^ m * sig) := by
        rw [Polynomial.C_mul]; ring
    _ = Polynomial.C (-((-1 : ℚ) ^ m / ↑m.factorial)) * (sig ^ m * sig) := by rw [hq]
    _ = -(sig * (Polynomial.C ((-1 : ℚ) ^ m / ↑m.factorial) * sig ^ m)) := by
        rw [map_neg]; ring

lemma derivative_gInv : PowerSeries.derivative R gInv = -(gInv ^ 2 * PowerSeries.derivative R gSer) := by
  have h : PowerSeries.derivative R (gSer * gInv) = 0 := by
    rw [gSer_mul_gInv, deriv_one]
  rw [deriv_mul] at h
  have h2 := congrArg (gInv * ·) h
  simp only [mul_zero, mul_add] at h2
  have h3 : gInv * (gSer * PowerSeries.derivative R gInv) = PowerSeries.derivative R gInv := by
    rw [← mul_assoc, gInv_mul_gSer, one_mul]
  rw [h3] at h2
  have h4 : PowerSeries.derivative R gInv = -(gInv * (gInv * PowerSeries.derivative R gSer)) :=
    eq_neg_of_add_eq_zero_left h2
  rw [h4, sq, mul_assoc]

lemma X_mul_derivative_gInv_pow (m : ℕ) :
    PowerSeries.X * PowerSeries.derivative R (gInv ^ m) - (m : PS) * gInv ^ m =
      -(m : PS) * PowerSeries.derivative R zSer * gInv ^ (m + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.derivative_pow, derivative_gInv]
    have hz : PowerSeries.derivative R zSer = gSer + PowerSeries.X * PowerSeries.derivative R gSer := by
      unfold zSer
      rw [deriv_mul, PowerSeries.derivative_X]
      ring
    rw [hz]
    have hg : gSer * gInv ^ (m + 2) = gInv ^ (m + 1) := by
      rw [pow_succ', ← mul_assoc, gSer_mul_gInv, one_mul]
    have hp : gInv ^ m * gInv ^ 2 = gInv ^ (m + 2) := by
      rw [← pow_add]
    calc
      PowerSeries.X * ((↑(m + 1) : PS) * gInv ^ m * -(gInv ^ 2 * PowerSeries.derivative R gSer)) -
          (↑(m + 1) : PS) * gInv ^ (m + 1)
        = -(↑(m + 1) : PS) * (PowerSeries.X * PowerSeries.derivative R gSer) * (gInv ^ m * gInv ^ 2) -
          (↑(m + 1) : PS) * (gSer * gInv ^ (m + 2)) := by rw [hg]; ring
      _ = -(↑(m + 1) : PS) * (gSer + PowerSeries.X * PowerSeries.derivative R gSer) * gInv ^ (m + 2) := by
        rw [hp]; ring

lemma coeff_X_mul_derivative_sub (H : PS) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative R H - (k : PS) * H) = 0 := by
  cases k with
  | zero => simp [coeff_zero_X_mul']
  | succ k =>
    rw [map_sub, coeff_X_mul', PowerSeries.coeff_derivative]
    have h1 : PowerSeries.coeff (k + 1) (((k + 1 : ℕ) : PS) * H) =
        ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) H := by
      rw [show ((k + 1 : ℕ) : PS) = PowerSeries.C ((k + 1 : ℕ) : R) by simp, PowerSeries.coeff_C_mul]
    rw [h1]
    push_cast
    ring

noncomputable def P (n a r : ℕ) : R :=
  (((n + a + r).factorial : ℚ) / (r.factorial : ℚ)) •
    PowerSeries.coeff (n + a + r) (expNegSig * (PowerSeries.X - zSer) ^ r * lSer ^ a * gInv ^ (n + a + r + 1))

lemma coeff_lt_of_dvd_X_pow {A : Type*} [CommSemiring A] {f : PowerSeries A} {k m : ℕ}
    (h : PowerSeries.X ^ k ∣ f) (hm : m < k) : PowerSeries.coeff m f = 0 :=
  PowerSeries.X_pow_dvd_iff.mp h m hm

lemma X_sq_dvd_X_sub_zSer : PowerSeries.X ^ 2 ∣ (PowerSeries.X - zSer) := by
  have h1 : PowerSeries.X - zSer = PowerSeries.X * (1 - gSer) := by
    unfold zSer; ring
  have h2 : PowerSeries.X ∣ (1 - gSer) := by
    rw [PowerSeries.X_dvd_iff]
    simp [constantCoeff_gSer]
  rcases h2 with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rw [h1, hB, sq, mul_assoc]

lemma X_sq_dvd_lSer : PowerSeries.X ^ 2 ∣ lSer := by
  have h0 : PowerSeries.coeff 0 lSer = 0 := by simp [coeff_lSer]
  have h1 : PowerSeries.coeff 1 lSer = 0 := by
    simp [coeff_lSer, zSer, coeff_zero_X_mul']
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  interval_cases d <;> assumption

lemma P_eq_zero_of_lt (n a r : ℕ) (h : n < a + r) : P n a r = 0 := by
  unfold P
  have hdvd1 : PowerSeries.X ^ (2 * r) ∣ (PowerSeries.X - zSer) ^ r := by
    simpa [pow_mul] using pow_dvd_pow_of_dvd X_sq_dvd_X_sub_zSer r
  have hdvd2 : PowerSeries.X ^ (2 * a) ∣ lSer ^ a := by
    simpa [pow_mul] using pow_dvd_pow_of_dvd X_sq_dvd_lSer a
  have hdvd : PowerSeries.X ^ (2 * r + 2 * a) ∣
      expNegSig * (PowerSeries.X - zSer) ^ r * lSer ^ a * gInv ^ (n + a + r + 1) := by
    rw [pow_add]
    have hprod := mul_dvd_mul hdvd1 hdvd2
    exact dvd_trans hprod ⟨expNegSig * gInv ^ (n + a + r + 1), by ring⟩
  rw [coeff_lt_of_dvd_X_pow hdvd (by omega), smul_zero]

lemma P_zero_zero_zero : P 0 0 0 = 1 := by
  unfold P
  simp [constantCoeff_expNegSig, constantCoeff_gInv, PowerSeries.coeff_zero_eq_constantCoeff]

lemma P_recurrence (n a r : ℕ) :
    P (n + 1) a r =
      ((n + a + r : ℕ) : R) * (
        (a : R) * (if a = 0 then 0 else P n (a - 1) r) +
        sig * P n a r +
        sig * (if r = 0 then 0 else P n a (r - 1))
      ) +
      rho * P n (a + 1) r +
      rho * (if r = 0 then 0 else P n (a + 1) (r - 1)) := by
  set M := n + a + r with hMdef
  set E := expNegSig
  set U := PowerSeries.X - zSer
  set H : PS := E * U ^ r * lSer ^ a * gInv ^ (M + 1)
  have hzero : PowerSeries.coeff (M + 1)
      (PowerSeries.X * PowerSeries.derivative R H - ((M + 1 : ℕ) : PS) * H) = 0 :=
    coeff_X_mul_derivative_sub H (M + 1)
  have hd1 : PowerSeries.derivative R E = -(PowerSeries.C sig * E) := derivative_expNegSig
  have hd2 : PowerSeries.derivative R (U ^ r) =
      if r = 0 then 0 else (r : PS) * U ^ (r - 1) * (PowerSeries.C sig * zSer + PowerSeries.C rho * lSer) := by
    split_ifs with hr
    · subst hr; simp
    · rw [PowerSeries.derivative_pow]
      have hU : PowerSeries.derivative R U = PowerSeries.C sig * zSer + PowerSeries.C rho * lSer := by
        simp only [U, map_sub, PowerSeries.derivative_X, derivative_zSer]
        ring
      rw [hU]
  have hd3 : PowerSeries.derivative R (lSer ^ a) =
      if a = 0 then 0 else (a : PS) * lSer ^ (a - 1) * zSer := by
    split_ifs with ha
    · subst ha; simp
    · rw [PowerSeries.derivative_pow, derivative_lSer]
  have hsplit : PowerSeries.X * PowerSeries.derivative R H - ((M + 1 : ℕ) : PS) * H =
      (PowerSeries.X * PowerSeries.derivative R E) * (U ^ r * lSer ^ a * gInv ^ (M + 1)) +
      (PowerSeries.X * PowerSeries.derivative R (U ^ r)) * (E * lSer ^ a * gInv ^ (M + 1)) +
      (PowerSeries.X * PowerSeries.derivative R (lSer ^ a)) * (E * U ^ r * gInv ^ (M + 1)) +
      (PowerSeries.X * PowerSeries.derivative R (gInv ^ (M + 1)) - ((M + 1 : ℕ) : PS) * gInv ^ (M + 1)) *
        (E * U ^ r * lSer ^ a) := by
    have hH : H = E * (U ^ r * (lSer ^ a * gInv ^ (M + 1))) := by simp only [H]; ring
    rw [hH]
    simp only [deriv_mul]
    ring
  rw [hsplit, hd1, hd2, hd3, X_mul_derivative_gInv_pow (M + 1), derivative_zSer] at hzero
  have hz_gInv : ∀ k, zSer * gInv ^ (k + 1) = PowerSeries.X * gInv ^ k := fun k => by
    unfold zSer
    rw [pow_succ', mul_assoc, ← mul_assoc gSer, gSer_mul_gInv, one_mul]
  have hterm1 : PowerSeries.coeff (M + 1)
      ((PowerSeries.X * -(PowerSeries.C sig * E)) * (U ^ r * lSer ^ a * gInv ^ (M + 1))) =
      -(sig * PowerSeries.coeff M (E * U ^ r * lSer ^ a * gInv ^ (M + 1))) := by
    have : (PowerSeries.X * -(PowerSeries.C sig * E)) * (U ^ r * lSer ^ a * gInv ^ (M + 1)) =
        -(PowerSeries.C sig * (PowerSeries.X * (E * U ^ r * lSer ^ a * gInv ^ (M + 1)))) := by ring
    rw [this, map_neg, PowerSeries.coeff_C_mul, coeff_X_mul']
  have hterm2 : PowerSeries.coeff (M + 1)
      ((PowerSeries.X * if r = 0 then 0 else (r : PS) * U ^ (r - 1) * (PowerSeries.C sig * zSer + PowerSeries.C rho * lSer)) *
        (E * lSer ^ a * gInv ^ (M + 1))) =
      if r = 0 then 0 else
        (r : R) * (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M) +
          rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1))) := by
    split_ifs with hr
    · simp
    · have hM1 : M - 1 + 2 = M + 1 := by omega
      have hrew : (PowerSeries.X * ((r : PS) * U ^ (r - 1) * (PowerSeries.C sig * zSer + PowerSeries.C rho * lSer))) *
          (E * lSer ^ a * gInv ^ (M + 1)) =
          PowerSeries.C (r : R) * (
            PowerSeries.C sig * (PowerSeries.X ^ 2 * (E * U ^ (r - 1) * lSer ^ a * gInv ^ M)) +
            PowerSeries.C rho * (PowerSeries.X * (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))) := by
        have hzg := hz_gInv M
        have : (r : PS) = PowerSeries.C (r : R) := by simp
        rw [this]
        calc
          PowerSeries.X * (PowerSeries.C (r : R) * U ^ (r - 1) * (PowerSeries.C sig * zSer + PowerSeries.C rho * lSer)) *
              (E * lSer ^ a * gInv ^ (M + 1))
            = PowerSeries.C (r : R) * (
                PowerSeries.C sig * (PowerSeries.X * (E * U ^ (r - 1) * lSer ^ a * (zSer * gInv ^ (M + 1)))) +
                PowerSeries.C rho * (PowerSeries.X * (E * U ^ (r - 1) * (lSer ^ a * lSer) * gInv ^ (M + 1)))) := by ring
          _ = PowerSeries.C (r : R) * (
                PowerSeries.C sig * (PowerSeries.X ^ 2 * (E * U ^ (r - 1) * lSer ^ a * gInv ^ M)) +
                PowerSeries.C rho * (PowerSeries.X * (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))) := by
            rw [hzg, ← pow_succ]; ring
      rw [hrew, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          coeff_X_mul']
      rw [← hM1, PowerSeries.coeff_X_pow_mul]
  have hterm3 : PowerSeries.coeff (M + 1)
      ((PowerSeries.X * if a = 0 then 0 else (a : PS) * lSer ^ (a - 1) * zSer) *
        (E * U ^ r * gInv ^ (M + 1))) =
      if a = 0 then 0 else
        (a : R) * PowerSeries.coeff (M - 1) (E * U ^ r * lSer ^ (a - 1) * gInv ^ M) := by
    split_ifs with ha
    · simp
    · have hM1 : M - 1 + 2 = M + 1 := by omega
      have hrew : (PowerSeries.X * ((a : PS) * lSer ^ (a - 1) * zSer)) * (E * U ^ r * gInv ^ (M + 1)) =
          PowerSeries.C (a : R) * (PowerSeries.X ^ 2 * (E * U ^ r * lSer ^ (a - 1) * gInv ^ M)) := by
        have hzg := hz_gInv M
        have : (a : PS) = PowerSeries.C (a : R) := by simp
        rw [this]
        calc
          PowerSeries.X * (PowerSeries.C (a : R) * lSer ^ (a - 1) * zSer) * (E * U ^ r * gInv ^ (M + 1))
            = PowerSeries.C (a : R) * (PowerSeries.X * (E * U ^ r * lSer ^ (a - 1) * (zSer * gInv ^ (M + 1)))) := by ring
          _ = PowerSeries.C (a : R) * (PowerSeries.X ^ 2 * (E * U ^ r * lSer ^ (a - 1) * gInv ^ M)) := by
            rw [hzg]; ring
      rw [hrew, PowerSeries.coeff_C_mul, ← hM1, PowerSeries.coeff_X_pow_mul]
  have hterm4 : PowerSeries.coeff (M + 1)
      ((-((M + 1 : ℕ) : PS) * (1 - PowerSeries.C sig * zSer - PowerSeries.C rho * lSer) * gInv ^ (M + 2)) *
        (E * U ^ r * lSer ^ a)) =
      ((M + 1 : ℕ) : R) * (
        -PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ a * gInv ^ (M + 2)) +
        sig * PowerSeries.coeff M (E * U ^ r * lSer ^ a * gInv ^ (M + 1)) +
        rho * PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ (a + 1) * gInv ^ (M + 2))) := by
    have hzg := hz_gInv (M + 1)
    have hrew : (-((M + 1 : ℕ) : PS) * (1 - PowerSeries.C sig * zSer - PowerSeries.C rho * lSer) * gInv ^ (M + 2)) *
        (E * U ^ r * lSer ^ a) =
        PowerSeries.C ((M + 1 : ℕ) : R) * (
          -(E * U ^ r * lSer ^ a * gInv ^ (M + 2)) +
          PowerSeries.C sig * (PowerSeries.X * (E * U ^ r * lSer ^ a * gInv ^ (M + 1))) +
          PowerSeries.C rho * (E * U ^ r * lSer ^ (a + 1) * gInv ^ (M + 2))) := by
      have : ((M + 1 : ℕ) : PS) = PowerSeries.C ((M + 1 : ℕ) : R) := by simp
      rw [this]
      calc
        (-PowerSeries.C ((M + 1 : ℕ) : R) * (1 - PowerSeries.C sig * zSer - PowerSeries.C rho * lSer) *
            gInv ^ (M + 2)) * (E * U ^ r * lSer ^ a)
          = PowerSeries.C ((M + 1 : ℕ) : R) * (
              -(E * U ^ r * lSer ^ a * gInv ^ (M + 2)) +
              PowerSeries.C sig * (E * U ^ r * lSer ^ a * (zSer * gInv ^ (M + 2))) +
              PowerSeries.C rho * (E * U ^ r * (lSer ^ a * lSer) * gInv ^ (M + 2))) := by ring
        _ = PowerSeries.C ((M + 1 : ℕ) : R) * (
              -(E * U ^ r * lSer ^ a * gInv ^ (M + 2)) +
              PowerSeries.C sig * (PowerSeries.X * (E * U ^ r * lSer ^ a * gInv ^ (M + 1))) +
              PowerSeries.C rho * (E * U ^ r * lSer ^ (a + 1) * gInv ^ (M + 2))) := by
          rw [hzg, ← pow_succ]; ring
    rw [hrew, PowerSeries.coeff_C_mul, map_add, map_add, map_neg,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_X_mul']
  rw [map_add, map_add, map_add, hterm1, hterm2, hterm3, hterm4] at hzero
  have hscale := congrArg (((M.factorial : ℚ) / (r.factorial : ℚ)) • ·) hzero
  rw [smul_zero, ← Polynomial.C_mul'] at hscale
  have hP_lhs : P (n + 1) a r =
      Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
        (((M + 1 : ℕ) : R) * PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ a * gInv ^ (M + 2))) := by
    unfold P
    have hidx : n + 1 + a + r = M + 1 := by omega
    rw [hidx, ← Polynomial.C_mul']
    have hfac : ((M + 1).factorial : ℚ) = ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ M
    rw [natCast_eq_C (M + 1), hfac]
    have : ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) / (r.factorial : ℚ) =
        ((M.factorial : ℚ) / (r.factorial : ℚ)) * ((M + 1 : ℕ) : ℚ) := by ring
    rw [this, Polynomial.C_mul, mul_assoc]
  have hP_nar : P n a r =
      Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
        PowerSeries.coeff M (E * U ^ r * lSer ^ a * gInv ^ (M + 1)) := by
    unfold P; rw [← hMdef, ← Polynomial.C_mul']
  have hP_na1r : P n (a + 1) r =
      Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
        (((M + 1 : ℕ) : R) * PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ (a + 1) * gInv ^ (M + 2))) := by
    unfold P
    have hidx : n + (a + 1) + r = M + 1 := by omega
    rw [hidx, ← Polynomial.C_mul']
    have hfac : ((M + 1).factorial : ℚ) = ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ M
    rw [natCast_eq_C (M + 1), hfac]
    have : ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) / (r.factorial : ℚ) =
        ((M.factorial : ℚ) / (r.factorial : ℚ)) * ((M + 1 : ℕ) : ℚ) := by ring
    rw [this, Polynomial.C_mul, mul_assoc]
  have hP_am1 : ((M : R) * ((a : R) * (if a = 0 then 0 else P n (a - 1) r))) =
      Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
        (if a = 0 then 0 else (a : R) * PowerSeries.coeff (M - 1) (E * U ^ r * lSer ^ (a - 1) * gInv ^ M)) := by
    split_ifs with ha
    · simp [ha]
    · unfold P
      have hidx : n + (a - 1) + r = M - 1 := by omega
      have hM1 : M - 1 + 1 = M := by omega
      rw [hidx, hM1, ← Polynomial.C_mul']
      have hfac : (M.factorial : ℚ) = (M : ℚ) * ((M - 1).factorial : ℚ) := by
        have hMpos : 1 ≤ M := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
        rw [hk, Nat.succ_sub_one]
        exact_mod_cast Nat.factorial_succ k
      rw [natCast_eq_C M, hfac]
      have : (M : ℚ) * ((M - 1).factorial : ℚ) / (r.factorial : ℚ) =
          (M : ℚ) * (((M - 1).factorial : ℚ) / (r.factorial : ℚ)) := by ring
      rw [this, Polynomial.C_mul]; ring
  have hP_rm1 :
      ((M : R) * (sig * (if r = 0 then 0 else P n a (r - 1))) +
        rho * (if r = 0 then 0 else P n (a + 1) (r - 1))) =
      Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
        (if r = 0 then 0 else
          (r : R) * (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M) +
            rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))) := by
    split_ifs with hr
    · simp
    · unfold P
      have hidx1 : n + a + (r - 1) = M - 1 := by omega
      have hidx2 : n + (a + 1) + (r - 1) = M := by omega
      have hM1 : M - 1 + 1 = M := by omega
      rw [hidx1, hidx2, hM1, ← Polynomial.C_mul', ← Polynomial.C_mul']
      have hfacM : (M.factorial : ℚ) = (M : ℚ) * ((M - 1).factorial : ℚ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
        rw [hk, Nat.succ_sub_one]
        exact_mod_cast Nat.factorial_succ k
      have hfacr : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr
        rw [hk, Nat.succ_sub_one]
        exact_mod_cast Nat.factorial_succ k
      have hrne : (r : ℚ) ≠ 0 := by positivity
      have hrfne : ((r - 1).factorial : ℚ) ≠ 0 := by positivity
      rw [natCast_eq_C M, natCast_eq_C r]
      have hq1 : (M : ℚ) * (((M - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)) =
          (M.factorial : ℚ) / (r.factorial : ℚ) * (r : ℚ) := by
        rw [hfacM, hfacr]; field_simp
      have hq2 : (M.factorial : ℚ) / ((r - 1).factorial : ℚ) =
          (M.factorial : ℚ) / (r.factorial : ℚ) * (r : ℚ) := by
        rw [hfacr]; field_simp
      calc
        Polynomial.C (M : ℚ) * (sig * (Polynomial.C (((M - 1).factorial : ℚ) / ((r - 1).factorial : ℚ)) *
              PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M))) +
            rho * (Polynomial.C ((M.factorial : ℚ) / ((r - 1).factorial : ℚ)) *
              PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))
          = Polynomial.C ((M : ℚ) * (((M - 1).factorial : ℚ) / ((r - 1).factorial : ℚ))) *
              (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M)) +
            Polynomial.C ((M.factorial : ℚ) / ((r - 1).factorial : ℚ)) *
              (rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1))) := by
            rw [Polynomial.C_mul]; ring
        _ = Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ) * (r : ℚ)) *
              (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M)) +
            Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ) * (r : ℚ)) *
              (rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1))) := by
            rw [hq1, hq2]
        _ = Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
              (Polynomial.C (r : ℚ) * (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M) +
                rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))) := by
            rw [Polynomial.C_mul]; ring
  have hMcast : ((M + 1 : ℕ) : R) - 1 = (M : R) := by push_cast; ring
  apply eq_of_sub_eq_zero
  have : P (n + 1) a r -
      ((M : R) * ((a : R) * (if a = 0 then 0 else P n (a - 1) r) +
        sig * P n a r + sig * (if r = 0 then 0 else P n a (r - 1))) +
      rho * P n (a + 1) r + rho * (if r = 0 then 0 else P n (a + 1) (r - 1))) =
    -(Polynomial.C ((M.factorial : ℚ) / (r.factorial : ℚ)) *
      (-(sig * PowerSeries.coeff M (E * U ^ r * lSer ^ a * gInv ^ (M + 1))) +
        (if r = 0 then 0 else
          (r : R) * (sig * PowerSeries.coeff (M - 1) (E * U ^ (r - 1) * lSer ^ a * gInv ^ M) +
            rho * PowerSeries.coeff M (E * U ^ (r - 1) * lSer ^ (a + 1) * gInv ^ (M + 1)))) +
        (if a = 0 then 0 else
          (a : R) * PowerSeries.coeff (M - 1) (E * U ^ r * lSer ^ (a - 1) * gInv ^ M)) +
        ((M + 1 : ℕ) : R) *
          (-PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ a * gInv ^ (M + 2)) +
            sig * PowerSeries.coeff M (E * U ^ r * lSer ^ a * gInv ^ (M + 1)) +
            rho * PowerSeries.coeff (M + 1) (E * U ^ r * lSer ^ (a + 1) * gInv ^ (M + 2))))) := by
    have h1 : (M : R) * ((a : R) * (if a = 0 then 0 else P n (a - 1) r) +
        sig * P n a r + sig * (if r = 0 then 0 else P n a (r - 1))) +
        rho * P n (a + 1) r + rho * (if r = 0 then 0 else P n (a + 1) (r - 1)) =
      ((M : R) * ((a : R) * (if a = 0 then 0 else P n (a - 1) r))) +
      ((M : R) * (sig * (if r = 0 then 0 else P n a (r - 1))) +
        rho * (if r = 0 then 0 else P n (a + 1) (r - 1))) +
      (M : R) * sig * P n a r + rho * P n (a + 1) r := by ring
    rw [h1, hP_lhs, hP_am1, hP_rm1, hP_nar, hP_na1r]
    rw [← hMcast]
    ring
  rw [this, hscale, neg_zero]

def IsPalindromic (d : ℕ) (p : R) : Prop :=
  (∀ i, d < i → p.coeff i = 0) ∧ (∀ i ≤ d, p.coeff i = p.coeff (d - i))

lemma isPalindromic_zero (d : ℕ) : IsPalindromic d 0 :=
  ⟨fun _ _ => by simp, fun _ _ => by simp⟩

lemma isPalindromic_one : IsPalindromic 0 1 := by
  refine ⟨fun i hi => by rw [Polynomial.coeff_one]; simp [Nat.ne_of_gt hi], fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this; rfl

lemma isPalindromic_add {d : ℕ} {p q : R} (hp : IsPalindromic d p) (hq : IsPalindromic d q) :
    IsPalindromic d (p + q) :=
  ⟨fun i hi => by simp [hp.1 i hi, hq.1 i hi], fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩

lemma isPalindromic_C_mul {d : ℕ} (c : ℚ) {p : R} (hp : IsPalindromic d p) :
    IsPalindromic d (Polynomial.C c * p) :=
  ⟨fun i hi => by simp [hp.1 i hi], fun i hi => by simp [hp.2 i hi]⟩

lemma isPalindromic_natCast_mul {d : ℕ} (c : ℕ) {p : R} (hp : IsPalindromic d p) :
    IsPalindromic d ((c : R) * p) := by
  simpa using isPalindromic_C_mul (c : ℚ) hp

lemma isPalindromic_sig_mul {d : ℕ} {p : R} (hp : IsPalindromic d p) :
    IsPalindromic (d + 1) (sig * p) := by
  have hc : ∀ i, (sig * p).coeff i = p.coeff i + (if i = 0 then 0 else p.coeff (i - 1)) := by
    intro i
    simp only [sig, add_mul, one_mul, Polynomial.coeff_add]
    cases i with
    | zero => simp
    | succ i => simp
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hc]
    have h1 : d < i := by omega
    rw [hp.1 i h1]
    split_ifs with h0
    · simp
    · rw [hp.1 (i - 1) (by omega)]; simp
  · rw [hc, hc]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, add_zero, Nat.sub_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [hp.1 (d + 1) (by omega), zero_add, hp.2 0 (by omega), Nat.sub_zero]
    · by_cases hd : i = d + 1
      · subst hd
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, add_zero]
        rw [hp.1 (d + 1) (by omega), zero_add, hp.2 d (by omega), Nat.sub_self]
      · have hne : d + 1 - i ≠ 0 := by omega
        simp only [h0, hne, ↓reduceIte]
        have h1 := hp.2 i (by omega)
        have h2 := hp.2 (i - 1) (by omega)
        rw [show d + 1 - i - 1 = d - i by omega, show d - (i - 1) = d + 1 - i by omega] at *
        rw [h1, h2, add_comm]

lemma isPalindromic_rho_mul {d : ℕ} {p : R} (hp : IsPalindromic d p) :
    IsPalindromic (d + 2) (rho * p) := by
  have hc : ∀ i, (rho * p).coeff i = if i = 0 then 0 else p.coeff (i - 1) := by
    intro i
    simp only [rho]
    cases i with
    | zero => simp
    | succ i => simp
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hc]
    split_ifs with h0
    · rfl
    · exact hp.1 (i - 1) (by omega)
  · rw [hc, hc]
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, Nat.sub_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
      exact (hp.1 (d + 1) (by omega)).symm
    · by_cases hd : i = d + 2
      · subst hd
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, Nat.sub_self]
        exact hp.1 (d + 1) (by omega)
      · have hne : d + 2 - i ≠ 0 := by omega
        simp only [h0, hne, ↓reduceIte]
        have h1 := hp.2 (i - 1) (by omega)
        rw [show d - (i - 1) = d + 2 - i - 1 by omega] at h1
        exact h1

lemma isPalindromic_P (n a r : ℕ) (ha : a ≤ n) : IsPalindromic (n - a) (P n a r) := by
  induction n generalizing a r with
  | zero =>
    have : a = 0 := by omega
    subst this
    cases r with
    | zero => simpa [P_zero_zero_zero] using isPalindromic_one
    | succ r =>
      rw [P_eq_zero_of_lt 0 0 (r + 1) (by omega)]
      exact isPalindromic_zero 0
  | succ n ih =>
    rw [P_recurrence]
    have h1 : IsPalindromic (n + 1 - a) ((a : R) * (if a = 0 then 0 else P n (a - 1) r)) := by
      split_ifs with h0
      · simp [isPalindromic_zero]
      · apply isPalindromic_natCast_mul
        have := ih (a - 1) r (by omega)
        rwa [show n - (a - 1) = n + 1 - a by omega] at this
    have h2 : IsPalindromic (n + 1 - a) (sig * P n a r) := by
      by_cases hle : a ≤ n
      · have := isPalindromic_sig_mul (ih a r hle)
        rwa [show n - a + 1 = n + 1 - a by omega] at this
      · rw [P_eq_zero_of_lt n a r (by omega), mul_zero]
        exact isPalindromic_zero _
    have h3 : IsPalindromic (n + 1 - a) (sig * (if r = 0 then 0 else P n a (r - 1))) := by
      split_ifs with hr
      · rw [mul_zero]; exact isPalindromic_zero _
      · by_cases hle : a ≤ n
        · have := isPalindromic_sig_mul (ih a (r - 1) hle)
          rwa [show n - a + 1 = n + 1 - a by omega] at this
        · rw [P_eq_zero_of_lt n a (r - 1) (by omega), mul_zero]
          exact isPalindromic_zero _
    have h4 : IsPalindromic (n + 1 - a) (rho * P n (a + 1) r) := by
      by_cases hle : a + 1 ≤ n
      · have := isPalindromic_rho_mul (ih (a + 1) r hle)
        rwa [show n - (a + 1) + 2 = n + 1 - a by omega] at this
      · rw [P_eq_zero_of_lt n (a + 1) r (by omega), mul_zero]
        exact isPalindromic_zero _
    have h5 : IsPalindromic (n + 1 - a) (rho * (if r = 0 then 0 else P n (a + 1) (r - 1))) := by
      split_ifs with hr
      · rw [mul_zero]; exact isPalindromic_zero _
      · by_cases hle : a + 1 ≤ n
        · have := isPalindromic_rho_mul (ih (a + 1) (r - 1) hle)
          rwa [show n - (a + 1) + 2 = n + 1 - a by omega] at this
        · rw [P_eq_zero_of_lt n (a + 1) (r - 1) (by omega), mul_zero]
          exact isPalindromic_zero _
    exact isPalindromic_add (isPalindromic_add
      (isPalindromic_natCast_mul _ (isPalindromic_add (isPalindromic_add h1 h2) h3)) h4) h5

def sc (p : R) (j : ℤ) : ℚ :=
  (if 0 ≤ j then p.coeff j.toNat else 0) - (if 0 ≤ j - 1 then p.coeff (j - 1).toNat else 0)

lemma sc_zero (j : ℤ) : sc 0 j = 0 := by simp [sc]

lemma sc_neg (p : R) (j : ℤ) (hj : j < 0) : sc p j = 0 := by
  unfold sc
  rw [if_neg (by omega), if_neg (by omega), sub_zero]

lemma sc_add (p q : R) (j : ℤ) : sc (p + q) j = sc p j + sc q j := by
  unfold sc
  split_ifs <;> simp <;> ring

lemma sc_smul (c : ℚ) (p : R) (j : ℤ) : sc (c • p) j = c * sc p j := by
  unfold sc
  split_ifs
  · simp; ring
  · simp
  · simp
  · simp

lemma sc_sum {ι : Type*} (s : Finset ι) (f : ι → R) (j : ℤ) :
    sc (∑ i ∈ s, f i) j = ∑ i ∈ s, sc (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sc_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, sc_add, ih]

lemma sc_natCast_mul (c : ℕ) (p : R) (j : ℤ) : sc ((c : R) * p) j = (c : ℚ) * sc p j := by
  rw [natCast_eq_C, Polynomial.C_mul', sc_smul]

lemma sc_sig_mul (p : R) (j : ℤ) : sc (sig * p) j = sc p j + sc p (j - 1) := by
  have hc : ∀ k : ℤ, (if 0 ≤ k then (sig * p).coeff k.toNat else 0) =
      (if 0 ≤ k then p.coeff k.toNat else 0) + (if 0 ≤ k - 1 then p.coeff (k - 1).toNat else 0) := by
    intro k
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, if_pos hk]
      have hsig : (sig * p).coeff k.toNat =
          p.coeff k.toNat + (if k.toNat = 0 then 0 else p.coeff (k.toNat - 1)) := by
        simp only [sig, add_mul, one_mul, Polynomial.coeff_add]
        cases h : k.toNat with
        | zero => simp
        | succ m => simp
      rw [hsig]
      by_cases hk1 : 0 ≤ k - 1
      · rw [if_pos hk1, if_neg (by omega)]
        have : k.toNat - 1 = (k - 1).toNat := by omega
        rw [this]
      · rw [if_neg hk1, if_pos (by omega)]
    · rw [if_neg hk, if_neg hk, if_neg (by omega), add_zero]
  unfold sc
  rw [hc j, hc (j - 1)]
  ring

lemma sc_rho_mul (p : R) (j : ℤ) : sc (rho * p) j = sc p (j - 1) := by
  have hc : ∀ k : ℤ, (if 0 ≤ k then (rho * p).coeff k.toNat else 0) =
      (if 0 ≤ k - 1 then p.coeff (k - 1).toNat else 0) := by
    intro k
    by_cases hk : 0 ≤ k
    · rw [if_pos hk]
      have hrho : (rho * p).coeff k.toNat = if k.toNat = 0 then 0 else p.coeff (k.toNat - 1) := by
        simp only [rho]
        cases h : k.toNat with
        | zero => simp
        | succ m => simp
      rw [hrho]
      by_cases hk1 : 0 ≤ k - 1
      · rw [if_pos hk1, if_neg (by omega)]
        have : k.toNat - 1 = (k - 1).toNat := by omega
        rw [this]
      · rw [if_neg hk1, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
  unfold sc
  rw [hc j, hc (j - 1)]

lemma sc_eq_zero_of_palindromic {d : ℕ} {p : R} (hp : IsPalindromic d p) {j : ℤ}
    (hj : 2 * j = (d : ℤ) + 1) : sc p j = 0 := by
  unfold sc
  have h1 : 0 ≤ j := by omega
  have h2 : 0 ≤ j - 1 := by omega
  rw [if_pos h1, if_pos h2]
  have hle : j.toNat ≤ d := by omega
  have hsub : d - j.toNat = (j - 1).toNat := by omega
  rw [hp.2 j.toNat hle, hsub, sub_self]

lemma F_eq_sc_P (n : ℕ) (a j r : ℤ)
    (ha : 0 ≤ a) (hj : 0 ≤ j) (haj : a + 2 * j ≤ (n : ℤ)) (hr : 0 ≤ r) :
    (F n a j r : ℚ) = sc (P n a.toNat r.toNat) j := by
  induction n generalizing a j r with
  | zero =>
    have ha0 : a = 0 := by omega
    have hj0 : j = 0 := by omega
    subst ha0 hj0
    rw [F_zero]
    by_cases hr0 : r = 0
    · subst hr0
      simp [P_zero_zero_zero, sc]
    · rw [if_neg (by omega)]
      have h0 : (0 : ℤ).toNat = 0 := rfl
      rw [h0, P_eq_zero_of_lt 0 0 r.toNat (by omega), sc_zero]
      simp
  | succ n ih =>
    by_cases har : a + r ≤ (n : ℤ) + 1
    · rw [F_succ, if_pos ⟨ha, hj, haj, hr, har⟩]
      rw [P_recurrence n a.toNat r.toNat]
      simp only [sc_add, sc_natCast_mul, sc_sig_mul, sc_rho_mul]
      have ha_cast : (a.toNat : ℚ) = (a : ℚ) := by exact_mod_cast Int.toNat_of_nonneg ha
      have hr_cast : (r.toNat : ℚ) = (r : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hr
      have t1 : (a : ℚ) * (F n (a - 1) j r : ℚ) =
          (a.toNat : ℚ) * sc (if a.toNat = 0 then 0 else P n (a.toNat - 1) r.toNat) j := by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · have ha_ne : a.toNat ≠ 0 := by omega
          have ha_sub : (a - 1).toNat = a.toNat - 1 := by omega
          rw [if_neg ha_ne, ha_cast, ih (a - 1) j r (by omega) hj (by omega) hr, ha_sub]
      have t2 : (F n a j r : ℚ) = sc (P n a.toNat r.toNat) j := by
        by_cases hle : a + 2 * j ≤ (n : ℤ)
        · exact ih a j r ha hj hle hr
        · rw [F_eq_zero_of_out n a j r (by omega)]
          push_cast
          by_cases han : a.toNat ≤ n
          · exact (sc_eq_zero_of_palindromic (isPalindromic_P n a.toNat r.toNat han) (by omega)).symm
          · rw [P_eq_zero_of_lt n a.toNat r.toNat (by omega), sc_zero]
      have t3 : (F n a (j - 1) r : ℚ) = sc (P n a.toNat r.toNat) (j - 1) := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [F_eq_zero_of_out n a (0 - 1) r (by omega), sc_neg _ _ (by omega)]
          simp
        · exact ih a (j - 1) r ha (by omega) (by omega) hr
      have t4 : (F n a j (r - 1) : ℚ) =
          sc (if r.toNat = 0 then 0 else P n a.toNat (r.toNat - 1)) j := by
        by_cases hr0 : r = 0
        · subst hr0
          rw [F_eq_zero_of_out n a j (0 - 1) (by omega)]
          simp [sc_zero]
        · have hr_ne : r.toNat ≠ 0 := by omega
          have hr_sub : (r - 1).toNat = r.toNat - 1 := by omega
          rw [if_neg hr_ne]
          by_cases hle : a + 2 * j ≤ (n : ℤ)
          · rw [ih a j (r - 1) ha hj hle (by omega), hr_sub]
          · rw [F_eq_zero_of_out n a j (r - 1) (by omega)]
            push_cast
            by_cases han : a.toNat ≤ n
            · exact (sc_eq_zero_of_palindromic (isPalindromic_P n a.toNat (r.toNat - 1) han) (by omega)).symm
            · rw [P_eq_zero_of_lt n a.toNat (r.toNat - 1) (by omega), sc_zero]
      have t5 : (F n a (j - 1) (r - 1) : ℚ) =
          sc (if r.toNat = 0 then 0 else P n a.toNat (r.toNat - 1)) (j - 1) := by
        by_cases hr0 : r = 0
        · subst hr0
          rw [F_eq_zero_of_out n a (j - 1) (0 - 1) (by omega)]
          simp [sc_zero]
        · have hr_ne : r.toNat ≠ 0 := by omega
          have hr_sub : (r - 1).toNat = r.toNat - 1 := by omega
          rw [if_neg hr_ne]
          by_cases hj0 : j = 0
          · subst hj0
            rw [F_eq_zero_of_out n a (0 - 1) (r - 1) (by omega), sc_neg _ _ (by omega)]
            simp
          · rw [ih a (j - 1) (r - 1) ha (by omega) (by omega) (by omega), hr_sub]
      have t6 : (F n (a + 1) (j - 1) r : ℚ) = sc (P n (a.toNat + 1) r.toNat) (j - 1) := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [F_eq_zero_of_out n (a + 1) (0 - 1) r (by omega), sc_neg _ _ (by omega)]
          simp
        · have ha_add : (a + 1).toNat = a.toNat + 1 := by omega
          rw [ih (a + 1) (j - 1) r (by omega) (by omega) (by omega) hr, ha_add]
      have t7 : (F n (a + 1) (j - 1) (r - 1) : ℚ) =
          sc (if r.toNat = 0 then 0 else P n (a.toNat + 1) (r.toNat - 1)) (j - 1) := by
        by_cases hr0 : r = 0
        · subst hr0
          rw [F_eq_zero_of_out n (a + 1) (j - 1) (0 - 1) (by omega)]
          simp [sc_zero]
        · have hr_ne : r.toNat ≠ 0 := by omega
          have ha_add : (a + 1).toNat = a.toNat + 1 := by omega
          have hr_sub : (r - 1).toNat = r.toNat - 1 := by omega
          rw [if_neg hr_ne]
          by_cases hj0 : j = 0
          · subst hj0
            rw [F_eq_zero_of_out n (a + 1) (0 - 1) (r - 1) (by omega), sc_neg _ _ (by omega)]
            simp
          · rw [ih (a + 1) (j - 1) (r - 1) (by omega) (by omega) (by omega) (by omega), ha_add, hr_sub]
      push_cast
      rw [t1, t2, t3, t4, t5, t6, t7, ha_cast, hr_cast]
      ring
    · rw [F_succ, if_neg (by omega)]
      rw [P_eq_zero_of_lt (n + 1) a.toNat r.toNat (by omega), sc_zero]
      simp

lemma P_zero_eq (k r : ℕ) :
    P k 0 r = (((k + r).factorial : ℚ) / (r.factorial : ℚ)) •
      PowerSeries.coeff k (expNegSig * (gInv - 1) ^ r * gInv ^ (k + 1)) := by
  unfold P
  simp only [add_zero, pow_zero, mul_one]
  have hrew : expNegSig * (PowerSeries.X - zSer) ^ r * gInv ^ (k + r + 1) =
      PowerSeries.X ^ r * (expNegSig * (gInv - 1) ^ r * gInv ^ (k + 1)) := by
    have h1 : (PowerSeries.X - zSer) * gInv = PowerSeries.X * (gInv - 1) := by
      unfold zSer
      calc
        (PowerSeries.X - PowerSeries.X * gSer) * gInv
          = PowerSeries.X * gInv - PowerSeries.X * (gSer * gInv) := by ring
        _ = PowerSeries.X * (gInv - 1) := by rw [gSer_mul_gInv]; ring
    have h2 : (PowerSeries.X - zSer) ^ r * gInv ^ r = PowerSeries.X ^ r * (gInv - 1) ^ r := by
      rw [← mul_pow, h1, mul_pow]
    calc
      expNegSig * (PowerSeries.X - zSer) ^ r * gInv ^ (k + r + 1)
        = expNegSig * ((PowerSeries.X - zSer) ^ r * gInv ^ r) * gInv ^ (k + 1) := by
          rw [show k + r + 1 = r + (k + 1) by omega, pow_add]; ring
      _ = PowerSeries.X ^ r * (expNegSig * (gInv - 1) ^ r * gInv ^ (k + 1)) := by
          rw [h2]; ring
  rw [hrew, PowerSeries.coeff_X_pow_mul]

lemma sum_choose_P_zero (k d : ℕ) (hk : k ≤ d + 1) :
    ∑ r ∈ Finset.range (k + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r =
      (((d + 1).factorial : ℚ) / ((d + 1 - k).factorial : ℚ)) •
        PowerSeries.coeff k (expNegSig * gInv ^ (d + 2)) := by
  set m := d + 1 - k with hmdef
  have hA : ∑ r ∈ Finset.range (min k m + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r =
      ∑ r ∈ Finset.range (k + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r := by
    apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    intro x hx hnx
    simp only [Finset.mem_range] at hx hnx
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hB : ∑ r ∈ Finset.range (min k m + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r =
      ∑ r ∈ Finset.range (m + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r := by
    apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    intro x hx hnx
    simp only [Finset.mem_range] at hx hnx
    rw [P_eq_zero_of_lt k 0 x (by omega), smul_zero]
  rw [← hA, hB]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (((d + 1).choose (k + r) : ℚ)) • P k 0 r =
      (((d + 1).factorial : ℚ) / (m.factorial : ℚ)) •
        PowerSeries.coeff k (expNegSig * gInv ^ (k + 1) * ((m.choose r : PS) * (gInv - 1) ^ r)) := by
    intro r hr
    simp only [Finset.mem_range] at hr
    rw [P_zero_eq, smul_smul]
    have hcoeff : (((d + 1).choose (k + r) : ℚ)) * (((k + r).factorial : ℚ) / (r.factorial : ℚ)) =
        (((d + 1).factorial : ℚ) / (m.factorial : ℚ)) * (m.choose r : ℚ) := by
      have h1 : ((d + 1).choose (k + r) : ℚ) * ((k + r).factorial : ℚ) * ((m - r).factorial : ℚ) =
          ((d + 1).factorial : ℚ) := by
        have hsub : d + 1 - (k + r) = m - r := by omega
        have := Nat.choose_mul_factorial_mul_factorial (show k + r ≤ d + 1 by omega)
        rw [hsub] at this
        exact_mod_cast this
      have h2 : (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) = (m.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show r ≤ m by omega)
      have hf1 : (r.factorial : ℚ) ≠ 0 := by positivity
      have hf2 : (m.factorial : ℚ) ≠ 0 := by positivity
      have hf3 : ((m - r).factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((d + 1).choose (k + r) : ℚ) * ((k + r).factorial : ℚ) * (m.factorial : ℚ) *
          ((m - r).factorial : ℚ) =
          ((d + 1).factorial : ℚ) * (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) := by
        calc
          ((d + 1).choose (k + r) : ℚ) * ((k + r).factorial : ℚ) * (m.factorial : ℚ) * ((m - r).factorial : ℚ)
            = (((d + 1).choose (k + r) : ℚ) * ((k + r).factorial : ℚ) * ((m - r).factorial : ℚ)) *
                (m.factorial : ℚ) := by ring
          _ = ((d + 1).factorial : ℚ) * ((m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ)) := by
              rw [h1, h2]
          _ = ((d + 1).factorial : ℚ) * (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) := by ring
      have h4 := mul_right_cancel₀ hf3 h3
      field_simp
      linarith
    rw [hcoeff, ← smul_smul]
    congr 1
    have hcast : (m.choose r : PS) = PowerSeries.C (Polynomial.C (m.choose r : ℚ)) := by simp
    have hrew : expNegSig * gInv ^ (k + 1) * ((m.choose r : PS) * (gInv - 1) ^ r) =
        PowerSeries.C (Polynomial.C (m.choose r : ℚ)) * (expNegSig * (gInv - 1) ^ r * gInv ^ (k + 1)) := by
      rw [hcast]; ring
    rw [hrew, PowerSeries.coeff_C_mul, Polynomial.C_mul']
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← map_sum, ← Finset.mul_sum]
  have hbin : (∑ r ∈ Finset.range (m + 1), (m.choose r : PS) * (gInv - 1) ^ r) = gInv ^ m := by
    have := add_pow (gInv - 1) (1 : PS) m
    rw [sub_add_cancel] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro r _
    simp [mul_comm]
  rw [hbin, mul_assoc, ← pow_add, show k + 1 + m = d + 2 by omega]

noncomputable def expSer {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • c ^ n

lemma coeff_expSer {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) (n : ℕ) :
    PowerSeries.coeff n (expSer c) = ((n.factorial : ℚ)⁻¹) • c ^ n := by
  simp [expSer]

lemma expSer_zero {A : Type*} [CommRing A] [Algebra ℚ A] : expSer (0 : A) = 1 := by
  apply PowerSeries.ext; intro n
  rw [coeff_expSer, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [zero_pow (Nat.succ_ne_zero n)]

lemma expSer_add {A : Type*} [CommRing A] [Algebra ℚ A] (a b : A) :
    expSer (a + b) = expSer a * expSer b := by
  apply PowerSeries.ext; intro n
  rw [coeff_expSer, PowerSeries.coeff_mul, add_pow, Finset.smul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (expSer a) * PowerSeries.coeff j (expSer b))]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [coeff_expSer, coeff_expSer, smul_mul_smul_comm]
  have hcho : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  have hf1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have hf3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hq : (n.factorial : ℚ)⁻¹ * (n.choose i : ℚ) = (i.factorial : ℚ)⁻¹ * ((n - i).factorial : ℚ)⁻¹ := by
    field_simp
    linarith
  have hcast : (n.choose i : A) = algebraMap ℚ A (n.choose i : ℚ) := by simp
  calc
    (n.factorial : ℚ)⁻¹ • (a ^ i * b ^ (n - i) * ↑(n.choose i))
      = ((n.factorial : ℚ)⁻¹ * (n.choose i : ℚ)) • (a ^ i * b ^ (n - i)) := by
        rw [hcast, mul_comm (a ^ i * b ^ (n - i)), ← Algebra.smul_def, smul_smul]
    _ = ((i.factorial : ℚ)⁻¹ * ((n - i).factorial : ℚ)⁻¹) • (a ^ i * b ^ (n - i)) := by rw [hq]

lemma expSer_pow {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) (n : ℕ) :
    (expSer c) ^ n = expSer ((n : A) * c) := by
  induction n with
  | zero => simp [expSer_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← expSer_add]
    congr 1; push_cast; ring

lemma expSer_map_ringHom {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →+* B) (hf : ∀ (q : ℚ) (x : A), f (q • x) = q • f x) (c : A) :
    PowerSeries.map f (expSer c) = expSer (f c) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_map, coeff_expSer, coeff_expSer, hf, map_pow]

lemma rescale_expSer {A : Type*} [CommRing A] [Algebra ℚ A] (r c : A) :
    PowerSeries.rescale r (expSer c) = expSer (r * c) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_rescale, coeff_expSer, coeff_expSer, mul_pow, mul_smul_comm]

lemma expNegSig_eq_expSer : expNegSig = expSer (-sig) := by
  apply PowerSeries.ext; intro n
  rw [coeff_expNegSig, coeff_expSer]
  rw [neg_eq_neg_one_mul sig, mul_pow]
  have h1 : ((-1 : R) ^ n) = Polynomial.C ((-1 : ℚ) ^ n) := by simp
  rw [← Polynomial.C_mul', ← Polynomial.C_mul', h1, ← mul_assoc, ← Polynomial.C_mul]
  congr 2; ring

lemma expSer_sub_eq_gSer :
    expSer (-Polynomial.X : R) - expSer (-1 : R) = PowerSeries.X * PowerSeries.C (1 - Polynomial.X) * gSer := by
  apply PowerSeries.ext; intro n
  rw [map_sub, coeff_expSer, coeff_expSer]
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_assoc, coeff_X_mul', PowerSeries.coeff_C_mul, coeff_gSer]
    rw [← Polynomial.C_mul', ← Polynomial.C_mul', ← Polynomial.C_mul']
    have hpow1 : (-Polynomial.X : R) ^ (n + 1) = Polynomial.C ((-1 : ℚ) ^ (n + 1)) * Polynomial.X ^ (n + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]; simp
    have hpow2 : (-1 : R) ^ (n + 1) = Polynomial.C ((-1 : ℚ) ^ (n + 1)) := by simp
    rw [hpow1, hpow2]
    have hgeom := one_sub_X_mul_geomSum n
    have hsign : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by rw [pow_succ]; ring
    rw [hsign, map_neg]
    calc
      Polynomial.C ((n + 1).factorial : ℚ)⁻¹ * (-Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X ^ (n + 1)) -
          Polynomial.C ((n + 1).factorial : ℚ)⁻¹ * -Polynomial.C ((-1 : ℚ) ^ n)
        = Polynomial.C (((-1 : ℚ) ^ n) / ((n + 1).factorial : ℚ)) * (1 - Polynomial.X ^ (n + 1)) := by
          rw [div_eq_mul_inv, Polynomial.C_mul]; ring
      _ = (1 - Polynomial.X) * (Polynomial.C ((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ)) * geomSum n) := by
          rw [← hgeom]; ring

noncomputable def invOneSub {A : Type*} [CommRing A] (c : A) : PowerSeries A :=
  PowerSeries.mk fun n => c ^ n

lemma coeff_invOneSub {A : Type*} [CommRing A] (c : A) (n : ℕ) :
    PowerSeries.coeff n (invOneSub c) = c ^ n := by simp [invOneSub]

lemma one_sub_mul_invOneSub {A : Type*} [CommRing A] (c : A) :
    (1 - PowerSeries.C c * PowerSeries.X) * invOneSub c = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [mul_assoc, mul_comm (PowerSeries.C c), mul_assoc, coeff_zero_X_mul']
    simp [coeff_invOneSub]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul', coeff_invOneSub, coeff_invOneSub]
    simp [pow_succ']

lemma invOneSub_sub {A : Type*} [CommRing A] (c d : A) :
    invOneSub c - invOneSub d = PowerSeries.C (c - d) * PowerSeries.X * invOneSub c * invOneSub d := by
  have h1 := one_sub_mul_invOneSub c
  have h2 := one_sub_mul_invOneSub d
  calc
    invOneSub c - invOneSub d
      = ((1 - PowerSeries.C d * PowerSeries.X) * invOneSub d) * invOneSub c -
        ((1 - PowerSeries.C c * PowerSeries.X) * invOneSub c) * invOneSub d := by
        rw [h1, h2, one_mul, one_mul]
    _ = PowerSeries.C (c - d) * PowerSeries.X * invOneSub c * invOneSub d := by
        rw [map_sub]; ring

lemma sum_choose_invOneSub {A : Type*} [CommRing A] (a b : A) (d : ℕ) :
    ∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : A) ^ m * (d.choose m : A)) * invOneSub (a + (m : A) * b) =
      PowerSeries.C ((-1 : A) ^ d * (d.factorial : A)) * (PowerSeries.C b * PowerSeries.X) ^ d *
        ∏ m ∈ Finset.range (d + 1), invOneSub (a + (m : A) * b) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have hsplit :
        ∑ m ∈ Finset.range (d + 2), PowerSeries.C ((-1 : A) ^ m * ((d + 1).choose m : A)) * invOneSub (a + (m : A) * b) =
        (∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : A) ^ m * (d.choose m : A)) * invOneSub (a + (m : A) * b)) -
        (∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : A) ^ m * (d.choose m : A)) * invOneSub ((a + b) + (m : A) * b)) := by
      have h1 : ∑ m ∈ Finset.range (d + 2),
            PowerSeries.C ((-1 : A) ^ m * ((d + 1).choose m : A)) * invOneSub (a + (m : A) * b) =
          invOneSub a + ∑ m ∈ Finset.range (d + 1),
            PowerSeries.C ((-1 : A) ^ (m + 1) * ((d + 1).choose (m + 1) : A)) * invOneSub (a + ((m + 1 : ℕ) : A) * b) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h2 : ∑ m ∈ Finset.range (d + 1),
            PowerSeries.C ((-1 : A) ^ m * (d.choose m : A)) * invOneSub (a + (m : A) * b) =
          invOneSub a + ∑ m ∈ Finset.range d,
            PowerSeries.C ((-1 : A) ^ (m + 1) * (d.choose (m + 1) : A)) * invOneSub (a + ((m + 1 : ℕ) : A) * b) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h3 : ∑ m ∈ Finset.range (d + 1),
            PowerSeries.C ((-1 : A) ^ (m + 1) * (d.choose (m + 1) : A)) * invOneSub (a + ((m + 1 : ℕ) : A) * b) =
          ∑ m ∈ Finset.range d,
            PowerSeries.C ((-1 : A) ^ (m + 1) * (d.choose (m + 1) : A)) * invOneSub (a + ((m + 1 : ℕ) : A) * b) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [h1, h2, ← h3, add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hab : a + ((m + 1 : ℕ) : A) * b = a + b + (m : A) * b := by push_cast; ring
      rw [hab, pow_succ]
      simp only [map_mul, map_add, map_neg, map_one]
      ring
    rw [hsplit, ih a, ih (a + b)]
    have hprod2 : ∏ m ∈ Finset.range (d + 2), invOneSub (a + (m : A) * b) =
        invOneSub a * ∏ m ∈ Finset.range (d + 1), invOneSub ((a + b) + (m : A) * b) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_comm (invOneSub a)]
      congr 1
      apply Finset.prod_congr rfl
      intro m _
      congr 1; push_cast; ring
    have hmid : ∏ m ∈ Finset.range (d + 1), invOneSub (a + (m : A) * b) =
        invOneSub a * ∏ m ∈ Finset.range d, invOneSub ((a + b) + (m : A) * b) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_comm (invOneSub a)]
      congr 1
      apply Finset.prod_congr rfl
      intro m _
      congr 1; push_cast; ring
    have hmid2 : ∏ m ∈ Finset.range (d + 1), invOneSub ((a + b) + (m : A) * b) =
        (∏ m ∈ Finset.range d, invOneSub ((a + b) + (m : A) * b)) * invOneSub (a + ((d + 1 : ℕ) : A) * b) := by
      rw [Finset.prod_range_succ]
      congr 2; push_cast; ring
    have hdiff : (∏ m ∈ Finset.range (d + 1), invOneSub (a + (m : A) * b)) -
        (∏ m ∈ Finset.range (d + 1), invOneSub ((a + b) + (m : A) * b)) =
        PowerSeries.C (-(((d + 1 : ℕ) : A) * b)) * PowerSeries.X *
          ∏ m ∈ Finset.range (d + 2), invOneSub (a + (m : A) * b) := by
      rw [hmid, hmid2, mul_comm _ (invOneSub (a + ((d + 1 : ℕ) : A) * b)), ← sub_mul,
          invOneSub_sub a (a + ((d + 1 : ℕ) : A) * b)]
      have hsub : a - (a + ((d + 1 : ℕ) : A) * b) = -(((d + 1 : ℕ) : A) * b) := by ring
      rw [hsub, hprod2, hmid2]
      ring
    rw [← mul_sub, hdiff]
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    simp only [Nat.cast_mul, map_mul, map_neg, map_one]
    ring

noncomputable def alpha (d m : ℕ) : R := (m : R) + ((d - m : ℕ) : R) * Polynomial.X

lemma alpha_eq_arith (d m : ℕ) (hm : m ≤ d) :
    alpha d m = (d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X) := by
  unfold alpha
  rw [Nat.cast_sub hm]; ring

noncomputable def hPoly (k d : ℕ) : R :=
  PowerSeries.coeff k (∏ m ∈ Finset.range (d + 1), invOneSub (alpha d m))

lemma hPoly_eq_coeff_gSer_pow (k d : ℕ) :
    hPoly k d = ((-1 : ℚ) ^ k * ((d + k).factorial : ℚ) / (d.factorial : ℚ)) •
      PowerSeries.coeff k (gSer ^ d) := by
  have h1 := sum_choose_invOneSub ((d : R) * Polynomial.X) (1 - Polynomial.X) d
  have hc1 := congrArg (PowerSeries.coeff (d + k)) h1
  have hLHS1 : PowerSeries.coeff (d + k)
      (∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : R) ^ m * (d.choose m : R)) *
        invOneSub ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X))) =
      ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m * (d.choose m : R) * (alpha d m) ^ (d + k) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_range] at hm
    rw [← alpha_eq_arith d m (by omega), PowerSeries.coeff_C_mul, coeff_invOneSub]
  have hRHS1 : PowerSeries.coeff (d + k)
      (PowerSeries.C ((-1 : R) ^ d * (d.factorial : R)) * (PowerSeries.C (1 - Polynomial.X) * PowerSeries.X) ^ d *
        ∏ m ∈ Finset.range (d + 1), invOneSub ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X))) =
      (-1 : R) ^ d * (d.factorial : R) * (1 - Polynomial.X) ^ d * hPoly k d := by
    have hprod : ∏ m ∈ Finset.range (d + 1), invOneSub ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X)) =
        ∏ m ∈ Finset.range (d + 1), invOneSub (alpha d m) := by
      apply Finset.prod_congr rfl
      intro m hm
      simp only [Finset.mem_range] at hm
      rw [alpha_eq_arith d m (by omega)]
    rw [hprod, mul_pow, ← map_pow]
    have hrew : PowerSeries.C ((-1 : R) ^ d * (d.factorial : R)) * (PowerSeries.C ((1 - Polynomial.X) ^ d) * PowerSeries.X ^ d) *
        ∏ m ∈ Finset.range (d + 1), invOneSub (alpha d m) =
        PowerSeries.C ((-1 : R) ^ d * (d.factorial : R) * (1 - Polynomial.X) ^ d) *
          (PowerSeries.X ^ d * ∏ m ∈ Finset.range (d + 1), invOneSub (alpha d m)) := by
      have hC : PowerSeries.C ((-1 : R) ^ d * (d.factorial : R)) * PowerSeries.C ((1 - Polynomial.X) ^ d) =
          PowerSeries.C ((-1 : R) ^ d * (d.factorial : R) * (1 - Polynomial.X) ^ d) := by
        rw [← map_mul]
      rw [← hC]; ring
    rw [hrew, PowerSeries.coeff_C_mul, add_comm d k, PowerSeries.coeff_X_pow_mul]
    rfl
  rw [hLHS1, hRHS1] at hc1
  have hexp : (expSer (-Polynomial.X : R) - expSer (-1 : R)) ^ d =
      PowerSeries.C ((1 - Polynomial.X) ^ d) * (PowerSeries.X ^ d * gSer ^ d) := by
    rw [expSer_sub_eq_gSer, mul_pow, mul_pow, ← map_pow]
    ring
  have hsubpow : (expSer (-Polynomial.X : R) - expSer (-1 : R)) ^ d =
      ∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : R) ^ m * (d.choose m : R)) * expSer (-alpha d m) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_range] at hm
    rw [neg_eq_neg_one_mul (expSer (-1 : R)), mul_pow, expSer_pow, expSer_pow]
    have hpow1 : (-1 : PS) ^ m = PowerSeries.C ((-1 : R) ^ m) := by simp
    have hcho : (d.choose m : PS) = PowerSeries.C (d.choose m : R) := by simp
    have hexp_mul : expSer ((m : R) * (-1 : R)) * expSer (((d - m : ℕ) : R) * (-Polynomial.X : R)) =
        expSer (-alpha d m) := by
      rw [← expSer_add]
      congr 1; unfold alpha; ring
    rw [hpow1, hcho, ← hexp_mul, map_mul]
    ring
  have hc2 := congrArg (PowerSeries.coeff (d + k)) (hsubpow.symm.trans hexp)
  have hLHS2 : PowerSeries.coeff (d + k)
      (∑ m ∈ Finset.range (d + 1), PowerSeries.C ((-1 : R) ^ m * (d.choose m : R)) * expSer (-alpha d m)) =
      Polynomial.C (((-1 : ℚ) ^ (d + k)) / ((d + k).factorial : ℚ)) *
        ∑ m ∈ Finset.range (d + 1), (-1 : R) ^ m * (d.choose m : R) * (alpha d m) ^ (d + k) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [PowerSeries.coeff_C_mul, coeff_expSer, ← Polynomial.C_mul']
    rw [neg_eq_neg_one_mul (alpha d m), mul_pow]
    have hneg : (-1 : R) ^ (d + k) = Polynomial.C ((-1 : ℚ) ^ (d + k)) := by simp
    rw [hneg, div_eq_mul_inv, Polynomial.C_mul]
    ring
  have hRHS2 : PowerSeries.coeff (d + k) (PowerSeries.C ((1 - Polynomial.X) ^ d) * (PowerSeries.X ^ d * gSer ^ d)) =
      (1 - Polynomial.X) ^ d * PowerSeries.coeff k (gSer ^ d) := by
    rw [PowerSeries.coeff_C_mul, add_comm d k, PowerSeries.coeff_X_pow_mul]
  rw [hLHS2, hRHS2, hc1] at hc2
  have h1mX : (1 - (Polynomial.X : R)) ^ d ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hcoeff := congrArg (fun p : R => p.coeff 1) h0
    simp [Polynomial.coeff_one] at hcoeff
  have hfac_ne : (d.factorial : ℚ) ≠ 0 := by positivity
  have hdk_ne : ((d + k).factorial : ℚ) ≠ 0 := by positivity
  have hcancel : Polynomial.C (((-1 : ℚ) ^ (d + k)) / ((d + k).factorial : ℚ)) *
      ((-1 : R) ^ d * (d.factorial : R) * hPoly k d) = PowerSeries.coeff k (gSer ^ d) := by
    apply mul_left_cancel₀ h1mX
    calc
      (1 - Polynomial.X) ^ d *
          (Polynomial.C ((-1 : ℚ) ^ (d + k) / ↑(d + k).factorial) * ((-1 : R) ^ d * ↑d.factorial * hPoly k d))
        = Polynomial.C ((-1 : ℚ) ^ (d + k) / ↑(d + k).factorial) *
            ((-1 : R) ^ d * ↑d.factorial * (1 - Polynomial.X) ^ d * hPoly k d) := by ring
      _ = (1 - Polynomial.X) ^ d * PowerSeries.coeff k (gSer ^ d) := hc2
  have hmul := congrArg (Polynomial.C ((-1 : ℚ) ^ k * ((d + k).factorial : ℚ) / (d.factorial : ℚ)) * ·) hcancel
  have hL : Polynomial.C ((-1 : ℚ) ^ k * ((d + k).factorial : ℚ) / (d.factorial : ℚ)) *
      (Polynomial.C ((-1 : ℚ) ^ (d + k) / ((d + k).factorial : ℚ)) * ((-1 : R) ^ d * (d.factorial : R) * hPoly k d)) =
      hPoly k d := by
    have hneg : (-1 : R) ^ d = Polynomial.C ((-1 : ℚ) ^ d) := by simp
    rw [hneg, natCast_eq_C d.factorial]
    have hq : ((-1 : ℚ) ^ k * ((d + k).factorial : ℚ) / (d.factorial : ℚ)) *
        ((-1 : ℚ) ^ (d + k) / ((d + k).factorial : ℚ)) * ((-1 : ℚ) ^ d * (d.factorial : ℚ)) = 1 := by
      have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (d + k) * (-1 : ℚ) ^ d = 1 := by
        rw [← pow_add, ← pow_add, show k + (d + k) + d = 2 * (d + k) by omega, pow_mul]
        norm_num
      field_simp
      linarith [hsign]
    calc
      Polynomial.C ((-1 : ℚ) ^ k * ↑(d + k).factorial / ↑d.factorial) *
          (Polynomial.C ((-1 : ℚ) ^ (d + k) / ↑(d + k).factorial) *
            (Polynomial.C ((-1 : ℚ) ^ d) * Polynomial.C ↑d.factorial * hPoly k d))
        = Polynomial.C (((-1 : ℚ) ^ k * ↑(d + k).factorial / ↑d.factorial) *
            ((-1 : ℚ) ^ (d + k) / ↑(d + k).factorial) * ((-1 : ℚ) ^ d * ↑d.factorial)) * hPoly k d := by
          simp only [Polynomial.C_mul]; ring
      _ = hPoly k d := by rw [hq, map_one, one_mul]
  rw [hL, Polynomial.C_mul'] at hmul
  exact hmul

noncomputable def choosePoly (r : ℕ) : Polynomial ℚ :=
  ((r.factorial : ℚ)⁻¹) • ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))

lemma choosePoly_eval_nat (r n : ℕ) : (choosePoly r).eval (n : ℚ) = (n.choose r : ℚ) := by
  unfold choosePoly
  rw [Polynomial.eval_smul, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  by_cases hr : r ≤ n
  · have hdesc : (∏ i ∈ Finset.range r, ((n : ℚ) - (i : ℚ))) = (n.descFactorial r : ℚ) := by
      clear hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        by_cases hle : r ≤ n
        · rw [Nat.cast_mul, Nat.cast_sub hle]; ring
        · have h0 : n.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h0]; simp
    rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hf : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    have hmem : n ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero hmem (sub_self (n : ℚ)), mul_zero]

lemma choosePoly_zero_eval (x : ℚ) : (choosePoly 0).eval x = 1 := by
  simp [choosePoly]

lemma choosePoly_eval_zero (r : ℕ) : (choosePoly r).eval 0 = if r = 0 then 1 else 0 := by
  have h := choosePoly_eval_nat r 0
  cases r with
  | zero => simpa using h
  | succ r => simpa using h

lemma choosePoly_vandermonde (n : ℕ) (x y : ℚ) :
    (choosePoly n).eval (x + y) =
      ∑ r ∈ Finset.range (n + 1), (choosePoly r).eval x * (choosePoly (n - r)).eval y := by
  have hinf : (Set.range (fun m : ℕ => (m : ℚ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hnat : ∀ (a : ℕ) (y : ℚ),
      (choosePoly n).eval ((a : ℚ) + y) =
        ∑ r ∈ Finset.range (n + 1), (choosePoly r).eval (a : ℚ) * (choosePoly (n - r)).eval y := by
    intro a y
    let p₁ : Polynomial ℚ := (choosePoly n).comp (Polynomial.C (a : ℚ) + Polynomial.X)
    let p₂ : Polynomial ℚ := ∑ r ∈ Finset.range (n + 1), Polynomial.C ((choosePoly r).eval (a : ℚ)) * choosePoly (n - r)
    have heq : p₁ = p₂ := by
      apply Polynomial.eq_of_infinite_eval_eq p₁ p₂
      apply hinf.mono
      rintro _ ⟨b, rfl⟩
      simp only [Set.mem_ofPred_eq, p₁, p₂, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul]
      rw [← Nat.cast_add, choosePoly_eval_nat]
      have hcv : ((a + b).choose n : ℚ) =
          ∑ r ∈ Finset.range (n + 1), (a.choose r : ℚ) * (b.choose (n - r) : ℚ) := by
        have := Nat.add_choose_eq a b n
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)] at this
        exact_mod_cast this
      rw [hcv]
      apply Finset.sum_congr rfl
      intro r _
      rw [choosePoly_eval_nat, choosePoly_eval_nat]
    have hy := congrArg (Polynomial.eval y) heq
    simpa [p₁, p₂, Polynomial.eval_comp, Polynomial.eval_finsetSum] using hy
  let q₁ : Polynomial ℚ := (choosePoly n).comp (Polynomial.X + Polynomial.C y)
  let q₂ : Polynomial ℚ := ∑ r ∈ Finset.range (n + 1), choosePoly r * Polynomial.C ((choosePoly (n - r)).eval y)
  have heq : q₁ = q₂ := by
    apply Polynomial.eq_of_infinite_eval_eq q₁ q₂
    apply hinf.mono
    rintro _ ⟨a, rfl⟩
    simp only [Set.mem_ofPred_eq, q₁, q₂, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    exact hnat a y
  have hx := congrArg (Polynomial.eval x) heq
  simpa [q₁, q₂, Polynomial.eval_comp, Polynomial.eval_finsetSum] using hx

noncomputable def binomSer (w : PS) (c : ℚ) : PS :=
  PowerSeries.mk fun k => ∑ r ∈ Finset.range (k + 1), Polynomial.C ((choosePoly r).eval c) * PowerSeries.coeff k (w ^ r)

lemma coeff_binomSer (w : PS) (c : ℚ) (k : ℕ) :
    PowerSeries.coeff k (binomSer w c) =
      ∑ r ∈ Finset.range (k + 1), Polynomial.C ((choosePoly r).eval c) * PowerSeries.coeff k (w ^ r) := by
  simp [binomSer]

lemma coeff_pow_eq_zero_of_X_dvd {w : PS} (hw : PowerSeries.X ∣ w) {k r : ℕ} (hkr : k < r) :
    PowerSeries.coeff k (w ^ r) = 0 :=
  coeff_lt_of_dvd_X_pow (pow_dvd_pow_of_dvd hw r) hkr

lemma binomSer_zero (w : PS) : binomSer w 0 = 1 := by
  apply PowerSeries.ext; intro k
  rw [coeff_binomSer, PowerSeries.coeff_one]
  cases k with
  | zero => simp [choosePoly_zero_eval]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [choosePoly_zero_eval, map_one, one_mul, pow_zero, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte, add_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [choosePoly_eval_zero (r + 1), if_neg (Nat.succ_ne_zero r), map_zero, zero_mul]

lemma binomSer_nat (w : PS) (hw : PowerSeries.X ∣ w) (d : ℕ) :
    binomSer w (d : ℚ) = (1 + w) ^ d := by
  apply PowerSeries.ext; intro k
  rw [coeff_binomSer, add_comm 1 w, add_pow, map_sum]
  have hterm : ∀ r, PowerSeries.coeff k (w ^ r * 1 ^ (d - r) * (d.choose r : PS)) =
      Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k (w ^ r) := by
    intro r
    rw [one_pow, mul_one, choosePoly_eval_nat, mul_comm]
    have hcast : (d.choose r : PS) = PowerSeries.C (Polynomial.C (d.choose r : ℚ)) := by simp
    rw [hcast, PowerSeries.coeff_C_mul]
  simp only [hterm]
  have hA : ∑ r ∈ Finset.range (min k d + 1), Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k (w ^ r) =
      ∑ r ∈ Finset.range (k + 1), Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k (w ^ r) := by
    apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    intro x hx hnx
    simp only [Finset.mem_range] at hx hnx
    rw [choosePoly_eval_nat, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hB : ∑ r ∈ Finset.range (min k d + 1), Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k (w ^ r) =
      ∑ r ∈ Finset.range (d + 1), Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k (w ^ r) := by
    apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    intro x hx hnx
    simp only [Finset.mem_range] at hx hnx
    rw [coeff_pow_eq_zero_of_X_dvd hw (by omega), mul_zero]
  rw [← hA, hB]

lemma binomSer_add (w : PS) (hw : PowerSeries.X ∣ w) (c₁ c₂ : ℚ) :
    binomSer w (c₁ + c₂) = binomSer w c₁ * binomSer w c₂ := by
  apply PowerSeries.ext; intro k
  rw [coeff_binomSer, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (binomSer w c₁) * PowerSeries.coeff j (binomSer w c₂))]
  have hinner : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i (binomSer w c₁) * PowerSeries.coeff (k - i) (binomSer w c₂) =
      ∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
        Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) *
          (PowerSeries.coeff i (w ^ r₁) * PowerSeries.coeff (k - i) (w ^ r₂)) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [coeff_binomSer, coeff_binomSer]
    have hext1 : ∑ r₁ ∈ Finset.range (i + 1), Polynomial.C ((choosePoly r₁).eval c₁) * PowerSeries.coeff i (w ^ r₁) =
        ∑ r₁ ∈ Finset.range (k + 1), Polynomial.C ((choosePoly r₁).eval c₁) * PowerSeries.coeff i (w ^ r₁) := by
      apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
      intro x hx hnx; simp only [Finset.mem_range] at hx hnx
      rw [coeff_pow_eq_zero_of_X_dvd hw (by omega), mul_zero]
    have hext2 : ∑ r₂ ∈ Finset.range (k - i + 1), Polynomial.C ((choosePoly r₂).eval c₂) * PowerSeries.coeff (k - i) (w ^ r₂) =
        ∑ r₂ ∈ Finset.range (k + 1), Polynomial.C ((choosePoly r₂).eval c₂) * PowerSeries.coeff (k - i) (w ^ r₂) := by
      apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
      intro x hx hnx; simp only [Finset.mem_range] at hx hnx
      rw [coeff_pow_eq_zero_of_X_dvd hw (by omega), mul_zero]
    rw [hext1, hext2, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [Polynomial.C_mul]; ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_comm]
  have hswap2 : (∑ r₁ ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
      Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) *
        (PowerSeries.coeff i (w ^ r₁) * PowerSeries.coeff (k - i) (w ^ r₂))) =
      ∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
        Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) *
          PowerSeries.coeff k (w ^ (r₁ + r₂)) := by
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← Finset.mul_sum, pow_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (w ^ r₁) * PowerSeries.coeff j (w ^ r₂))]
  rw [hswap2]
  have hgroup : (∑ r ∈ Finset.range (k + 1),
      Polynomial.C ((choosePoly r).eval (c₁ + c₂)) * PowerSeries.coeff k (w ^ r)) =
      ∑ r ∈ Finset.range (k + 1), ∑ r₁ ∈ Finset.range (r + 1),
        Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly (r - r₁)).eval c₂) *
          PowerSeries.coeff k (w ^ (r₁ + (r - r₁))) := by
    apply Finset.sum_congr rfl; intro r _
    rw [choosePoly_vandermonde, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r₁ hr₁
    simp only [Finset.mem_range] at hr₁
    rw [show r₁ + (r - r₁) = r by omega]
  rw [hgroup]
  symm
  have htri : (∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k + 1),
      Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) * PowerSeries.coeff k (w ^ (r₁ + r₂))) =
      ∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k - r₁ + 1),
        Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) * PowerSeries.coeff k (w ^ (r₁ + r₂)) := by
    apply Finset.sum_congr rfl; intro r₁ hr₁
    simp only [Finset.mem_range] at hr₁
    symm
    apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
    intro x hx hnx; simp only [Finset.mem_range] at hx hnx
    rw [coeff_pow_eq_zero_of_X_dvd hw (by omega), mul_zero]
  rw [htri]
  have hL : (∑ r₁ ∈ Finset.range (k + 1), ∑ r₂ ∈ Finset.range (k - r₁ + 1),
      Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly r₂).eval c₂) * PowerSeries.coeff k (w ^ (r₁ + r₂))) =
      ∑ p ∈ (Finset.range (k + 1)).sigma (fun r₁ => Finset.range (k - r₁ + 1)),
        Polynomial.C ((choosePoly p.1).eval c₁ * (choosePoly p.2).eval c₂) * PowerSeries.coeff k (w ^ (p.1 + p.2)) :=
    (Finset.sum_sigma (Finset.range (k + 1)) (fun r₁ => Finset.range (k - r₁ + 1))
      (fun p => Polynomial.C ((choosePoly p.1).eval c₁ * (choosePoly p.2).eval c₂) * PowerSeries.coeff k (w ^ (p.1 + p.2)))).symm
  have hR : (∑ r ∈ Finset.range (k + 1), ∑ r₁ ∈ Finset.range (r + 1),
      Polynomial.C ((choosePoly r₁).eval c₁ * (choosePoly (r - r₁)).eval c₂) * PowerSeries.coeff k (w ^ (r₁ + (r - r₁)))) =
      ∑ q ∈ (Finset.range (k + 1)).sigma (fun r => Finset.range (r + 1)),
        Polynomial.C ((choosePoly q.2).eval c₁ * (choosePoly (q.1 - q.2)).eval c₂) * PowerSeries.coeff k (w ^ (q.2 + (q.1 - q.2))) :=
    (Finset.sum_sigma (Finset.range (k + 1)) (fun r => Finset.range (r + 1))
      (fun q => Polynomial.C ((choosePoly q.2).eval c₁ * (choosePoly (q.1 - q.2)).eval c₂) * PowerSeries.coeff k (w ^ (q.2 + (q.1 - q.2))))).symm
  rw [hL, hR]
  apply Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h2
    congr 1; omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp [show q.2 + (q.1 - q.2) = q.1 by omega]
  · intro p _
    simp

lemma X_dvd_gSer_sub_one : PowerSeries.X ∣ (gSer - 1) := by
  rw [PowerSeries.X_dvd_iff]
  simp [constantCoeff_gSer]

lemma binomSer_neg_nat_gSer (d : ℕ) : binomSer (gSer - 1) (-(d : ℚ)) = gInv ^ d := by
  have h1 : binomSer (gSer - 1) (-(d : ℚ)) * gSer ^ d = 1 := by
    have hpos : binomSer (gSer - 1) (d : ℚ) = gSer ^ d := by
      rw [binomSer_nat _ X_dvd_gSer_sub_one, add_sub_cancel]
    rw [← hpos, ← binomSer_add _ X_dvd_gSer_sub_one, neg_add_cancel, binomSer_zero]
  calc
    binomSer (gSer - 1) (-(d : ℚ))
      = (binomSer (gSer - 1) (-(d : ℚ)) * gSer ^ d) * gInv ^ d := by
        rw [mul_assoc, ← mul_pow, gSer_mul_gInv, one_pow, mul_one]
    _ = gInv ^ d := by rw [h1, one_mul]

noncomputable def risingPoly (k : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))

lemma risingPoly_eval_nat (k d : ℕ) :
    (risingPoly k).eval (d : ℚ) = ((d + k).factorial : ℚ) / (d.factorial : ℚ) := by
  unfold risingPoly
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  induction k with
  | zero =>
    have hf : (d.factorial : ℚ) ≠ 0 := by positivity
    simp [div_self hf]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show d + (k + 1) = (d + k) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

lemma risingPoly_eval_neg_nat (k d : ℕ) (hd : 1 ≤ d) (hk : k ≤ d - 1) :
    (-1 : ℚ) ^ k * (risingPoly k).eval (-(d : ℚ)) =
      ((d - 1).factorial : ℚ) / ((d - 1 - k).factorial : ℚ) := by
  unfold risingPoly
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  induction k with
  | zero =>
    have hf : ((d - 1).factorial : ℚ) ≠ 0 := by positivity
    simp [div_self hf]
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hrearr : (-1 : ℚ) ^ k * -1 * ((∏ x ∈ Finset.range k, (-(d : ℚ) + ((x + 1 : ℕ) : ℚ))) * (-(d : ℚ) + ((k + 1 : ℕ) : ℚ))) =
        ((-1 : ℚ) ^ k * ∏ x ∈ Finset.range k, (-(d : ℚ) + ((x + 1 : ℕ) : ℚ))) * ((-(d : ℚ) + ((k + 1 : ℕ) : ℚ)) * -1) := by ring
    rw [hrearr, ih (by omega)]
    have hfac : ((d - 1 - k).factorial : ℚ) = ((d - 1 - k : ℕ) : ℚ) * ((d - 1 - (k + 1)).factorial : ℚ) := by
      have hsucc : d - 1 - k = (d - 1 - (k + 1)) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]
      push_cast; rfl
    have hsub : (-(d : ℚ) + ((k + 1 : ℕ) : ℚ)) * (-1 : ℚ) = ((d - 1 - k : ℕ) : ℚ) := by
      have hcast : ((d - 1 - k : ℕ) : ℚ) = (d : ℚ) - 1 - (k : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hd]; push_cast; ring
      rw [hcast]; push_cast; ring
    have hf1 : ((d - 1 - k : ℕ) : ℚ) ≠ 0 := by
      have : 0 < d - 1 - k := by omega
      positivity
    have hf2 : ((d - 1 - (k + 1)).factorial : ℚ) ≠ 0 := by positivity
    calc
      ((d - 1).factorial : ℚ) / ((d - 1 - k).factorial : ℚ) * ((-↑d + ↑(k + 1)) * -1)
        = ((d - 1).factorial : ℚ) / (((d - 1 - k : ℕ) : ℚ) * ((d - 1 - (k + 1)).factorial : ℚ)) *
            ((d - 1 - k : ℕ) : ℚ) := by rw [hfac, hsub]
      _ = ((d - 1).factorial : ℚ) / ((d - 1 - (k + 1)).factorial : ℚ) := by field_simp

lemma eval_map_C (p : Polynomial ℚ) (q : ℚ) :
    (p.map (Polynomial.C : ℚ →+* R)).eval (Polynomial.C q) = Polynomial.C (p.eval q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial n a => simp [Polynomial.eval_monomial]

noncomputable def Q (k : ℕ) : Polynomial R :=
  (((-1 : ℚ) ^ k • risingPoly k).map Polynomial.C) *
    ∑ r ∈ Finset.range (k + 1),
      ((choosePoly r).map Polynomial.C) * Polynomial.C (PowerSeries.coeff k ((gSer - 1) ^ r))

lemma Q_eval_nat (k d : ℕ) : (Q k).eval (Polynomial.C (d : ℚ)) = hPoly k d := by
  unfold Q
  rw [Polynomial.eval_mul, eval_map_C, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, eval_map_C, Polynomial.eval_C]
  rw [Polynomial.eval_smul, smul_eq_mul, risingPoly_eval_nat]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      Polynomial.C ((choosePoly r).eval (d : ℚ)) * PowerSeries.coeff k ((gSer - 1) ^ r) =
      PowerSeries.coeff k (gSer ^ d) := by
    have := congrArg (PowerSeries.coeff k) (binomSer_nat (gSer - 1) X_dvd_gSer_sub_one d)
    rw [coeff_binomSer, add_sub_cancel] at this
    exact this
  rw [hsum, Polynomial.C_mul', hPoly_eq_coeff_gSer_pow]
  congr 1; ring

lemma Q_eval_neg_nat (k d : ℕ) (hd : 1 ≤ d) (hk : k ≤ d - 1) :
    (Q k).eval (Polynomial.C (-(d : ℚ))) =
      (((d - 1).factorial : ℚ) / ((d - 1 - k).factorial : ℚ)) • PowerSeries.coeff k (gInv ^ d) := by
  unfold Q
  rw [Polynomial.eval_mul, eval_map_C, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, eval_map_C, Polynomial.eval_C]
  rw [Polynomial.eval_smul, smul_eq_mul, risingPoly_eval_neg_nat k d hd hk]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      Polynomial.C ((choosePoly r).eval (-(d : ℚ))) * PowerSeries.coeff k ((gSer - 1) ^ r) =
      PowerSeries.coeff k (gInv ^ d) := by
    have := congrArg (PowerSeries.coeff k) (binomSer_neg_nat_gSer d)
    rw [coeff_binomSer] at this
    exact this
  rw [hsum, Polynomial.C_mul']

abbrev S := Polynomial R

noncomputable def qSer : PS :=
  PowerSeries.mk fun m => (((m + 1).factorial : ℚ)⁻¹) • (1 - (Polynomial.X : R)) ^ m

lemma coeff_qSer (m : ℕ) :
    PowerSeries.coeff m qSer = (((m + 1).factorial : ℚ)⁻¹) • (1 - (Polynomial.X : R)) ^ m := by
  simp [qSer]

lemma constantCoeff_qSer : PowerSeries.constantCoeff qSer = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qSer]
  simp

lemma isUnit_qSer : IsUnit qSer := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qSer]
  exact isUnit_one

noncomputable def qSerInv : PS := ↑(isUnit_qSer.unit⁻¹)

lemma qSer_mul_qSerInv : qSer * qSerInv = 1 := by simp [qSerInv]

lemma X_mul_qSer : PowerSeries.X * PowerSeries.C (1 - (Polynomial.X : R)) * qSer =
    expSer (1 - (Polynomial.X : R)) - 1 := by
  apply PowerSeries.ext; intro n
  rw [map_sub (PowerSeries.coeff n), coeff_expSer, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [mul_assoc, coeff_zero_X_mul']
    simp
  | succ n =>
    rw [mul_assoc, coeff_X_mul', PowerSeries.coeff_C_mul, coeff_qSer,
        if_neg (Nat.succ_ne_zero n), sub_zero, pow_succ', mul_smul_comm]

lemma expSer_one_sub_X_sub_one_ne_zero : expSer (1 - (Polynomial.X : R)) - 1 ≠ 0 := by
  intro h0
  have hc := congrArg (PowerSeries.coeff 1) h0
  simp only [map_sub, coeff_expSer, PowerSeries.coeff_one, Nat.factorial_one, Nat.cast_one,
    inv_one, one_smul, pow_one, one_ne_zero, ↓reduceIte, sub_zero, map_zero] at hc
  have h1 := congrArg (fun p : R => p.coeff 1) hc
  simp [Polynomial.coeff_one] at h1

noncomputable def numSer : PowerSeries S :=
  PowerSeries.mk fun m =>
    (((m + 1).factorial : ℚ)⁻¹) • ((Polynomial.X + 1 : S) ^ (m + 1) * Polynomial.C ((1 - (Polynomial.X : R)) ^ m))

lemma X_mul_numSer :
    PowerSeries.X * PowerSeries.C (Polynomial.C (1 - (Polynomial.X : R)) : S) * numSer =
      expSer ((Polynomial.X + 1 : S) * Polynomial.C (1 - (Polynomial.X : R))) - 1 := by
  apply PowerSeries.ext; intro n
  rw [map_sub (PowerSeries.coeff n), coeff_expSer, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [mul_assoc, coeff_zero_X_mul']
    simp
  | succ n =>
    rw [mul_assoc, coeff_X_mul', PowerSeries.coeff_C_mul]
    simp only [numSer, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [mul_smul_comm]
    exact congrArg (((n + 1).factorial : ℚ)⁻¹ • ·) (by
      rw [mul_pow, ← map_pow, pow_succ' (1 - (Polynomial.X : R)), map_mul]; ring)

noncomputable def E_sum : PowerSeries S :=
  expSer (Polynomial.C (Polynomial.X : R) * (Polynomial.X : S)) * numSer * qSerInv.map Polynomial.C

lemma C_smul_rat (q : ℚ) (p : R) : (Polynomial.C (q • p) : S) = q • (Polynomial.C p : S) := by
  ext n; simp

lemma eval_smul_rat (c : R) (q : ℚ) (p : S) :
    (Polynomial.evalRingHom c) (q • p) = q • (Polynomial.evalRingHom c) p := by
  simp [Polynomial.eval_smul]

lemma exp_sub_one_mul_E_sum :
    (expSer (Polynomial.C (1 - (Polynomial.X : R)) : S) - 1) * E_sum =
      expSer ((Polynomial.X : S) + Polynomial.C (1 - (Polynomial.X : R))) -
        expSer (Polynomial.C (Polynomial.X : R) * (Polynomial.X : S)) := by
  have hq : expSer (Polynomial.C (1 - (Polynomial.X : R)) : S) - 1 =
      PowerSeries.X * PowerSeries.C (Polynomial.C (1 - (Polynomial.X : R)) : S) * PowerSeries.map Polynomial.C qSer := by
    have hmap := congrArg (PowerSeries.map (Polynomial.C : R →+* S)) X_mul_qSer
    rw [map_mul, map_mul, PowerSeries.map_X, PowerSeries.map_C,
        map_sub (PowerSeries.map (Polynomial.C : R →+* S)),
        map_one (PowerSeries.map (Polynomial.C : R →+* S)),
        expSer_map_ringHom Polynomial.C C_smul_rat] at hmap
    exact hmap.symm
  have hinv : PowerSeries.map (Polynomial.C : R →+* S) qSer * PowerSeries.map (Polynomial.C : R →+* S) qSerInv = 1 := by
    rw [← map_mul, qSer_mul_qSerInv, map_one]
  set A : PowerSeries S := PowerSeries.X * PowerSeries.C (Polynomial.C (1 - (Polynomial.X : R)) : S)
  set B : PowerSeries S := expSer (Polynomial.C (Polynomial.X : R) * (Polynomial.X : S))
  have hrearr : (A * PowerSeries.map Polynomial.C qSer) * (B * numSer * PowerSeries.map Polynomial.C qSerInv) =
      B * (A * numSer) * (PowerSeries.map Polynomial.C qSer * PowerSeries.map Polynomial.C qSerInv) := by ring
  calc
    (expSer (Polynomial.C (1 - (Polynomial.X : R)) : S) - 1) * E_sum
      = (A * PowerSeries.map Polynomial.C qSer) * (B * numSer * PowerSeries.map Polynomial.C qSerInv) := by
        rw [hq]; rfl
    _ = B * (A * numSer) * (PowerSeries.map Polynomial.C qSer * PowerSeries.map Polynomial.C qSerInv) := hrearr
    _ = B * (expSer ((Polynomial.X + 1 : S) * Polynomial.C (1 - (Polynomial.X : R))) - 1) := by
        rw [X_mul_numSer, hinv, mul_one]
    _ = expSer (Polynomial.C (Polynomial.X : R) * (Polynomial.X : S) +
          (Polynomial.X + 1 : S) * Polynomial.C (1 - (Polynomial.X : R))) - B := by
        rw [mul_sub, mul_one, ← expSer_add]
    _ = expSer ((Polynomial.X : S) + Polynomial.C (1 - (Polynomial.X : R))) - B := by
        congr 2; rw [map_sub, map_one]; ring

noncomputable def P_pow (r : ℕ) : S := (r.factorial : ℚ) • PowerSeries.coeff r E_sum

lemma P_pow_eval_nat (r d : ℕ) :
    (P_pow r).eval (Polynomial.C (d : ℚ)) = ∑ m ∈ Finset.range (d + 1), (alpha d m) ^ r := by
  let ev : S →+* R := Polynomial.evalRingHom (Polynomial.C (d : ℚ))
  have hev : ∀ p : S, ev p = p.eval (Polynomial.C (d : ℚ)) := fun _ => rfl
  have hmap := congrArg (PowerSeries.map ev) exp_sub_one_mul_E_sum
  simp only [map_mul, map_sub, map_one, expSer_map_ringHom ev (eval_smul_rat _)] at hmap
  have hev_C : ∀ p : R, ev (Polynomial.C p) = p := fun p => Polynomial.eval_C
  have hev_X : ev (Polynomial.X : S) = (d : R) := by rw [hev, Polynomial.eval_X, natCast_eq_C]
  simp only [map_add, map_sub, map_one, hev_C, hev_X] at hmap
  have htele : (expSer (1 - (Polynomial.X : R)) - 1) *
      ∑ m ∈ Finset.range (d + 1), expSer (alpha d m) =
      expSer ((d : R) + (1 - (Polynomial.X : R))) - expSer ((Polynomial.X : R) * (d : R)) := by
    rw [Finset.mul_sum]
    have hstep : ∀ m ∈ Finset.range (d + 1),
        (expSer (1 - (Polynomial.X : R)) - 1) * expSer (alpha d m) =
        expSer ((d : R) * Polynomial.X + ((m + 1 : ℕ) : R) * (1 - Polynomial.X)) -
          expSer ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X)) := by
      intro m hm
      simp only [Finset.mem_range] at hm
      rw [alpha_eq_arith d m (by omega), sub_mul, one_mul, ← expSer_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun m => expSer ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X)))]
    congr 2
    · push_cast; ring
    · simp [mul_comm]
  have heq_ser : PowerSeries.map ev E_sum = ∑ m ∈ Finset.range (d + 1), expSer (alpha d m) :=
    mul_left_cancel₀ expSer_one_sub_X_sub_one_ne_zero (hmap.trans htele.symm)
  have hc := congrArg (PowerSeries.coeff r) heq_ser
  rw [PowerSeries.coeff_map, map_sum] at hc
  unfold P_pow
  rw [Polynomial.eval_smul]
  change (r.factorial : ℚ) • ev (PowerSeries.coeff r E_sum) = _
  rw [hc, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [coeff_expSer, smul_smul]
  have hf : (r.factorial : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hf, one_smul]

lemma P_pow_eval_neg_nat (r d : ℕ) (hd : 1 ≤ d) :
    (P_pow r).eval (Polynomial.C (-(d : ℚ))) =
      (-1 : ℚ) ^ (r + 1) • ∑ m ∈ Finset.Ico 1 d, (alpha d m) ^ r := by
  let ev : S →+* R := Polynomial.evalRingHom (Polynomial.C (-(d : ℚ)))
  have hev : ∀ p : S, ev p = p.eval (Polynomial.C (-(d : ℚ))) := fun _ => rfl
  have hmap := congrArg (fun f => PowerSeries.rescale (-1 : R) (PowerSeries.map ev f)) exp_sub_one_mul_E_sum
  simp only [map_mul, map_sub, map_one, expSer_map_ringHom ev (eval_smul_rat _), rescale_expSer] at hmap
  have hev_C : ∀ p : R, ev (Polynomial.C p) = p := fun p => Polynomial.eval_C
  have hev_X : ev (Polynomial.X : S) = -(d : R) := by rw [hev, Polynomial.eval_X, map_neg, natCast_eq_C]
  simp only [map_add, map_sub, map_one, hev_C, hev_X] at hmap
  have hmul := congrArg (-expSer (1 - (Polynomial.X : R)) * ·) hmap
  have hL : -expSer (1 - (Polynomial.X : R)) * ((expSer ((-1 : R) * (1 - Polynomial.X)) - 1) *
      PowerSeries.rescale (-1 : R) (PowerSeries.map ev E_sum)) =
      (expSer (1 - (Polynomial.X : R)) - 1) * PowerSeries.rescale (-1 : R) (PowerSeries.map ev E_sum) := by
    have hprod : -expSer (1 - (Polynomial.X : R)) * (expSer ((-1 : R) * (1 - Polynomial.X)) - 1) =
        expSer (1 - (Polynomial.X : R)) - 1 := by
      have h0 : (1 - (Polynomial.X : R)) + (-1 : R) * (1 - Polynomial.X) = 0 := by ring
      have h1 : expSer (1 - (Polynomial.X : R)) * expSer ((-1 : R) * (1 - Polynomial.X)) = 1 := by
        rw [← expSer_add, h0, expSer_zero]
      rw [mul_sub, mul_one, neg_mul, h1, neg_sub_neg, sub_eq_add_neg]
    rw [← mul_assoc, hprod]
  have hR : -expSer (1 - (Polynomial.X : R)) *
      (expSer ((-1 : R) * (-(d : R) + (1 - Polynomial.X))) - expSer ((-1 : R) * (Polynomial.X * -(d : R)))) =
      (expSer (1 - (Polynomial.X : R)) - 1) * (- ∑ m ∈ Finset.Ico 1 d, expSer (alpha d m)) := by
    have h1 : expSer (1 - (Polynomial.X : R)) * expSer ((-1 : R) * (-(d : R) + (1 - Polynomial.X))) = expSer (d : R) := by
      rw [← expSer_add]; congr 1; ring
    have h2 : expSer (1 - (Polynomial.X : R)) * expSer ((-1 : R) * (Polynomial.X * -(d : R))) =
        expSer ((d : R) * Polynomial.X + 1 * (1 - Polynomial.X)) := by
      rw [← expSer_add]; congr 1; ring
    have hLHS_rew : -expSer (1 - (Polynomial.X : R)) *
        (expSer ((-1 : R) * (-(d : R) + (1 - Polynomial.X))) - expSer ((-1 : R) * (Polynomial.X * -(d : R)))) =
        -(expSer (d : R) - expSer ((d : R) * Polynomial.X + 1 * (1 - Polynomial.X))) := by
      rw [neg_mul, mul_sub, h1, h2]
    rw [hLHS_rew, mul_neg]
    congr 1
    rw [Finset.mul_sum]
    have hstep : ∀ m ∈ Finset.Ico 1 d,
        (expSer (1 - (Polynomial.X : R)) - 1) * expSer (alpha d m) =
        expSer ((d : R) * Polynomial.X + ((m + 1 : ℕ) : R) * (1 - Polynomial.X)) -
          expSer ((d : R) * Polynomial.X + (m : R) * (1 - Polynomial.X)) := by
      intro m hm
      simp only [Finset.mem_Ico] at hm
      rw [alpha_eq_arith d m (by omega), sub_mul, one_mul, ← expSer_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_Ico_eq_sum_range]
    have htele : ∑ k ∈ Finset.range (d - 1),
        (expSer ((d : R) * Polynomial.X + (((1 + k) + 1 : ℕ) : R) * (1 - Polynomial.X)) -
          expSer ((d : R) * Polynomial.X + ((1 + k : ℕ) : R) * (1 - Polynomial.X))) =
        expSer ((d : R) * Polynomial.X + ((1 + (d - 1) : ℕ) : R) * (1 - Polynomial.X)) -
          expSer ((d : R) * Polynomial.X + ((1 + 0 : ℕ) : R) * (1 - Polynomial.X)) :=
      Finset.sum_range_sub (fun k => expSer ((d : R) * Polynomial.X + ((1 + k : ℕ) : R) * (1 - Polynomial.X))) (d - 1)
    rw [htele, show 1 + (d - 1) = d by omega]
    have hd1 : (d : R) * Polynomial.X + (d : R) * (1 - Polynomial.X) = (d : R) := by ring
    rw [hd1]; simp
  have heq_ser : PowerSeries.rescale (-1 : R) (PowerSeries.map ev E_sum) =
      - ∑ m ∈ Finset.Ico 1 d, expSer (alpha d m) :=
    mul_left_cancel₀ expSer_one_sub_X_sub_one_ne_zero (hL.symm.trans (hmul.trans hR))
  have hc := congrArg (PowerSeries.coeff r) heq_ser
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, map_neg, map_sum] at hc
  have hscale := congrArg (fun p : R => ((-1 : ℚ) ^ r * (r.factorial : ℚ)) • p) hc
  unfold P_pow
  rw [Polynomial.eval_smul]
  change (r.factorial : ℚ) • ev (PowerSeries.coeff r E_sum) = _
  have hLHS : ((-1 : ℚ) ^ r * (r.factorial : ℚ)) • ((-1 : R) ^ r * ev (PowerSeries.coeff r E_sum)) =
      (r.factorial : ℚ) • ev (PowerSeries.coeff r E_sum) := by
    have hneg : (-1 : R) ^ r = Polynomial.C ((-1 : ℚ) ^ r) := by simp
    rw [hneg, ← Polynomial.C_mul', ← Polynomial.C_mul', ← mul_assoc, ← Polynomial.C_mul]
    have hsq : (-1 : ℚ) ^ r * (r.factorial : ℚ) * (-1 : ℚ) ^ r = (r.factorial : ℚ) := by
      have : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℚ) ^ r * (r.factorial : ℚ) * (-1 : ℚ) ^ r
          = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * (r.factorial : ℚ) := by ring
        _ = (r.factorial : ℚ) := by rw [this, one_mul]
    rw [hsq]
  rw [← hLHS, hscale, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [coeff_expSer, smul_smul, ← neg_smul, pow_succ]
  have hf : (r.factorial : ℚ) ≠ 0 := by positivity
  congr 1; field_simp

lemma constantCoeff_invOneSub (c : R) : PowerSeries.constantCoeff (invOneSub c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSub, pow_zero]

lemma derivative_invOneSub (c : R) :
    PowerSeries.derivative R (invOneSub c) = PowerSeries.C c * invOneSub c * invOneSub c := by
  have h : PowerSeries.derivative R ((1 - PowerSeries.C c * PowerSeries.X) * invOneSub c) = 0 := by
    rw [one_sub_mul_invOneSub, deriv_one]
  rw [deriv_mul, map_sub, deriv_one, deriv_mul, PowerSeries.derivative_C, PowerSeries.derivative_X] at h
  simp only [mul_zero, add_zero, mul_one, zero_sub] at h
  have h2 := congrArg (invOneSub c * ·) h
  simp only [mul_zero, mul_add] at h2
  have h3 : invOneSub c * ((1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative R (invOneSub c)) =
      PowerSeries.derivative R (invOneSub c) := by
    rw [← mul_assoc, mul_comm (invOneSub c), one_sub_mul_invOneSub, one_mul]
  rw [h3] at h2
  have h4 := eq_neg_of_add_eq_zero_left h2
  rw [h4, mul_neg, mul_neg, neg_neg, mul_comm (invOneSub c) (PowerSeries.C c),
      ← mul_assoc, mul_comm (invOneSub c) (PowerSeries.C c)]

lemma derivative_prod_invOneSub {ι : Type*} (s : Finset ι) (f : ι → R) :
    PowerSeries.derivative R (∏ i ∈ s, invOneSub (f i)) =
      (∏ i ∈ s, invOneSub (f i)) * ∑ i ∈ s, PowerSeries.C (f i) * invOneSub (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, deriv_mul, ih, derivative_invOneSub]
    ring

lemma newton_h {ι : Type*} (s : Finset ι) (f : ι → R) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) • PowerSeries.coeff (k + 1) (∏ i ∈ s, invOneSub (f i)) =
      ∑ r ∈ Finset.range (k + 1),
        (∑ i ∈ s, (f i) ^ (r + 1)) * PowerSeries.coeff (k - r) (∏ i ∈ s, invOneSub (f i)) := by
  have hc := congrArg (PowerSeries.coeff k) (derivative_prod_invOneSub s f)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (∏ i ∈ s, invOneSub (f i)) *
          PowerSeries.coeff b (∑ i ∈ s, PowerSeries.C (f i) * invOneSub (f i)))] at hc
  have hL : ((k + 1 : ℕ) : ℚ) • PowerSeries.coeff (k + 1) (∏ i ∈ s, invOneSub (f i)) =
      PowerSeries.coeff (k + 1) (∏ i ∈ s, invOneSub (f i)) * ((k : R) + 1) := by
    rw [← Polynomial.C_mul', ← Nat.cast_succ, natCast_eq_C, mul_comm]
  rw [hL, hc]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl; intro r hr
  simp only [Finset.mem_range] at hr
  have hsub1 : k.succ - 1 - r = k - r := by omega
  have hsub2 : k - (k - r) = r := by omega
  rw [hsub1, hsub2, map_sum, mul_comm]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [PowerSeries.coeff_C_mul, coeff_invOneSub, pow_succ']

lemma derivative_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → R) :
    PowerSeries.derivative R (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) =
      (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
        ∑ i ∈ s, PowerSeries.C (f i) * invOneSub (-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, deriv_mul, ih]
    have hd : PowerSeries.derivative R (1 + PowerSeries.C (f a) * PowerSeries.X) = PowerSeries.C (f a) := by
      rw [map_add, deriv_one, deriv_mul, PowerSeries.derivative_C, PowerSeries.derivative_X]
      simp
    have hinv : (1 + PowerSeries.C (f a) * PowerSeries.X) * invOneSub (-f a) = 1 := by
      have := one_sub_mul_invOneSub (-f a)
      rw [map_neg] at this
      simpa [sub_neg_eq_add] using this
    rw [hd]
    calc
      (1 + PowerSeries.C (f a) * PowerSeries.X) *
            ((∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
              ∑ i ∈ s, PowerSeries.C (f i) * invOneSub (-f i)) +
          (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) * PowerSeries.C (f a)
        = (1 + PowerSeries.C (f a) * PowerSeries.X) *
            ((∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
              ∑ i ∈ s, PowerSeries.C (f i) * invOneSub (-f i)) +
          (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
            (((1 + PowerSeries.C (f a) * PowerSeries.X) * invOneSub (-f a)) * PowerSeries.C (f a)) := by
          rw [hinv, one_mul]
      _ = (1 + PowerSeries.C (f a) * PowerSeries.X) * (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
            (PowerSeries.C (f a) * invOneSub (-f a) + ∑ i ∈ s, PowerSeries.C (f i) * invOneSub (-f i)) := by
          ring

lemma newton_e {ι : Type*} (s : Finset ι) (f : ι → R) (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) • PowerSeries.coeff (k + 1) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) =
      ∑ r ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ r • ∑ i ∈ s, (f i) ^ (r + 1)) *
          PowerSeries.coeff (k - r) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) := by
  have hc := congrArg (PowerSeries.coeff k) (derivative_prod_one_add s f)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) *
          PowerSeries.coeff b (∑ i ∈ s, PowerSeries.C (f i) * invOneSub (-f i)))] at hc
  have hL : ((k + 1 : ℕ) : ℚ) • PowerSeries.coeff (k + 1) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) =
      PowerSeries.coeff (k + 1) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) * ((k : R) + 1) := by
    rw [← Polynomial.C_mul', ← Nat.cast_succ, natCast_eq_C, mul_comm]
  rw [hL, hc]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl; intro r hr
  simp only [Finset.mem_range] at hr
  have hsub1 : k.succ - 1 - r = k - r := by omega
  have hsub2 : k - (k - r) = r := by omega
  rw [hsub1, hsub2, map_sum, mul_comm, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [PowerSeries.coeff_C_mul, coeff_invOneSub, neg_eq_neg_one_mul (f i), mul_pow]
  have hneg : (-1 : R) ^ r = Polynomial.C ((-1 : ℚ) ^ r) := by simp
  rw [hneg, ← Polynomial.C_mul', pow_succ']; ring

noncomputable def H_poly : ℕ → S
  | 0 => 1
  | k + 1 => ((k + 1 : ℚ)⁻¹) • ∑ r : Fin (k + 1), P_pow (r.val + 1) * H_poly (k - r.val)

lemma H_poly_eval_nat (k d : ℕ) : (H_poly k).eval (Polynomial.C (d : ℚ)) = hPoly k d := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp [H_poly, hPoly, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_invOneSub]
    | succ k =>
      unfold H_poly
      rw [Polynomial.eval_smul, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul]
      have hsum : ∑ r : Fin (k + 1), (P_pow (r.val + 1)).eval (Polynomial.C (d : ℚ)) *
            (H_poly (k - r.val)).eval (Polynomial.C (d : ℚ)) =
          ∑ r ∈ Finset.range (k + 1), (∑ m ∈ Finset.range (d + 1), (alpha d m) ^ (r + 1)) * hPoly (k - r) d := by
        rw [Fin.sum_univ_eq_sum_range (fun r => (P_pow (r + 1)).eval (Polynomial.C (d : ℚ)) *
          (H_poly (k - r)).eval (Polynomial.C (d : ℚ))) (k + 1)]
        apply Finset.sum_congr rfl; intro r hr
        simp only [Finset.mem_range] at hr
        rw [P_pow_eval_nat, ih (k - r) (by omega)]
      rw [hsum]
      unfold hPoly
      rw [← newton_h (Finset.range (d + 1)) (alpha d) k, smul_smul]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have : ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : ℚ) = 1 := by push_cast; field_simp
      rw [this, one_smul]

lemma H_poly_eq_Q (k : ℕ) : H_poly k = Q k := by
  apply Polynomial.eq_of_infinite_eval_eq (H_poly k) (Q k)
  have hinf : (Set.range (fun d : ℕ => Polynomial.C (d : ℚ))).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b hab
    exact Nat.cast_injective (Polynomial.C_injective hab)
  apply hinf.mono
  rintro _ ⟨d, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [H_poly_eval_nat, Q_eval_nat]

noncomputable def chernInner (k d : ℕ) : R :=
  PowerSeries.coeff k (∏ m ∈ Finset.Ico 1 d, (1 + PowerSeries.C (alpha d m) * PowerSeries.X))

lemma H_poly_eval_neg_nat (k d : ℕ) (hd : 1 ≤ d) :
    (H_poly k).eval (Polynomial.C (-(d : ℚ))) = chernInner k d := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp [H_poly, chernInner, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      unfold H_poly
      rw [Polynomial.eval_smul, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul]
      have hsum : ∑ r : Fin (k + 1), (P_pow (r.val + 1)).eval (Polynomial.C (-(d : ℚ))) *
            (H_poly (k - r.val)).eval (Polynomial.C (-(d : ℚ))) =
          ∑ r ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ r • ∑ m ∈ Finset.Ico 1 d, (alpha d m) ^ (r + 1)) * chernInner (k - r) d := by
        rw [Fin.sum_univ_eq_sum_range (fun r => (P_pow (r + 1)).eval (Polynomial.C (-(d : ℚ))) *
          (H_poly (k - r)).eval (Polynomial.C (-(d : ℚ)))) (k + 1)]
        apply Finset.sum_congr rfl; intro r hr
        simp only [Finset.mem_range] at hr
        rw [P_pow_eval_neg_nat (r + 1) d hd, ih (k - r) (by omega)]
        have hsign : (-1 : ℚ) ^ (r + 1 + 1) = (-1 : ℚ) ^ r := by
          rw [pow_succ, pow_succ]; ring
        rw [hsign]
      rw [hsum]
      unfold chernInner
      rw [← newton_e (Finset.Ico 1 d) (alpha d) k, smul_smul]
      have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have : ((k + 1 : ℚ)⁻¹) * ((k + 1 : ℕ) : ℚ) = 1 := by push_cast; field_simp
      rw [this, one_smul]

lemma chernInner_eq_coeff_gInv_pow (k d : ℕ) (hd : 1 ≤ d) (hk : k ≤ d - 1) :
    chernInner k d = (((d - 1).factorial : ℚ) / ((d - 1 - k).factorial : ℚ)) •
      PowerSeries.coeff k (gInv ^ d) := by
  rw [← H_poly_eval_neg_nat k d hd, H_poly_eq_Q, Q_eval_neg_nat k d hd hk]

lemma coeff_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → R) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) =
      ∑ I ∈ s.powersetCard k, ∏ i ∈ I, f i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
          Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, map_add]
    cases k with
    | zero =>
      rw [mul_assoc, mul_comm (PowerSeries.C (f a)), mul_assoc, coeff_zero_X_mul']
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul', ih (k + 1), ih k]
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro I hI
          have haI : a ∉ I := fun h => ha ((Finset.mem_powersetCard.mp hI).1 h)
          rw [Finset.prod_insert haI]
        · intro I₁ hI₁ I₂ hI₂ heq
          have ha1 : a ∉ I₁ := fun h => ha ((Finset.mem_powersetCard.mp hI₁).1 h)
          have ha2 : a ∉ I₂ := fun h => ha ((Finset.mem_powersetCard.mp hI₂).1 h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro I hI hmem
        simp only [Finset.mem_image] at hmem
        rcases hmem with ⟨J, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hI).1 (Finset.mem_insert_self a J))

lemma chernAtOne_map_eq (k d : ℕ) :
    (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) =
      PowerSeries.coeff k (∏ m ∈ Finset.range (d + 1), (1 + PowerSeries.C (alpha d m) * PowerSeries.X)) := by
  rw [coeff_prod_one_add]
  unfold OMA.S_arxiv_2611_24563.chernAtOne
  rw [Polynomial.map_sum]
  symm
  let emb : Fin (d + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hrange : (Finset.univ : Finset (Fin (d + 1))).map emb = Finset.range (d + 1) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
  rw [← hrange, Finset.powersetCard_map, Finset.sum_map]
  apply Finset.sum_congr rfl; intro I _
  rw [Polynomial.map_prod]
  change ∏ i ∈ I.map emb, alpha d i = _
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl; intro i _
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Int.coe_castRingHom, emb, Function.Embedding.coeFn_mk, alpha]
  rw [natCast_eq_C, natCast_eq_C]
  push_cast
  rfl

lemma poly_prod_X_add_eq {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i)) =
      ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C (PowerSeries.coeff k (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X))) *
          (Polynomial.X : S) ^ (s.card - k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, add_mul]
    have hL : (Polynomial.X : S) * ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C (PowerSeries.coeff k (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X))) *
          (Polynomial.X : S) ^ (s.card - k) =
        ∑ k ∈ Finset.range (s.card + 2),
          Polynomial.C (if k ≤ s.card then PowerSeries.coeff k (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) else 0) *
            (Polynomial.X : S) ^ (s.card + 1 - k) := by
      symm
      rw [Finset.sum_range_succ, if_neg (by omega), map_zero, zero_mul, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_range] at hk
      rw [if_pos (by omega), show s.card + 1 - k = (s.card - k) + 1 by omega, pow_succ']
      ring
    have hR : Polynomial.C (f a) * ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C (PowerSeries.coeff k (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X))) *
          (Polynomial.X : S) ^ (s.card - k) =
        ∑ k ∈ Finset.range (s.card + 2),
          Polynomial.C (if k = 0 then 0 else f a * PowerSeries.coeff (k - 1) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X))) *
            (Polynomial.X : S) ^ (s.card + 1 - k) := by
      symm
      rw [Finset.sum_range_succ', if_pos rfl, map_zero, zero_mul, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Polynomial.C_mul]
      ring
    rw [hL, hR, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_range] at hk
    rw [← add_mul, ← map_add]
    congr 2
    rw [Finset.prod_insert ha, add_mul, one_mul, map_add]
    cases k with
    | zero =>
      rw [mul_assoc, mul_comm (PowerSeries.C (f a)), mul_assoc, coeff_zero_X_mul']
      simp
    | succ k =>
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul', if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      by_cases hle : k + 1 ≤ s.card
      · rw [if_pos hle]
      · rw [if_neg hle, zero_add]
        have hzero : PowerSeries.coeff (k + 1) (∏ i ∈ s, (1 + PowerSeries.C (f i) * PowerSeries.X)) = 0 := by
          rw [coeff_prod_one_add, Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
        rw [hzero, zero_add]

lemma sum_comp_poly {ι : Type*} (t : Finset ι) (g : ι → S) (q : S) :
    (∑ i ∈ t, g i).comp q = ∑ i ∈ t, (g i).comp q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

lemma chernAtOne_eq_coeff_expNegSig_gInv (k d : ℕ) (hk : k ≤ d + 1) :
    (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) =
      (((d + 1).factorial : ℚ) / ((d + 1 - k).factorial : ℚ)) •
        PowerSeries.coeff k (expNegSig * gInv ^ (d + 2)) := by
  have hshift : ∀ m ∈ Finset.range (d + 1), alpha (d + 2) (m + 1) = alpha d m + sig := by
    intro m hm
    simp only [Finset.mem_range] at hm
    unfold alpha sig
    have hsub : d + 2 - (m + 1) = (d - m) + 1 := by omega
    rw [hsub]; push_cast; ring
  have hpoly1 : ∏ m ∈ Finset.range (d + 1), ((Polynomial.X : S) + Polynomial.C (alpha d m)) =
      ∑ j ∈ Finset.range (d + 2),
        Polynomial.C (PowerSeries.coeff j (∏ m ∈ Finset.range (d + 1), (1 + PowerSeries.C (alpha d m) * PowerSeries.X))) *
          (Polynomial.X : S) ^ (d + 1 - j) := by
    simpa [Finset.card_range] using poly_prod_X_add_eq (Finset.range (d + 1)) (alpha d)
  have hpoly2 : ∏ m ∈ Finset.range (d + 1), ((Polynomial.X : S) + Polynomial.C (alpha d m)) =
      ∑ j ∈ Finset.range (d + 2),
        Polynomial.C (chernInner j (d + 2)) * ((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j) := by
    have hcomp := congrArg (Polynomial.comp · ((Polynomial.X : S) - Polynomial.C sig))
      (poly_prod_X_add_eq (Finset.Ico 1 (d + 2)) (alpha (d + 2)))
    rw [Polynomial.prod_comp, sum_comp_poly] at hcomp
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Nat.card_Ico, show d + 2 - 1 = d + 1 by omega] at hcomp
    have hprod_eq : ∏ m ∈ Finset.Ico 1 (d + 2), ((Polynomial.X : S) - Polynomial.C sig + Polynomial.C (alpha (d + 2) m)) =
        ∏ m ∈ Finset.range (d + 1), ((Polynomial.X : S) + Polynomial.C (alpha d m)) := by
      rw [Finset.prod_Ico_eq_prod_range, show d + 2 - 1 = d + 1 by omega]
      apply Finset.prod_congr rfl; intro m hm
      rw [add_comm 1 m, hshift m hm, map_add]; ring
    rw [← hprod_eq, hcomp]
    rfl
  have heq := congrArg (fun p : S => p.coeff (d + 1 - k)) (hpoly1.symm.trans hpoly2)
  have hLHS : (∑ j ∈ Finset.range (d + 2),
      Polynomial.C (PowerSeries.coeff j (∏ m ∈ Finset.range (d + 1), (1 + PowerSeries.C (alpha d m) * PowerSeries.X))) *
        (Polynomial.X : S) ^ (d + 1 - j)).coeff (d + 1 - k) =
      (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) := by
    rw [Polynomial.finsetSum_coeff, chernAtOne_map_eq]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      simp only [Finset.mem_range] at hj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hkmem; exfalso; exact hkmem (Finset.mem_range.mpr (by omega))
  have hRHS : (∑ j ∈ Finset.range (d + 2),
      Polynomial.C (chernInner j (d + 2)) * ((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j)).coeff (d + 1 - k) =
      ∑ j ∈ Finset.range (k + 1),
        (((d + 1 - j).choose (k - j) : ℚ)) • ((-sig) ^ (k - j) * chernInner j (d + 2)) := by
    rw [Polynomial.finsetSum_coeff]
    have hsplit : ∑ j ∈ Finset.range (d + 2),
        (Polynomial.C (chernInner j (d + 2)) * ((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j)).coeff (d + 1 - k) =
        ∑ j ∈ Finset.range (k + 1),
        (Polynomial.C (chernInner j (d + 2)) * ((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j)).coeff (d + 1 - k) := by
      symm
      apply Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
      intro j hj hnj
      simp only [Finset.mem_range] at hj hnj
      rw [Polynomial.coeff_C_mul]
      have hdeg1 : ((Polynomial.X : S) - Polynomial.C sig).natDegree ≤ 1 := by
        calc
          ((Polynomial.X : S) - Polynomial.C sig).natDegree
            ≤ max (Polynomial.X : S).natDegree (Polynomial.C sig : S).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ max 1 0 := by simp
          _ = 1 := by norm_num
      have hdeg : (((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j)).natDegree ≤ d + 1 - j := by
        calc
          (((Polynomial.X : S) - Polynomial.C sig) ^ (d + 1 - j)).natDegree
            ≤ (d + 1 - j) * ((Polynomial.X : S) - Polynomial.C sig).natDegree := Polynomial.natDegree_pow_le
          _ ≤ (d + 1 - j) * 1 := Nat.mul_le_mul_left _ hdeg1
          _ = d + 1 - j := mul_one _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [hsplit]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul, sub_eq_add_neg, ← map_neg, add_pow, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (d + 1 - k)]
    · have hsub : (d + 1 - j) - (d + 1 - k) = k - j := by omega
      rw [hsub, ← map_pow]
      have hrew : ((Polynomial.X : S) ^ (d + 1 - k) * Polynomial.C ((-sig) ^ (k - j)) * ↑((d + 1 - j).choose (d + 1 - k))).coeff (d + 1 - k) =
          (((d + 1 - j).choose (d + 1 - k) : ℚ)) • (-sig) ^ (k - j) := by
        have hc : (↑((d + 1 - j).choose (d + 1 - k)) : S) = Polynomial.C (Polynomial.C (((d + 1 - j).choose (d + 1 - k) : ℚ))) := by simp
        rw [hc]
        have hmul : (Polynomial.X : S) ^ (d + 1 - k) * Polynomial.C ((-sig) ^ (k - j)) *
            Polynomial.C (Polynomial.C (((d + 1 - j).choose (d + 1 - k) : ℚ))) =
            Polynomial.C (Polynomial.C (((d + 1 - j).choose (d + 1 - k) : ℚ)) * (-sig) ^ (k - j)) * (Polynomial.X : S) ^ (d + 1 - k) := by
          rw [Polynomial.C_mul]; ring
        rw [hmul, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.C_mul']
      rw [hrew, ← Nat.choose_symm (show d + 1 - k ≤ d + 1 - j by omega), hsub]
      rw [mul_smul_comm, mul_comm]
    · intro t ht htk
      simp only [Finset.mem_range] at ht
      have hc : (↑((d + 1 - j).choose t) : S) = Polynomial.C (Polynomial.C (((d + 1 - j).choose t : ℚ))) := by simp
      rw [← map_pow, hc]
      have hrew : (Polynomial.X : S) ^ t * Polynomial.C ((-sig) ^ (d + 1 - j - t)) *
          Polynomial.C (Polynomial.C (((d + 1 - j).choose t : ℚ))) =
          Polynomial.C ((-sig) ^ (d + 1 - j - t) * Polynomial.C (((d + 1 - j).choose t : ℚ))) * (Polynomial.X : S) ^ t := by
        rw [Polynomial.C_mul]; ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm htk)]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  rw [hLHS, hRHS] at heq
  rw [heq, expNegSig_eq_expSer, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (expSer (-sig)) * PowerSeries.coeff b (gInv ^ (d + 2))),
      Finset.smul_sum]
  rw [← Finset.sum_range_reflect (fun j => (((d + 1).factorial : ℚ) / ((d + 1 - k).factorial : ℚ)) •
      (PowerSeries.coeff j (expSer (-sig)) * PowerSeries.coeff (k - j) (gInv ^ (d + 2)))) (k + 1)]
  apply Finset.sum_congr rfl; intro j hj
  simp only [Finset.mem_range] at hj
  have hsub1 : k + 1 - 1 - j = k - j := by omega
  have hsub2 : k - (k - j) = j := by omega
  rw [hsub1, hsub2, chernInner_eq_coeff_gInv_pow j (d + 2) (by omega) (by omega)]
  rw [show d + 2 - 1 = d + 1 by omega, mul_smul_comm, smul_smul, coeff_expSer, smul_mul_assoc, smul_smul]
  congr 1
  have h1 : ((d + 1 - j).choose (k - j) : ℚ) * ((k - j).factorial : ℚ) * ((d + 1 - k).factorial : ℚ) =
      ((d + 1 - j).factorial : ℚ) := by
    have hsub : (d + 1 - j) - (k - j) = d + 1 - k := by omega
    have := Nat.choose_mul_factorial_mul_factorial (show k - j ≤ d + 1 - j by omega)
    rw [hsub] at this
    exact_mod_cast this
  have hf1 : ((k - j).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : ((d + 1 - k).factorial : ℚ) ≠ 0 := by positivity
  have hf3 : ((d + 1 - j).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  have hmul := congrArg (· * ((d + 1).factorial : ℚ)) h1
  linarith

lemma chernAtOne_eq_sum_P (k d : ℕ) :
    (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) =
      ∑ r ∈ Finset.range (k + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r := by
  by_cases hk : k ≤ d + 1
  · rw [chernAtOne_eq_coeff_expNegSig_gInv k d hk, sum_choose_P_zero k d hk]
  · have hL : (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) = 0 := by
      unfold OMA.S_arxiv_2611_24563.chernAtOne
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty, Polynomial.map_zero]
    have hR : ∑ r ∈ Finset.range (k + 1), (((d + 1).choose (k + r) : ℚ)) • P k 0 r = 0 := by
      apply Finset.sum_eq_zero; intro r _
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hL, hR]

lemma sc_chernAtOne_eq (k j d : ℕ) :
    sc ((OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)) (j : ℤ) =
      (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) := by
  unfold sc OMA.S_arxiv_2611_24563.schurCoefficient
  rw [if_pos (Int.natCast_nonneg j)]
  simp only [Int.toNat_natCast, Polynomial.coeff_map, Int.coe_castRingHom]
  cases j with
  | zero => simp
  | succ j =>
    rw [if_pos (by omega)]
    have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
    rw [hsub, Int.toNat_natCast]
    simp

lemma schurCoefficient_eq_sum_F (k j d : ℕ) (hj : 2 * j ≤ k) :
    OMA.S_arxiv_2611_24563.schurCoefficient k j d =
      ∑ M ∈ Finset.range (2 * k + 1),
        (d.choose M : ℤ) * (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1)) := by
  have hq : (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
      ∑ r ∈ Finset.range (k + 1), (((d + 1).choose (k + r) : ℚ)) * (F k 0 j r : ℚ) := by
    rw [← sc_chernAtOne_eq, chernAtOne_eq_sum_P, sc_sum]
    apply Finset.sum_congr rfl; intro r _
    have hF := F_eq_sc_P k 0 j (r : ℤ) (by omega) (by omega) (by omega) (by omega)
    simp only [Int.toNat_natCast, show (0 : ℤ).toNat = 0 from rfl] at hF
    rw [sc_smul, ← hF]
  have hz : OMA.S_arxiv_2611_24563.schurCoefficient k j d =
      ∑ r ∈ Finset.range (k + 1), ((d + 1).choose (k + r) : ℤ) * F k 0 j r := by
    exact_mod_cast hq
  rw [hz]
  have hsplit : ∑ M ∈ Finset.range (2 * k + 1),
      (d.choose M : ℤ) * (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1)) =
      (∑ M ∈ Finset.range (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k)) +
      (∑ M ∈ Finset.range (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k + 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro M _; ring
  rw [hsplit]
  have hpart1' : ∑ M ∈ Finset.range (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k) =
      ∑ r ∈ Finset.range (k + 1), (d.choose (k + r) : ℤ) * F k 0 j r := by
    have hdrop : ∑ M ∈ Finset.Ico k (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k) =
        ∑ M ∈ Finset.range (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k) := by
      apply Finset.sum_subset (by intro M hM; simp only [Finset.mem_Ico, Finset.mem_range] at hM ⊢; omega)
      intro M hM hnot
      simp only [Finset.mem_range, Finset.mem_Ico, not_and, not_lt] at hM hnot
      rw [F_eq_zero_of_out k 0 j ((M : ℤ) - k) (by omega), mul_zero]
    rw [← hdrop, Finset.sum_Ico_eq_sum_range, show 2 * k + 1 - k = k + 1 by omega]
    apply Finset.sum_congr rfl; intro r _
    congr 2; push_cast; ring
  have hpart2 : ∑ M ∈ Finset.range (2 * k + 1), (d.choose M : ℤ) * F k 0 j ((M : ℤ) - k + 1) =
      ∑ r ∈ Finset.range (k + 1), (if k + r = 0 then (0 : ℤ) else (d.choose (k + r - 1) : ℤ)) * F k 0 j r := by
    cases k with
    | zero =>
      simp [F_eq_zero_of_out 0 0 j 1 (by omega)]
    | succ k' =>
      have hdrop : ∑ M ∈ Finset.Ico k' (2 * k' + 2), (d.choose M : ℤ) * F (k' + 1) 0 j ((M : ℤ) - (k' + 1 : ℕ) + 1) =
          ∑ M ∈ Finset.range (2 * (k' + 1) + 1), (d.choose M : ℤ) * F (k' + 1) 0 j ((M : ℤ) - (k' + 1 : ℕ) + 1) := by
        apply Finset.sum_subset (by intro M hM; simp only [Finset.mem_Ico, Finset.mem_range] at hM ⊢; omega)
        intro M hM hnot
        simp only [Finset.mem_range, Finset.mem_Ico] at hM hnot
        rw [F_eq_zero_of_out (k' + 1) 0 j ((M : ℤ) - (k' + 1 : ℕ) + 1) (by omega), mul_zero]
      rw [← hdrop, Finset.sum_Ico_eq_sum_range, show 2 * k' + 2 - k' = k' + 2 by omega]
      apply Finset.sum_congr rfl; intro r _
      rw [if_neg (by omega), show k' + 1 + r - 1 = k' + r by omega]
      congr 2; push_cast; ring
  rw [hpart1', hpart2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  rw [← add_mul]
  congr 1
  cases hkr : k + r with
  | zero => simp
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast; ring

lemma binom_inv_orthog (N M : ℕ) :
    ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (d.choose M : ℤ) =
      if M = N then 1 else 0 := by
  by_cases hMN : M ≤ N
  · have hdrop : ∑ d ∈ Finset.Ico M (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (d.choose M : ℤ) =
        ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (d.choose M : ℤ) := by
      apply Finset.sum_subset (by intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega)
      intro d hd hnot
      simp only [Finset.mem_range, Finset.mem_Ico] at hd hnot
      have hlt : d < M := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
    rw [← hdrop, Finset.sum_Ico_eq_sum_range]
    have hrew : ∑ t ∈ Finset.range (N + 1 - M),
        (-1 : ℤ) ^ (N - (M + t)) * (N.choose (M + t) : ℤ) * ((M + t).choose M : ℤ) =
        (N.choose M : ℤ) * ∑ t ∈ Finset.range (N - M + 1),
          (-1 : ℤ) ^ (N - M - t) * ((N - M).choose t : ℤ) := by
      rw [show N + 1 - M = N - M + 1 by omega, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t ht
      simp only [Finset.mem_range] at ht
      have hmul : N.choose (M + t) * (M + t).choose M = N.choose M * (N - M).choose t := by
        have h1 : N.choose (M + t) * (M + t).choose M = N.choose M * (N - M).choose (M + t - M) :=
          Nat.choose_mul (by omega)
        rw [Nat.add_sub_cancel_left] at h1
        exact h1
      have hmulZ : (N.choose (M + t) : ℤ) * ((M + t).choose M : ℤ) =
          (N.choose M : ℤ) * ((N - M).choose t : ℤ) := by exact_mod_cast hmul
      rw [show N - (M + t) = N - M - t by omega]
      calc
        (-1 : ℤ) ^ (N - M - t) * (N.choose (M + t) : ℤ) * ((M + t).choose M : ℤ)
          = (-1 : ℤ) ^ (N - M - t) * ((N.choose (M + t) : ℤ) * ((M + t).choose M : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (N - M - t) * ((N.choose M : ℤ) * ((N - M).choose t : ℤ)) := by rw [hmulZ]
        _ = (N.choose M : ℤ) * ((-1 : ℤ) ^ (N - M - t) * ((N - M).choose t : ℤ)) := by ring
    rw [hrew]
    have hbin : ∑ t ∈ Finset.range (N - M + 1), (-1 : ℤ) ^ (N - M - t) * ((N - M).choose t : ℤ) =
        (1 + (-1 : ℤ)) ^ (N - M) := by
      rw [add_pow]
      apply Finset.sum_congr rfl; intro t _
      simp
    rw [hbin]
    by_cases heq : M = N
    · subst heq; simp
    · rw [if_neg heq, add_neg_cancel, zero_pow (by omega), mul_zero]
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero; intro d hd
    simp only [Finset.mem_range] at hd
    have hlt : d < M := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]; simp

lemma newtonCoefficient_eq_F (k j : ℕ) (hj : 2 * j ≤ k) (N : ℕ) :
    OMA.S_arxiv_2611_24563.newtonCoefficient k j N =
      F k 0 j ((N : ℤ) - k) + F k 0 j ((N : ℤ) - k + 1) := by
  unfold OMA.S_arxiv_2611_24563.newtonCoefficient
  have hsub : ∀ d ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * OMA.S_arxiv_2611_24563.schurCoefficient k j d =
      ∑ M ∈ Finset.range (2 * k + 1),
        ((-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (d.choose M : ℤ)) *
          (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1)) := by
    intro d _
    rw [schurCoefficient_eq_sum_F k j d hj, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro M _; ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  have hinner : ∀ M ∈ Finset.range (2 * k + 1),
      (∑ d ∈ Finset.range (N + 1),
        ((-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (d.choose M : ℤ)) *
          (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1))) =
      (if M = N then 1 else 0) * (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1)) := by
    intro M _
    rw [← Finset.sum_mul, binom_inv_orthog]
  rw [Finset.sum_congr rfl hinner]
  by_cases hN : N ≤ 2 * k
  · rw [Finset.sum_eq_single N]
    · simp
    · intro M _ hMN; simp [hMN]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · have hzero : ∑ M ∈ Finset.range (2 * k + 1),
        (if M = N then (1 : ℤ) else 0) * (F k 0 j ((M : ℤ) - k) + F k 0 j ((M : ℤ) - k + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro M hM
      simp only [Finset.mem_range] at hM
      rw [if_neg (by omega), zero_mul]
    rw [hzero, F_eq_zero_of_out k 0 j ((N : ℤ) - k) (by omega),
        F_eq_zero_of_out k 0 j ((N : ℤ) - k + 1) (by omega), add_zero]

end R2H1

theorem OMA.solution : OMA.R_arxiv_2611_24563_R2.H1 := by
  exact ⟨R2H1.F, ⟨R2H1.F_zero, R2H1.F_succ⟩, R2H1.newtonCoefficient_eq_F⟩
