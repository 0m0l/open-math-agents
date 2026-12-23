import OMAStatements.S_oeis_a275453
import Mathlib

open PowerSeries

namespace OMA.P_oeis_a275453

noncomputable section

/-- phi = 1 - 3X + 3X^2 -/
def phi : PowerSeries ℚ := 1 - 3 * X + 3 * X ^ 2

lemma phi_cc : constantCoeff phi ≠ 0 := by simp [phi]

def psi : PowerSeries ℚ := phi⁻¹

lemma phi_psi : phi * psi = 1 := PowerSeries.mul_inv_cancel _ phi_cc

lemma psi_cc : constantCoeff psi = 1 := by
  have h := congrArg constantCoeff phi_psi
  rw [map_mul, map_one] at h
  have h2 : constantCoeff phi = 1 := by simp [phi]
  rw [h2, one_mul] at h
  exact h

def e (m : ℕ) : ℚ := coeff m ((1 - 3 * X) * psi ^ (m + 1))

lemma d_three : d⁄dX ℚ (3 : PowerSeries ℚ) = 0 := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm]; exact derivative_C

lemma d_lin : d⁄dX ℚ (1 - 3 * X : PowerSeries ℚ) = -3 := by
  rw [map_sub, derivative_one, Derivation.leibniz, d_three, derivative_X, smul_eq_mul, smul_eq_mul]
  ring

lemma d_phi : d⁄dX ℚ phi = -3 + 6 * X := by
  rw [phi, map_add, map_sub, derivative_one, Derivation.leibniz, Derivation.leibniz, d_three,
    derivative_X, Derivation.leibniz_pow, derivative_X]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

lemma d_psi : d⁄dX ℚ psi = -(psi ^ 2 * d⁄dX ℚ phi) := by
  have h := congrArg (d⁄dX ℚ) phi_psi
  rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at h
  linear_combination psi * h - (d⁄dX ℚ psi) * phi_psi

lemma e_rec (m : ℕ) : ((m : ℚ) + 1) * e (m + 1) = 3 * (3 * m + 1) * e m := by
  set G : PowerSeries ℚ := -((1 - 3 * X) ^ 2 * psi ^ (m + 1)) with hG
  have hDpow : d⁄dX ℚ (psi ^ (m + 1)) = ((m : PowerSeries ℚ) + 1) * psi ^ m * d⁄dX ℚ psi := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hA : d⁄dX ℚ ((1 - 3 * X : PowerSeries ℚ) ^ 2) = -6 * (1 - 3 * X) := by
    rw [Derivation.leibniz_pow, d_lin, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hDG : d⁄dX ℚ G = -((1 - 3 * X) ^ 2 * (((m : PowerSeries ℚ) + 1) * psi ^ m * d⁄dX ℚ psi)
      + psi ^ (m + 1) * (-6 * (1 - 3 * X))) := by
    rw [hG, map_neg, Derivation.leibniz, hDpow, hA, smul_eq_mul, smul_eq_mul]
  have hpp : (1 - 3 * X + 3 * X ^ 2 : PowerSeries ℚ) * psi = 1 := phi_psi
  have key : C ((m : ℚ) + 1) * ((1 - 3 * X) * psi ^ (m + 1 + 1))
      - C (3 * (3 * (m : ℚ) + 1)) * (X * ((1 - 3 * X) * psi ^ (m + 1)))
      = X * d⁄dX ℚ G - C ((m : ℚ) + 1) * G := by
    rw [hDG, d_psi, d_phi, hG]
    simp only [map_add, map_mul, map_one, map_natCast, map_ofNat]
    linear_combination (-(psi ^ (m + 1)) * (-(3 * ((3 : PowerSeries ℚ) * m + 1)) * X * (1 - 3 * X)
      - 6 * X * (1 - 3 * X) - ((m : PowerSeries ℚ) + 1) * (1 - 3 * X) ^ 2)) * hpp
  have hc := congrArg (coeff (m + 1)) key
  rw [map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_C_mul, coeff_derivative] at hc
  unfold e
  linear_combination hc

lemma e_closed (m : ℕ) : e m = 9 ^ m * (ascPochhammer ℚ m).eval (1 / 3 : ℚ) / (m.factorial : ℚ) := by
  induction m with
  | zero =>
    simp only [e, zero_add, pow_one, coeff_zero_eq_constantCoeff_apply, map_mul, psi_cc]
    simp
  | succ m ih =>
    have h := e_rec m
    rw [ih] at h
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    field_simp at h
    linear_combination 3 * h

/-! Sections by residue mod 3. -/

def ex3 : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := expand 3 (by norm_num)

def sec (g : PowerSeries ℚ) : PowerSeries ℚ := mk fun n => coeff (3 * n) g
def sec1 (g : PowerSeries ℚ) : PowerSeries ℚ := mk fun n => coeff (3 * n + 1) g
def sec2 (g : PowerSeries ℚ) : PowerSeries ℚ := mk fun n => coeff (3 * n + 2) g

lemma coeff_ex3 (a : PowerSeries ℚ) (m : ℕ) :
    coeff m (ex3 a) = if 3 ∣ m then coeff (m / 3) a else 0 := coeff_expand ..

lemma coeff_X1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * f) = if 1 ≤ m then coeff (m - 1) f else 0 := by
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']

lemma decomp (g : PowerSeries ℚ) :
    g = ex3 (sec g) + X * ex3 (sec1 g) + X ^ 2 * ex3 (sec2 g) := by
  ext m
  obtain ⟨q, hq | hq | hq⟩ : ∃ q, m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := ⟨m / 3, by omega⟩
  all_goals
    subst hq
    simp only [map_add, coeff_X1, coeff_X_pow_mul', coeff_ex3, sec, sec1, sec2, coeff_mk]
    split_ifs <;> first
      | omega
      | (simp only [add_zero, zero_add, Nat.add_sub_cancel,
          Nat.mul_div_cancel_left _ (show 0 < 3 by norm_num)]; done)
      | skip

lemma sec_decomp (a b c : PowerSeries ℚ) :
    sec (ex3 a + X * ex3 b + X ^ 2 * ex3 c) = a := by
  ext n
  simp only [sec, coeff_mk, map_add, coeff_X1, coeff_X_pow_mul', coeff_ex3]
  split_ifs <;> first
    | omega
    | (simp only [add_zero, zero_add, Nat.mul_div_cancel_left _ (show 0 < 3 by norm_num)]; done)
    | skip

lemma sec_add (f g : PowerSeries ℚ) : sec (f + g) = sec f + sec g := by
  ext n; simp [sec]

lemma sec_zero : sec 0 = 0 := by ext n; simp [sec]

lemma sec_ex3_mul (q g : PowerSeries ℚ) : sec (ex3 q * g) = q * sec g := by
  conv_lhs => rw [decomp g]
  have : ex3 q * (ex3 (sec g) + X * ex3 (sec1 g) + X ^ 2 * ex3 (sec2 g))
      = ex3 (q * sec g) + X * ex3 (q * sec1 g) + X ^ 2 * ex3 (q * sec2 g) := by
    simp only [map_mul]; ring
  rw [this, sec_decomp]

/-! Block 2 data: the 3-section of (1-3r) phi^2 / (phi^3 - t). -/

def q0 : PowerSeries ℚ := 1 + 81 * X ^ 2 + 2187 * X ^ 4 + 19683 * X ^ 6
def q1 : PowerSeries ℚ := -3 - 486 * X - 5994 * X ^ 2 - 13122 * X ^ 3 - 2187 * X ^ 4
def q2 : PowerSeries ℚ := 3 - 243 * X + 81 * X ^ 2
def q3 : PowerSeries ℚ := -1
def p0 : PowerSeries ℚ := 1 - 9 * X + 54 * X ^ 2 - 486 * X ^ 3 + 729 * X ^ 4 - 6561 * X ^ 5
def p1 : PowerSeries ℚ := -2 - 333 * X - 3456 * X ^ 2 - 4617 * X ^ 3
def p2 : PowerSeries ℚ := 1 - 63 * X
def w0 : PowerSeries ℚ := -19683 * X ^ 17 - 13122 * X ^ 16 - 6561 * X ^ 15 - 2187 * X ^ 14
  + 729 * X ^ 12 - 1458 * X ^ 11 - 972 * X ^ 10 - 486 * X ^ 9 - 162 * X ^ 8 + 54 * X ^ 6
  - 27 * X ^ 5 - 18 * X ^ 4 - 9 * X ^ 3 - 3 * X ^ 2 + 1
def w1 : PowerSeries ℚ := 1458 * X ^ 11 - 1215 * X ^ 10 - 4617 * X ^ 9 + 5751 * X ^ 8
  + 243 * X ^ 7 - 3456 * X ^ 6 + 1512 * X ^ 5 + 279 * X ^ 4 - 333 * X ^ 3 + 51 * X ^ 2
  + 9 * X - 2
def w2 : PowerSeries ℚ := -27 * X ^ 5 + 63 * X ^ 4 - 63 * X ^ 3 + 33 * X ^ 2 - 9 * X + 1

def M2 : PowerSeries ℚ := (1 - 3 * X) * phi ^ 2
def F2 : PowerSeries ℚ := phi ^ 3
def v2 : PowerSeries ℚ := psi ^ 3
def h2 (j : ℕ) : PowerSeries ℚ := M2 * v2 ^ (j + 1)

lemma hFv : F2 * v2 = 1 := by
  rw [F2, v2, ← mul_pow, phi_psi, one_pow]

lemma ex3X : ex3 X = X ^ 3 := expand_X ..

lemma I0 : ex3 q0 * M2 = w0 * F2 := by
  simp only [q0, M2, F2, w0, phi, map_add, map_mul, map_pow, map_ofNat, map_one, ex3X]; ring

lemma I1 : ex3 q1 * M2 = w1 * F2 - w0 := by
  simp only [q1, M2, F2, w0, w1, phi, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
    map_neg, ex3X]; ring

lemma I2 : ex3 q2 * M2 = w2 * F2 - w1 := by
  simp only [q2, M2, F2, w1, w2, phi, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
    map_neg, ex3X]; ring

lemma I3 : ex3 q3 * M2 = - w2 := by
  simp only [q3, M2, w2, phi, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
    map_neg, ex3X]; ring

lemma S0 : ex3 q0 * h2 0 = w0 := by
  unfold h2; linear_combination v2 * I0 + w0 * hFv

lemma S1 : ex3 q0 * h2 1 + ex3 q1 * h2 0 = w1 := by
  unfold h2; linear_combination v2 ^ 2 * I0 + v2 * I1 + (w0 * v2 + w1) * hFv

lemma S2 : ex3 q0 * h2 2 + ex3 q1 * h2 1 + ex3 q2 * h2 0 = w2 := by
  unfold h2
  linear_combination v2 ^ 3 * I0 + v2 ^ 2 * I1 + v2 * I2 + (w0 * v2 ^ 2 + w1 * v2 + w2) * hFv

lemma S3 (j : ℕ) :
    ex3 q0 * h2 (j + 3) + ex3 q1 * h2 (j + 2) + ex3 q2 * h2 (j + 1) + ex3 q3 * h2 j = 0 := by
  unfold h2
  linear_combination v2 ^ (j + 1) * (v2 ^ 3 * I0 + v2 ^ 2 * I1 + v2 * I2 + I3)
    + v2 ^ (j + 1) * (w0 * v2 ^ 2 + w1 * v2 + w2) * hFv

lemma secw0 : sec w0 = p0 := by
  have : w0 = ex3 p0 + X * ex3 (-13122 * X ^ 5 - 972 * X ^ 3 - 18 * X)
      + X ^ 2 * ex3 (-19683 * X ^ 5 - 2187 * X ^ 4 - 1458 * X ^ 3 - 162 * X ^ 2 - 27 * X - 3) := by
    simp only [p0, w0, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg, ex3X]; ring
  rw [this, sec_decomp]

lemma secw1 : sec w1 = p1 := by
  have : w1 = ex3 p1 + X * ex3 (-1215 * X ^ 3 + 243 * X ^ 2 + 279 * X + 9)
      + X ^ 2 * ex3 (1458 * X ^ 3 + 5751 * X ^ 2 + 1512 * X + 51) := by
    simp only [p1, w1, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg, ex3X]; ring
  rw [this, sec_decomp]

lemma secw2 : sec w2 = p2 := by
  have : w2 = ex3 p2 + X * ex3 (63 * X - 9) + X ^ 2 * ex3 (33 - 27 * X) := by
    simp only [p2, w2, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg, ex3X]; ring
  rw [this, sec_decomp]

lemma h2_coeff (n : ℕ) : coeff (3 * n) (h2 n) = e (3 * n) := by
  unfold e h2 M2 v2
  congr 1
  have hpp := phi_psi
  linear_combination ((1 - 3 * X) * psi ^ (3 * n + 1) * (phi * psi + 1)) * hpp


/-! Outer level: two-variable blocks via `optionEquivLeft`. -/

abbrev OE : MvPowerSeries (Option Unit) ℚ ≃ₐ[ℚ] PowerSeries (MvPowerSeries Unit ℚ) :=
  MvPowerSeries.optionEquivLeft Unit ℚ

def iota : PowerSeries ℚ →+* MvPowerSeries Unit ℚ := RingHom.id (PowerSeries ℚ)

lemma iota_X : iota X = MvPowerSeries.X () := rfl

lemma coeff_iota (f : PowerSeries ℚ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () n) (iota f) = coeff n f := rfl

def diagO (n : ℕ) : Option Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n

lemma diagO_eq (n : ℕ) : (Finsupp.single () n).optionElim n = diagO n := by
  ext o; cases o <;> simp [diagO]

lemma coeff_diagO (T : PowerSeries (MvPowerSeries Unit ℚ)) (f : PowerSeries ℚ) (n : ℕ)
    (hT : PowerSeries.coeff n T = iota f) :
    MvPowerSeries.coeff (diagO n) (OE.symm T) = coeff n f := by
  have h := MvPowerSeries.coeff_coeff_optionEquivLeft (OE.symm T) n (Finsupp.single () n)
  rw [AlgEquiv.apply_symm_apply, hT, coeff_iota, diagO_eq] at h
  exact h.symm

def cH : MvPolynomial (Option Unit) ℚ →+* MvPowerSeries (Option Unit) ℚ :=
  MvPolynomial.coeToMvPowerSeries.ringHom

lemma cH_eq (p : MvPolynomial (Option Unit) ℚ) : (p : MvPowerSeries (Option Unit) ℚ) = cH p := rfl

lemma cH_X (s : Option Unit) : cH (MvPolynomial.X s) = MvPowerSeries.X s := MvPolynomial.coe_X s

/-- Block 1: (9 - 27 w) / (9 - 27 w + 27 w^2 - t). -/
def P1 : MvPolynomial (Option Unit) ℚ := 9 - 27 * MvPolynomial.X (some ())
def Q1 : MvPolynomial (Option Unit) ℚ :=
  9 - 27 * MvPolynomial.X (some ()) + 27 * MvPolynomial.X (some ()) ^ 2 - MvPolynomial.X none

def row1 (i : ℕ) : PowerSeries ℚ := C ((1 / 9 : ℚ) ^ i) * ((1 - 3 * X) * psi ^ (i + 1))

def T1 : PowerSeries (MvPowerSeries Unit ℚ) := PowerSeries.mk fun i => iota (row1 i)

lemma OE_Q1 : OE (Q1 : MvPowerSeries (Option Unit) ℚ)
    = PowerSeries.C (iota (9 * phi)) - PowerSeries.X := by
  rw [cH_eq]
  simp only [Q1, phi, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, cH_X,
    MvPowerSeries.optionEquivLeft_X_some, MvPowerSeries.optionEquivLeft_X_none, iota_X]
  push_cast
  try ring

lemma OE_P1 : OE (P1 : MvPowerSeries (Option Unit) ℚ) = PowerSeries.C (iota (9 - 27 * X)) := by
  rw [cH_eq]
  simp only [P1, map_sub, map_mul, map_ofNat, cH_X, MvPowerSeries.optionEquivLeft_X_some, iota_X]

lemma hT1 : (PowerSeries.C (iota (9 * phi)) - PowerSeries.X) * T1
    = PowerSeries.C (iota (9 - 27 * X)) := by
  ext i : 1
  rcases i with _ | i
  · rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, T1,
      PowerSeries.coeff_mk, PowerSeries.coeff_zero_C, sub_zero, ← map_mul]
    congr 1
    simp only [row1, pow_zero, map_one, one_mul, zero_add, pow_one]
    have hpp : (1 - 3 * X + 3 * X ^ 2 : PowerSeries ℚ) * psi = 1 := phi_psi
    unfold phi
    linear_combination (9 * (1 - 3 * X)) * hpp
  · rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, T1,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero i),
      ← map_mul, ← map_sub]
    rw [show (0 : MvPowerSeries Unit ℚ) = iota 0 from (map_zero iota).symm]
    congr 1
    simp only [row1, pow_succ, map_mul, map_pow]
    have hpp := phi_psi
    have h9 : (C (1 / 9 : ℚ) : PowerSeries ℚ) * 9 = 1 := by
      rw [show (9 : PowerSeries ℚ) = C (9 : ℚ) from (map_ofNat C 9).symm, ← map_mul]; norm_num
    linear_combination (C (1 / 9 : ℚ) ^ i * (1 - 3 * X) * psi ^ (i + 1)) * hpp
      + (C (1 / 9 : ℚ) ^ i * (1 - 3 * X) * psi ^ (i + 1) * phi * psi) * h9

def F1 : MvPowerSeries (Option Unit) ℚ := OE.symm T1

lemma Q1_F1 : (Q1 : MvPowerSeries (Option Unit) ℚ) * F1 = P1 := by
  apply OE.injective
  rw [map_mul, F1, AlgEquiv.apply_symm_apply, OE_Q1, OE_P1, hT1]

lemma F1_diag (n : ℕ) : MvPowerSeries.coeff (diagO n) F1 = (1 / 9 : ℚ) ^ n * e n := by
  rw [F1, coeff_diagO T1 (row1 n) n (by rw [T1, PowerSeries.coeff_mk]), row1, coeff_C_mul]
  rfl

/-- Block 2: P3 / Q3, the 3-section. -/
def P3 : MvPolynomial (Option Unit) ℚ :=
  (1 - 9 * MvPolynomial.X (some ()) + 54 * MvPolynomial.X (some ()) ^ 2
    - 486 * MvPolynomial.X (some ()) ^ 3 + 729 * MvPolynomial.X (some ()) ^ 4
    - 6561 * MvPolynomial.X (some ()) ^ 5)
  + MvPolynomial.X none * ((-2 - 333 * MvPolynomial.X (some ())
    - 3456 * MvPolynomial.X (some ()) ^ 2 - 4617 * MvPolynomial.X (some ()) ^ 3)
    + MvPolynomial.X none * (1 - 63 * MvPolynomial.X (some ())))

def Q3 : MvPolynomial (Option Unit) ℚ :=
  (1 + 81 * MvPolynomial.X (some ()) ^ 2 + 2187 * MvPolynomial.X (some ()) ^ 4
    + 19683 * MvPolynomial.X (some ()) ^ 6)
  + MvPolynomial.X none * ((-3 - 486 * MvPolynomial.X (some ())
    - 5994 * MvPolynomial.X (some ()) ^ 2 - 13122 * MvPolynomial.X (some ()) ^ 3
    - 2187 * MvPolynomial.X (some ()) ^ 4)
    + MvPolynomial.X none * ((3 - 243 * MvPolynomial.X (some ()) + 81 * MvPolynomial.X (some ()) ^ 2)
    + MvPolynomial.X none * (-1)))

def T2 : PowerSeries (MvPowerSeries Unit ℚ) := PowerSeries.mk fun i => iota (sec (h2 i))

lemma OE_Q3 : OE (Q3 : MvPowerSeries (Option Unit) ℚ) = PowerSeries.C (iota q0)
    + PowerSeries.X * (PowerSeries.C (iota q1) + PowerSeries.X * (PowerSeries.C (iota q2)
    + PowerSeries.X * PowerSeries.C (iota q3))) := by
  rw [cH_eq]
  simp only [Q3, q0, q1, q2, q3, map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, cH_X,
    MvPowerSeries.optionEquivLeft_X_some, MvPowerSeries.optionEquivLeft_X_none, iota_X]

lemma OE_P3 : OE (P3 : MvPowerSeries (Option Unit) ℚ) = PowerSeries.C (iota p0)
    + PowerSeries.X * (PowerSeries.C (iota p1) + PowerSeries.X * PowerSeries.C (iota p2)) := by
  rw [cH_eq]
  simp only [P3, p0, p1, p2, map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, cH_X,
    MvPowerSeries.optionEquivLeft_X_some, MvPowerSeries.optionEquivLeft_X_none, iota_X]

lemma sec_iota (q g : PowerSeries ℚ) : iota q * iota (sec g) = iota (sec (ex3 q * g)) := by
  rw [← map_mul, sec_ex3_mul]

lemma cX1 (f : PowerSeries (MvPowerSeries Unit ℚ)) :
    PowerSeries.coeff 1 (PowerSeries.X * f) = PowerSeries.coeff 0 f := PowerSeries.coeff_succ_X_mul 0 f

lemma cX2 (f : PowerSeries (MvPowerSeries Unit ℚ)) :
    PowerSeries.coeff 2 (PowerSeries.X * f) = PowerSeries.coeff 1 f := PowerSeries.coeff_succ_X_mul 1 f

lemma S2r : ex3 q0 * h2 (1 + 1) + (ex3 q1 * h2 1 + ex3 q2 * h2 0) = w2 := by
  rw [← add_assoc]; exact S2

lemma S3r (j : ℕ) : ex3 q0 * h2 (j + 1 + 1 + 1) + (ex3 q1 * h2 (j + 1 + 1)
    + (ex3 q2 * h2 (j + 1) + ex3 q3 * h2 j)) = 0 := by
  rw [← add_assoc, ← add_assoc]; exact S3 j

lemma hT2 : (PowerSeries.C (iota q0) + PowerSeries.X * (PowerSeries.C (iota q1)
    + PowerSeries.X * (PowerSeries.C (iota q2) + PowerSeries.X * PowerSeries.C (iota q3)))) * T2
    = PowerSeries.C (iota p0)
      + PowerSeries.X * (PowerSeries.C (iota p1) + PowerSeries.X * PowerSeries.C (iota p2)) := by
  ext i : 1
  rcases i with _ | _ | _ | j
  · simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, cX1, cX2, add_zero, zero_add, T2, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_C, Nat.add_one_ne_zero, one_ne_zero,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sec_iota, S0, secw0]
  · simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, cX1, cX2, add_zero, zero_add, T2, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_C, Nat.add_one_ne_zero, one_ne_zero,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sec_iota, sec_iota, ← map_add, ← sec_add, S1, secw1]
  · simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, cX1, cX2, add_zero, zero_add, T2, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_C, Nat.add_one_ne_zero, one_ne_zero,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sec_iota, sec_iota, sec_iota, ← map_add, ← map_add, ← sec_add, ← sec_add, S2r, secw2]
  · simp only [add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, cX1, cX2, add_zero, zero_add, T2, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_C, Nat.add_one_ne_zero, one_ne_zero,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sec_iota, sec_iota, sec_iota, sec_iota, ← map_add, ← map_add, ← map_add, ← sec_add,
      ← sec_add, ← sec_add, S3r, sec_zero, map_zero]

def B2 : MvPowerSeries (Option Unit) ℚ := OE.symm T2

lemma Q3_B2 : (Q3 : MvPowerSeries (Option Unit) ℚ) * B2 = P3 := by
  apply OE.injective
  rw [map_mul, B2, AlgEquiv.apply_symm_apply, OE_Q3, OE_P3, hT2]

lemma B2_diag (n : ℕ) : MvPowerSeries.coeff (diagO n) B2 = e (3 * n) := by
  rw [B2, coeff_diagO T2 (sec (h2 n)) n (by rw [T2, PowerSeries.coeff_mk]), sec, coeff_mk,
    h2_coeff]


/-! Product of the two blocks in four variables. -/

def e1 : Option Unit ↪ Fin 4 := ⟨fun o => o.elim 0 (fun _ => 1), by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all⟩

def e2 : Option Unit ↪ Fin 4 := ⟨fun o => o.elim 2 (fun _ => 3), by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all⟩

lemma e1_none : e1 none = 0 := rfl
lemma e1_some : e1 (some ()) = 1 := rfl
lemma e2_none : e2 none = 2 := rfl
lemma e2_some : e2 (some ()) = 3 := rfl

def diag4 (n : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n

lemma md1_0 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e1 y 0 = y none := by
  have h := Finsupp.mapDomain_apply e1.injective y none
  rwa [e1_none] at h
lemma md1_1 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e1 y 1 = y (some ()) := by
  have h := Finsupp.mapDomain_apply e1.injective y (some ())
  rwa [e1_some] at h
lemma md1_2 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e1 y 2 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨o, ho⟩
    rcases o with _ | ⟨⟨⟩⟩ <;> simp only [e1_none, e1_some] at ho <;> exact absurd ho (by decide))
lemma md1_3 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e1 y 3 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨o, ho⟩
    rcases o with _ | ⟨⟨⟩⟩ <;> simp only [e1_none, e1_some] at ho <;> exact absurd ho (by decide))
lemma md2_0 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e2 y 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨o, ho⟩
    rcases o with _ | ⟨⟨⟩⟩ <;> simp only [e2_none, e2_some] at ho <;> exact absurd ho (by decide))
lemma md2_1 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e2 y 1 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨o, ho⟩
    rcases o with _ | ⟨⟨⟩⟩ <;> simp only [e2_none, e2_some] at ho <;> exact absurd ho (by decide))
lemma md2_2 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e2 y 2 = y none := by
  have h := Finsupp.mapDomain_apply e2.injective y none
  rwa [e2_none] at h
lemma md2_3 (y : Option Unit →₀ ℕ) : Finsupp.mapDomain e2 y 3 = y (some ()) := by
  have h := Finsupp.mapDomain_apply e2.injective y (some ())
  rwa [e2_some] at h

lemma diag4_split (n : ℕ) :
    diag4 n = Finsupp.mapDomain e1 (diagO n) + Finsupp.mapDomain e2 (diagO n) := by
  ext i
  fin_cases i <;> simp [diag4, diagO, md1_0, md1_1, md1_2, md1_3, md2_0, md2_1, md2_2, md2_3]

lemma had (F G : MvPowerSeries (Option Unit) ℚ) (n : ℕ) :
    MvPowerSeries.coeff (diag4 n) (MvPowerSeries.rename e1 F * MvPowerSeries.rename e2 G)
      = MvPowerSeries.coeff (diagO n) F * MvPowerSeries.coeff (diagO n) G := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
    (Finsupp.mapDomain e1 (diagO n), Finsupp.mapDomain e2 (diagO n))]
  · rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_eq_mapDomain,
      MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    by_cases ha : a ∈ Set.range (Finsupp.mapDomain e1)
    · by_cases hb : b ∈ Set.range (Finsupp.mapDomain e2)
      · exfalso
        obtain ⟨y, rfl⟩ := ha
        obtain ⟨z, rfl⟩ := hb
        apply hne
        have h0 := Finsupp.ext_iff.mp hab 0
        have h1 := Finsupp.ext_iff.mp hab 1
        have h2 := Finsupp.ext_iff.mp hab 2
        have h3 := Finsupp.ext_iff.mp hab 3
        simp [md1_0, md1_1, md1_2, md1_3, md2_0, md2_1, md2_2, md2_3, diag4] at h0 h1 h2 h3
        have hy : y = diagO n := by
          ext o; cases o <;> simp [diagO, h0, h1]
        have hz : z = diagO n := by
          ext o; cases o <;> simp [diagO, h2, h3]
        rw [hy, hz]
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hb, mul_zero]
    · rw [MvPowerSeries.coeff_rename_eq_zero _ _ ha, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← diag4_split]

/-! Pochhammer bookkeeping. -/

lemma poch3 (n : ℕ) : (ascPochhammer ℚ (3 * n)).eval (1 / 3 : ℚ)
    = 27 ^ n * (ascPochhammer ℚ n).eval (1 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ)
      * (ascPochhammer ℚ n).eval (7 / 9 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [ascPochhammer_succ_eval]
    rw [ih]
    push_cast
    ring

lemma fact3 (n : ℕ) : ((3 * n).factorial : ℚ)
    = 27 ^ n * (n.factorial : ℚ) * (ascPochhammer ℚ n).eval (1 / 3 : ℚ)
      * (ascPochhammer ℚ n).eval (2 / 3 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    rw [ih]
    ring

end

end OMA.P_oeis_a275453

open OMA.P_oeis_a275453 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275453.main := by
  have hc : MvPolynomial.constantCoeff
      (MvPolynomial.rename e1 Q1 * MvPolynomial.rename e2 Q3 : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    rw [map_mul, MvPolynomial.constantCoeff_rename, MvPolynomial.constantCoeff_rename]
    have h9 : MvPolynomial.constantCoeff (9 : MvPolynomial (Option Unit) ℚ) = 9 := map_ofNat _ 9
    simp [Q1, Q3, h9]
  refine ⟨4, MvPolynomial.rename e1 P1 * MvPolynomial.rename e2 P3,
    MvPolynomial.rename e1 Q1 * MvPolynomial.rename e2 Q3, hc, fun n => ?_⟩
  have hS : ((MvPolynomial.rename e1 Q1 * MvPolynomial.rename e2 Q3 : MvPolynomial (Fin 4) ℚ)
      : MvPowerSeries (Fin 4) ℚ) * (MvPowerSeries.rename e1 F1 * MvPowerSeries.rename e2 B2)
      = ((MvPolynomial.rename e1 P1 * MvPolynomial.rename e2 P3 : MvPolynomial (Fin 4) ℚ)
        : MvPowerSeries (Fin 4) ℚ) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← MvPowerSeries.rename_coe,
      ← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe,
      ← Q1_F1, ← Q3_B2, map_mul, map_mul]
    ring
  have hQ0 : MvPowerSeries.constantCoeff ((MvPolynomial.rename e1 Q1 * MvPolynomial.rename e2 Q3 :
      MvPolynomial (Fin 4) ℚ) : MvPowerSeries (Fin 4) ℚ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq]
    exact hc
  rw [← hS, mul_right_comm, MvPowerSeries.mul_inv_cancel _ hQ0, one_mul,
    show (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) = diag4 n from rfl, had, F1_diag,
    B2_diag, e_closed, e_closed]
  unfold OMA.S_oeis_a275453.a
  rw [poch3, fact3]
  have h1 : (ascPochhammer ℚ n).eval (1 / 3 : ℚ) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
  have h2 : (ascPochhammer ℚ n).eval (2 / 3 : ℚ) ≠ 0 := (ascPochhammer_pos n _ (by norm_num)).ne'
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [show (9 : ℚ) ^ (3 * n) = 729 ^ n by rw [pow_mul]; norm_num, div_pow, one_pow]
  field_simp
