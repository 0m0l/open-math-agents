import OMAStatements.S_mo_326727
import Mathlib

namespace OMA.P_mo_326727

open scoped ENNReal NNReal Matrix
open Filter Topology Complex

lemma sl_mul_val (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (A * B).1 = A.1 * B.1 :=
  rfl

lemma sl_one_val :
    (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 1 :=
  rfl

lemma mat_mul_entry (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma mat_det_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

/-- Matrix entrywise l-infinity operator norm on 2x2 complex matrices. -/
noncomputable def mnorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)

lemma mnorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ mnorm A := by
  unfold mnorm
  exact le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

lemma mnorm_zero : mnorm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [mnorm]

lemma mnorm_one : mnorm (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [mnorm]

lemma mnorm_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : mnorm (A + B) ≤ mnorm A + mnorm B := by
  unfold mnorm
  rw [max_le_iff]
  constructor
  · have h0 := norm_add_le (A 0 0) (B 0 0)
    have h1 := norm_add_le (A 0 1) (B 0 1)
    have ha : ‖A 0 0‖ + ‖A 0 1‖ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := le_max_left _ _
    have hb : ‖B 0 0‖ + ‖B 0 1‖ ≤ max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := le_max_left _ _
    simp only [Matrix.add_apply]
    linarith
  · have h0 := norm_add_le (A 1 0) (B 1 0)
    have h1 := norm_add_le (A 1 1) (B 1 1)
    have ha : ‖A 1 0‖ + ‖A 1 1‖ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := le_max_right _ _
    have hb : ‖B 1 0‖ + ‖B 1 1‖ ≤ max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := le_max_right _ _
    simp only [Matrix.add_apply]
    linarith

lemma mnorm_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : mnorm (c • A) = ‖c‖ * mnorm A := by
  unfold mnorm
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_add]
  exact (mul_max_of_nonneg _ _ (norm_nonneg c)).symm

lemma mnorm_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : mnorm (A * B) ≤ mnorm A * mnorm B := by
  unfold mnorm
  have hb0 : ‖B 0 0‖ + ‖B 0 1‖ ≤ max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := le_max_left _ _
  have hb1 : ‖B 1 0‖ + ‖B 1 1‖ ≤ max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := le_max_right _ _
  have ha0 : ‖A 0 0‖ + ‖A 0 1‖ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := le_max_left _ _
  have ha1 : ‖A 1 0‖ + ‖A 1 1‖ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := le_max_right _ _
  have hbn : 0 ≤ max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) :=
    le_max_of_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [max_le_iff]
  constructor
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    calc
      ‖A 0 0 * B 0 0 + A 0 1 * B 1 0‖ + ‖A 0 0 * B 0 1 + A 0 1 * B 1 1‖
        ≤ (‖A 0 0‖ * ‖B 0 0‖ + ‖A 0 1‖ * ‖B 1 0‖) +
            (‖A 0 0‖ * ‖B 0 1‖ + ‖A 0 1‖ * ‖B 1 1‖) := by
          gcongr <;> exact (norm_add_le _ _).trans (by simp)
      _ = ‖A 0 0‖ * (‖B 0 0‖ + ‖B 0 1‖) + ‖A 0 1‖ * (‖B 1 0‖ + ‖B 1 1‖) := by ring
      _ ≤ ‖A 0 0‖ * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) +
            ‖A 0 1‖ * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by
          gcongr
      _ = (‖A 0 0‖ + ‖A 0 1‖) * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by ring
      _ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) *
            max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by
          gcongr
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    calc
      ‖A 1 0 * B 0 0 + A 1 1 * B 1 0‖ + ‖A 1 0 * B 0 1 + A 1 1 * B 1 1‖
        ≤ (‖A 1 0‖ * ‖B 0 0‖ + ‖A 1 1‖ * ‖B 1 0‖) +
            (‖A 1 0‖ * ‖B 0 1‖ + ‖A 1 1‖ * ‖B 1 1‖) := by
          gcongr <;> exact (norm_add_le _ _).trans (by simp)
      _ = ‖A 1 0‖ * (‖B 0 0‖ + ‖B 0 1‖) + ‖A 1 1‖ * (‖B 1 0‖ + ‖B 1 1‖) := by ring
      _ ≤ ‖A 1 0‖ * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) +
            ‖A 1 1‖ * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by
          gcongr
      _ = (‖A 1 0‖ + ‖A 1 1‖) * max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by ring
      _ ≤ max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) *
            max (‖B 0 0‖ + ‖B 0 1‖) (‖B 1 0‖ + ‖B 1 1‖) := by
          gcongr

lemma norm_entry_le_mnorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ‖A i j‖ ≤ mnorm A := by
  unfold mnorm
  fin_cases i <;> fin_cases j
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_right _ _)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_right _ _)

lemma mnorm_pow_sub_pow (A B : Matrix (Fin 2) (Fin 2) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hA : mnorm A ≤ M) (hB : mnorm B ≤ M) :
    ∀ n : ℕ, mnorm (A ^ n - B ^ n) ≤ (n : ℝ) * M ^ (n - 1) * mnorm (A - B)
  | 0 => by simp [mnorm_zero]
  | n + 1 => by
    have hpowA : mnorm (A ^ n) ≤ M ^ n := by
      clear hB
      induction n with
      | zero => simp [mnorm_one]
      | succ k ih =>
        rw [pow_succ']
        calc
          mnorm (A * A ^ k) ≤ mnorm A * mnorm (A ^ k) := mnorm_mul _ _
          _ ≤ M * M ^ k := mul_le_mul hA ih (mnorm_nonneg _) hM
          _ = M ^ (k + 1) := by rw [pow_succ']
    have hdec : A ^ (n + 1) - B ^ (n + 1) = (A - B) * A ^ n + B * (A ^ n - B ^ n) := by
      simp only [pow_succ', sub_mul, mul_sub]
      abel
    rw [hdec]
    have ih := mnorm_pow_sub_pow A B M hM hA hB n
    calc
      mnorm ((A - B) * A ^ n + B * (A ^ n - B ^ n))
        ≤ mnorm ((A - B) * A ^ n) + mnorm (B * (A ^ n - B ^ n)) := mnorm_add _ _
      _ ≤ mnorm (A - B) * mnorm (A ^ n) + mnorm B * mnorm (A ^ n - B ^ n) :=
          add_le_add (mnorm_mul _ _) (mnorm_mul _ _)
      _ ≤ mnorm (A - B) * M ^ n + M * ((n : ℝ) * M ^ (n - 1) * mnorm (A - B)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpowA (mnorm_nonneg _))
            (mul_le_mul hB ih (mnorm_nonneg _) hM)
      _ ≤ (n + 1 : ℕ) * M ^ n * mnorm (A - B) := by
          cases n with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel]
            have h1 : M * (((k + 1 : ℕ) : ℝ) * M ^ k * mnorm (A - B)) =
                ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * mnorm (A - B) := by
              rw [pow_succ']
              ring
            rw [h1]
            push_cast
            linarith

/-- The counterexample matrix loop in SL_2(C). -/
def fMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![z, 1], ![-(1 + z ^ 2), -z]]

def fMatInv (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![-z, -1], ![1 + z ^ 2, z]]

lemma fMat_det (z : ℂ) : (fMat z).det = 1 := by
  rw [mat_det_two]
  simp only [fMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

lemma fMatInv_mul_fMat (z : ℂ) : fMatInv z * fMat z = 1 := by
  ext i j
  rw [mat_mul_entry]
  fin_cases i <;> fin_cases j <;> simp [fMatInv, fMat] <;> ring

lemma fMat_mul_fMatInv (z : ℂ) : fMat z * fMatInv z = 1 := by
  ext i j
  rw [mat_mul_entry]
  fin_cases i <;> fin_cases j <;> simp [fMatInv, fMat] <;> ring

def f (z : Circle) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨fMat (z : ℂ), fMat_det (z : ℂ)⟩

lemma f_laurent (i j : Fin 2) :
    ∃ p : LaurentPolynomial ℂ, ∀ z : Circle,
      f z i j = LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p := by
  fin_cases i <;> fin_cases j
  · refine ⟨LaurentPolynomial.T 1, fun z => ?_⟩
    simp [f, fMat, LaurentPolynomial.eval₂_T]
  · refine ⟨1, fun z => ?_⟩
    simp [f, fMat]
  · refine ⟨-(1 + LaurentPolynomial.T 2), fun z => ?_⟩
    simp [f, fMat, LaurentPolynomial.eval₂_T, zpow_ofNat]
  · refine ⟨-LaurentPolynomial.T 1, fun z => ?_⟩
    simp [f, fMat, LaurentPolynomial.eval₂_T]

/-- Conjugation diagonalization matrices for fMat. -/
noncomputable def Pmat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 1], ![I - z, -I - z]]

noncomputable def Pinv (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I / 2) • (![![-I - z, -1], ![z - I, 1]] : Matrix (Fin 2) (Fin 2) ℂ)

noncomputable def Dmat : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![I, 0], ![0, -I]]

def Nmat : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 1], ![-1, -1]]

lemma fMat_diag (z : ℂ) : fMat z = Pmat z * Dmat * Pinv z := by
  ext i j
  rw [mat_mul_entry, mat_mul_entry, mat_mul_entry]
  fin_cases i <;> fin_cases j <;>
    (simp [fMat, Pmat, Dmat, Pinv]; ring_nf; try simp [Complex.I_sq]; try ring)

lemma Pinv_mul_Pmat (u v : ℂ) :
    Pinv u * Pmat v = 1 + ((I / 2) * (v - u)) • Nmat := by
  ext i j
  rw [mat_mul_entry, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    (simp [Pinv, Pmat, Nmat]; ring_nf; try simp [Complex.I_sq]; try ring)

lemma mnorm_Dmat : mnorm Dmat = 1 := by
  simp [mnorm, Dmat]

lemma mnorm_Nmat : mnorm Nmat = 2 := by
  simp [mnorm, Nmat]
  norm_num

lemma mnorm_Pmat (z : ℂ) (hz : ‖z‖ = 1) : mnorm (Pmat z) ≤ 4 := by
  unfold mnorm Pmat
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, norm_one]
  · have h1 : ‖I - z‖ ≤ 2 := (norm_sub_le I z).trans (by simp [hz]; norm_num)
    have h2 : ‖-I - z‖ ≤ 2 := (norm_sub_le (-I) z).trans (by simp [hz]; norm_num)
    rw [max_le_iff]
    constructor
    · norm_num
    · linarith

lemma mnorm_Pinv (z : ℂ) (hz : ‖z‖ = 1) : mnorm (Pinv z) ≤ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![-I - z, -1], ![z - I, 1]]
  change mnorm ((I / 2) • A) ≤ 2
  rw [mnorm_smul]
  have hI2 : ‖I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [hI2]
  have h1 : ‖-I - z‖ ≤ 2 := (norm_sub_le (-I) z).trans (by simp [hz]; norm_num)
  have h2 : ‖z - I‖ ≤ 2 := (norm_sub_le z I).trans (by simp [hz]; norm_num)
  have hm : mnorm A ≤ 4 := by
    unfold mnorm A
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_one]
    rw [max_le_iff]
    constructor
    · linarith
    · linarith
  linarith

lemma complex_exp_I_bound {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I)‖ ≤ θ ^ 2 := by
  have hx : ‖(θ : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact hθ
  have hb := Complex.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have hnorm : ‖(θ : ℂ) * I‖ ^ 2 = θ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hb
  nlinarith [sq_nonneg θ]

lemma complex_exp_I_sub_one_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ 2 * |θ| := by
  have h1 := complex_exp_I_bound hθ
  have h2 : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤
      ‖Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I)‖ + ‖(θ : ℂ) * I‖ := by
    have heq : Complex.exp ((θ : ℂ) * I) - 1 =
        (Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I)) + (θ : ℂ) * I := by ring
    rw [heq]
    exact norm_add_le _ _
  have h3 : ‖(θ : ℂ) * I‖ = |θ| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have h4 : θ ^ 2 ≤ |θ| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg θ) hθ
  linarith

noncomputable def wRoot (n k : ℕ) : ℂ :=
  (Circle.exp (2 * Real.pi * k / n) : ℂ)

lemma norm_wRoot (n k : ℕ) : ‖wRoot n k‖ = 1 := by
  unfold wRoot
  exact Circle.norm_coe _

lemma wRoot_diff (n k : ℕ) (hn : 7 ≤ n) :
    ‖wRoot n (k + 1) - wRoot n k‖ ≤ 4 * Real.pi / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpi : 2 * Real.pi / n ≤ 1 := by
    have hp : Real.pi < 3.15 := Real.pi_lt_d2
    have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    linarith
  have hθ : |2 * Real.pi / (n : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact hpi
  have hmul : wRoot n (k + 1) = wRoot n k * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) := by
    unfold wRoot
    rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hn0]
  rw [hmul, show wRoot n k * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) - wRoot n k =
      wRoot n k * (Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * I) - 1) by ring]
  rw [norm_mul, norm_wRoot, one_mul]
  have hb := complex_exp_I_sub_one_le hθ
  rw [abs_of_nonneg (by positivity)] at hb
  linarith [show 2 * (2 * Real.pi / (n : ℝ)) = 4 * Real.pi / (n : ℝ) by ring]

noncomputable def Qmat (n m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((List.range m).reverse).map fun k => fMat (wRoot n k)).prod

noncomputable def Rmat (n : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => Dmat
  | m + 1 => Dmat * (Pinv (wRoot n m) * Pmat (wRoot n (m - 1))) * Rmat n m

lemma Qmat_succ (n m : ℕ) : Qmat n (m + 1) = fMat (wRoot n m) * Qmat n m := by
  unfold Qmat
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons]

lemma Qmat_eq_diag (n : ℕ) :
    ∀ m : ℕ, 1 ≤ m → Qmat n m = Pmat (wRoot n (m - 1)) * Rmat n m * Pinv (wRoot n 0)
  | 0, hm => by omega
  | 1, _ => by
    have hq : Qmat n 1 = fMat (wRoot n 0) := by
      simp [Qmat]
    rw [hq, fMat_diag]
    rfl
  | m + 2, _ => by
    have ih := Qmat_eq_diag n (m + 1) (by omega)
    rw [show m + 2 - 1 = m + 1 from rfl]
    rw [show m + 1 - 1 = m from rfl] at ih
    rw [Qmat_succ, ih, fMat_diag]
    simp only [Rmat, Nat.add_sub_cancel, Matrix.mul_assoc]

lemma mnorm_Rmat (n : ℕ) (hn : 7 ≤ n) :
    ∀ m : ℕ, 1 ≤ m → mnorm (Rmat n m) ≤ (1 + 4 * Real.pi / n) ^ (m - 1)
  | 0, hm => by omega
  | 1, _ => by simp [Rmat, mnorm_Dmat]
  | m + 2, _ => by
    have ih := mnorm_Rmat n hn (m + 1) (by omega)
    rw [show m + 1 - 1 = m from rfl] at ih
    rw [show m + 2 - 1 = m + 1 from rfl]
    have hstep : mnorm (Pinv (wRoot n (m + 1)) * Pmat (wRoot n m)) ≤ 1 + 4 * Real.pi / n := by
      rw [Pinv_mul_Pmat]
      calc
        mnorm (1 + ((I / 2) * (wRoot n m - wRoot n (m + 1))) • Nmat)
          ≤ mnorm 1 + mnorm (((I / 2) * (wRoot n m - wRoot n (m + 1))) • Nmat) := mnorm_add _ _
        _ = 1 + ‖(I / 2) * (wRoot n m - wRoot n (m + 1))‖ * 2 := by
            rw [mnorm_one, mnorm_smul, mnorm_Nmat]
        _ = 1 + ‖wRoot n (m + 1) - wRoot n m‖ := by
            rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_sub_rev]
            ring
        _ ≤ 1 + 4 * Real.pi / n := by gcongr; exact wRoot_diff n m hn
    have hnn : 0 ≤ 1 * (1 + 4 * Real.pi / (n : ℝ)) := by positivity
    simp only [Rmat, Nat.add_sub_cancel]
    calc
      mnorm (Dmat * (Pinv (wRoot n (m + 1)) * Pmat (wRoot n m)) * Rmat n (m + 1))
        ≤ mnorm (Dmat * (Pinv (wRoot n (m + 1)) * Pmat (wRoot n m))) * mnorm (Rmat n (m + 1)) :=
          mnorm_mul _ _
      _ ≤ (mnorm Dmat * mnorm (Pinv (wRoot n (m + 1)) * Pmat (wRoot n m))) *
            mnorm (Rmat n (m + 1)) := by
          gcongr
          · exact mnorm_nonneg _
          · exact mnorm_mul _ _
      _ ≤ (1 * (1 + 4 * Real.pi / n)) * (1 + 4 * Real.pi / n) ^ m := by
          rw [mnorm_Dmat]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hstep zero_le_one) ih
            (mnorm_nonneg _) hnn
      _ = (1 + 4 * Real.pi / n) ^ (m + 1) := by rw [one_mul, pow_succ']

lemma mnorm_Qmat_le (n : ℕ) (hn : 7 ≤ n) : mnorm (Qmat n n) ≤ 8 * Real.exp (4 * Real.pi) := by
  have hq := Qmat_eq_diag n n (by omega)
  have hr := mnorm_Rmat n hn n (by omega)
  have hexp : (1 + 4 * Real.pi / (n : ℝ)) ^ (n - 1) ≤ Real.exp (4 * Real.pi) := by
    have hge1 : 1 ≤ 1 + 4 * Real.pi / (n : ℝ) := by
      linarith [show 0 ≤ 4 * Real.pi / (n : ℝ) by positivity]
    have h0 : (1 + 4 * Real.pi / (n : ℝ)) ^ (n - 1) ≤ (1 + 4 * Real.pi / (n : ℝ)) ^ n :=
      pow_le_pow_right₀ hge1 (Nat.sub_le n 1)
    have h1 : 1 + 4 * Real.pi / (n : ℝ) ≤ Real.exp (4 * Real.pi / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (4 * Real.pi / (n : ℝ))]
    have h2 : (1 + 4 * Real.pi / (n : ℝ)) ^ n ≤ (Real.exp (4 * Real.pi / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    have h3 : (Real.exp (4 * Real.pi / (n : ℝ))) ^ n = Real.exp (4 * Real.pi) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    exact h0.trans (h2.trans_eq h3)
  rw [hq]
  have hP1 : mnorm (Pmat (wRoot n (n - 1))) ≤ 4 := mnorm_Pmat _ (norm_wRoot _ _)
  have hP2 : mnorm (Pinv (wRoot n 0)) ≤ 2 := mnorm_Pinv _ (norm_wRoot _ _)
  have hR : mnorm (Rmat n n) ≤ Real.exp (4 * Real.pi) := hr.trans hexp
  calc
    mnorm (Pmat (wRoot n (n - 1)) * Rmat n n * Pinv (wRoot n 0))
      ≤ mnorm (Pmat (wRoot n (n - 1)) * Rmat n n) * mnorm (Pinv (wRoot n 0)) := mnorm_mul _ _
    _ ≤ (mnorm (Pmat (wRoot n (n - 1))) * mnorm (Rmat n n)) * mnorm (Pinv (wRoot n 0)) :=
        mul_le_mul_of_nonneg_right (mnorm_mul _ _) (mnorm_nonneg _)
    _ ≤ (4 * Real.exp (4 * Real.pi)) * 2 :=
        mul_le_mul (mul_le_mul hP1 hR (mnorm_nonneg _) (by norm_num)) hP2 (mnorm_nonneg _) (by positivity)
    _ = 8 * Real.exp (4 * Real.pi) := by ring

lemma spectralRadius_le_of_det_one (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) :
    spectralRadius ℂ M ≤ ENNReal.ofReal (2 * mnorm M + 1) := by
  unfold spectralRadius
  refine iSup₂_le fun μ hμ => ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  let D : Matrix (Fin 2) (Fin 2) ℂ := ![![μ - M 0 0, -M 0 1], ![-M 1 0, μ - M 1 1]]
  have halg : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - M) = D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.algebraMap_eq_diagonal]
  rw [halg, mat_det_two] at hμ
  simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at hμ
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [mat_det_two] using hdet
  have hquad : μ ^ 2 = (M 0 0 + M 1 1) * μ - 1 := by
    linear_combination hμ - hdet'
  have hnorm_sq : ‖μ‖ ^ 2 ≤ ‖M 0 0 + M 1 1‖ * ‖μ‖ + 1 := by
    calc
      ‖μ‖ ^ 2 = ‖μ ^ 2‖ := by rw [norm_pow]
      _ = ‖(M 0 0 + M 1 1) * μ - 1‖ := by rw [hquad]
      _ ≤ ‖(M 0 0 + M 1 1) * μ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖M 0 0 + M 1 1‖ * ‖μ‖ + 1 := by rw [norm_mul, norm_one]
  have htr : ‖M 0 0 + M 1 1‖ ≤ 2 * mnorm M := by
    calc
      ‖M 0 0 + M 1 1‖ ≤ ‖M 0 0‖ + ‖M 1 1‖ := norm_add_le _ _
      _ ≤ mnorm M + mnorm M := add_le_add (norm_entry_le_mnorm M 0 0) (norm_entry_le_mnorm M 1 1)
      _ = 2 * mnorm M := by ring
  have hle : ‖μ‖ ≤ 2 * mnorm M + 1 := by
    by_contra! hgt
    have hnonneg : 0 ≤ 2 * mnorm M + 1 := by linarith [mnorm_nonneg M]
    have hmul : (2 * mnorm M + 1) * ‖μ‖ < ‖μ‖ * ‖μ‖ := by
      nlinarith [norm_nonneg μ]
    have hmul2 : ‖M 0 0 + M 1 1‖ * ‖μ‖ + 1 ≤ (2 * mnorm M) * ‖μ‖ + ‖μ‖ := by
      have h1 : 1 < ‖μ‖ := by linarith [mnorm_nonneg M]
      nlinarith [norm_nonneg μ]
    linarith [hnorm_sq]
  change ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (2 * mnorm M + 1)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal hle

lemma list_prod_coe_map {α : Type*} (g : α → Circle) :
    ∀ l : List α,
      ((l.map fun a => f (g a)).prod : Matrix (Fin 2) (Fin 2) ℂ) =
        (l.map fun a => fMat (g a : ℂ)).prod
  | [] => rfl
  | a :: as => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    change (f (g a) * (as.map fun x => f (g x)).prod).1 =
      fMat (g a : ℂ) * (as.map fun x => fMat (g x : ℂ)).prod
    rw [sl_mul_val, ← list_prod_coe_map g as]
    rfl

lemma sampledProduct_coe (n : ℕ) :
    (OMA.S_mo_326727.sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) = Qmat n n := by
  unfold OMA.S_mo_326727.sampledProduct Qmat
  rw [list_prod_coe_map (fun k : ℝ => Circle.exp (2 * Real.pi * k / ↑n))]
  have hcoe : ∀ l : List ℕ, (do let a ← l; pure (a : ℝ)) = l.map (Nat.cast : ℕ → ℝ) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      change (x : ℝ) :: (do let a ← xs; pure (a : ℝ)) = (x : ℝ) :: xs.map (Nat.cast : ℕ → ℝ)
      rw [ih]
  rw [hcoe, List.map_map]
  rfl

/-- First part of disproof: spectralRadius of sampledProduct f n does not grow exponentially. -/
lemma not_exp_growth :
    ¬ ∃ r : ℝ≥0, 1 < r ∧ ∀ᶠ n : ℕ in atTop,
      (r : ℝ≥0∞) ^ n ≤ spectralRadius ℂ
        (OMA.S_mo_326727.sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨r, hr, hev⟩
  have hev' := hev.and (Filter.eventually_ge_atTop 7)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (r : ℝ) ^ n ≤ 16 * Real.exp (4 * Real.pi) + 1 := by
    filter_upwards [hev'] with n ⟨hrn, hn7⟩
    have hsr : spectralRadius ℂ
        (OMA.S_mo_326727.sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) ≤
        ENNReal.ofReal (16 * Real.exp (4 * Real.pi) + 1) := by
      have hdet := (OMA.S_mo_326727.sampledProduct f n).2
      have hle := spectralRadius_le_of_det_one
        (OMA.S_mo_326727.sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) hdet
      have hm : mnorm (OMA.S_mo_326727.sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) ≤
          8 * Real.exp (4 * Real.pi) := by
        rw [sampledProduct_coe]
        exact mnorm_Qmat_le n hn7
      refine hle.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hle_enn : ((r : ℝ≥0∞) ^ n) ≤ ENNReal.ofReal (16 * Real.exp (4 * Real.pi) + 1) :=
      hrn.trans hsr
    have hcoe : (r : ℝ≥0∞) ^ n = ENNReal.ofReal ((r : ℝ) ^ n) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity)]
    rw [hcoe, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_enn
    exact hle_enn
  have htend : Tendsto (fun n : ℕ => (r : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hbound.and (htend.eventually_gt_atTop (16 * Real.exp (4 * Real.pi) + 1)))
  linarith [(hN N le_rfl).1, (hN N le_rfl).2]

/-- Part B: tangent generators and closed subgroup generation of SL_2(C). -/
noncomputable def Xmat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![I * z ^ 2, I * z], ![I * (z - z ^ 3), -I * z ^ 2]]

noncomputable def Aelem (z : Circle) (h : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (f z)⁻¹ * f (z * Circle.exp h)

lemma f_inv_val (z : Circle) : (f z)⁻¹.1 = fMatInv (z : ℂ) := by
  have h : (f z)⁻¹ * f z = 1 := inv_mul_cancel (f z)
  have h1 : (f z)⁻¹.1 * (f z).1 = 1 := by
    rw [← sl_mul_val, h, sl_one_val]
  calc
    (f z)⁻¹.1
      = (f z)⁻¹.1 * (fMat (z : ℂ) * fMatInv (z : ℂ)) := by
        rw [fMat_mul_fMatInv, mul_one]
    _ = ((f z)⁻¹.1 * (f z).1) * fMatInv (z : ℂ) := by
        rw [Matrix.mul_assoc]; rfl
    _ = fMatInv (z : ℂ) := by rw [h1, one_mul]

lemma Aelem_approx (z : Circle) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    mnorm ((Aelem z h).1 - (1 + (h : ℂ) • Xmat (z : ℂ))) ≤ 15 * h ^ 2 := by
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h2 : |2 * h| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hh1 : |h| ≤ 1 := by linarith
  have hw1 := complex_exp_I_bound hh1
  have hw2 := complex_exp_I_bound h2
  set w : ℂ := Complex.exp ((h : ℂ) * I)
  set δ₁ : ℂ := w - (1 + (h : ℂ) * I)
  set δ₂ : ℂ := w ^ 2 - (1 + (2 * h : ℂ) * I)
  have hw2_eq : Complex.exp (((2 * h : ℝ) : ℂ) * I) = w ^ 2 := by
    have h2' : ((2 * h : ℝ) : ℂ) * I = (2 : ℕ) * ((h : ℂ) * I) := by
      push_cast; ring
    rw [h2', Complex.exp_nat_mul]
  have hδ₁ : ‖δ₁‖ ≤ h ^ 2 := hw1
  have hδ₂ : ‖δ₂‖ ≤ 4 * h ^ 2 := by
    change ‖w ^ 2 - (1 + (2 * h : ℂ) * I)‖ ≤ 4 * h ^ 2
    rw [← hw2_eq]
    have hb := hw2
    push_cast at hb ⊢
    linarith
  let Emat : Matrix (Fin 2) (Fin 2) ℂ := ![![(z : ℂ) * δ₁, 0], ![-(z : ℂ) ^ 2 * δ₂, -(z : ℂ) * δ₁]]
  have hdec : (Aelem z h).1 - (1 + (h : ℂ) • Xmat (z : ℂ)) =
      fMatInv (z : ℂ) * Emat := by
    have hcoe : (Aelem z h).1 = fMatInv (z : ℂ) * fMat ((z : ℂ) * w) := by
      rw [Aelem, sl_mul_val, f_inv_val]
      congr 1
    rw [hcoe]
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      mat_mul_entry, mat_mul_entry]
    fin_cases i <;> fin_cases j <;>
      simp [fMatInv, fMat, Xmat, Emat, δ₁, δ₂] <;> ring
  rw [hdec]
  have hinv : mnorm (fMatInv (z : ℂ)) ≤ 3 := by
    unfold mnorm fMatInv
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_one]
    have h1z : ‖1 + (z : ℂ) ^ 2‖ ≤ 2 := by
      calc
        ‖1 + (z : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 2 := by simp [norm_pow, hz]; norm_num
    rw [max_le_iff]
    constructor
    · simp [hz]; norm_num
    · linarith
  have herr : mnorm Emat ≤ 5 * h ^ 2 := by
    unfold mnorm Emat
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, add_zero, norm_mul, norm_neg, norm_pow, hz, one_pow, one_mul]
    rw [max_le_iff]
    constructor <;> linarith [norm_nonneg δ₁, norm_nonneg δ₂]
  calc
    mnorm (fMatInv (z : ℂ) * Emat)
      ≤ mnorm (fMatInv (z : ℂ)) * mnorm Emat := mnorm_mul _ _
    _ ≤ 3 * (5 * h ^ 2) := mul_le_mul hinv herr (mnorm_nonneg _) (by norm_num)
    _ = 15 * h ^ 2 := by ring

noncomputable def Gprod (pts : List (Circle × ℝ)) (h : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (pts.map fun p => Aelem p.1 (p.2 * h)).prod

noncomputable def Xsum (pts : List (Circle × ℝ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (pts.map fun p => (p.2 : ℂ) • Xmat (p.1 : ℂ)).sum

lemma Gprod_mem (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hsub : Set.range f ⊆ H) (pts : List (Circle × ℝ)) (h : ℝ) :
    Gprod pts h ∈ H := by
  unfold Gprod
  induction pts with
  | nil => simp [H.one_mem]
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    refine H.mul_mem ?_ ih
    exact H.mul_mem (H.inv_mem (hsub ⟨p.1, rfl⟩)) (hsub ⟨p.1 * Circle.exp (p.2 * h), rfl⟩)

lemma Gprod_approx : ∀ pts : List (Circle × ℝ),
    ∃ δ > 0, ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ δ →
      mnorm ((Gprod pts h).1 - (1 + (h : ℂ) • Xsum pts)) ≤ C * h ^ 2
  | [] => ⟨1, by norm_num, 0, le_rfl, fun h _ => by simp [Gprod, Xsum, mnorm_zero]⟩
  | (z, c) :: rest => by
    obtain ⟨δ₁, hδ₁, C₁, hC₁, hrest⟩ := Gprod_approx rest
    set δ := min δ₁ (if c = 0 then 1 else 1 / (2 * |c|))
    have hδ : 0 < δ := by
      refine lt_min hδ₁ ?_
      split_ifs with hc
      · norm_num
      · positivity
    have hhc : ∀ h : ℝ, |h| ≤ δ → |c * h| ≤ 1 / 2 := by
      intro h hh
      have hle : |h| ≤ if c = 0 then 1 else 1 / (2 * |c|) := hh.trans (min_le_right _ _)
      split_ifs at hle with hc
      · subst hc; norm_num
      · rw [abs_mul]
        have hcpos : 0 < |c| := abs_pos.2 hc
        calc
          |c| * |h| ≤ |c| * (1 / (2 * |c|)) := by gcongr
          _ = 1 / 2 := by field_simp [hcpos.ne']
    let X₁ : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • Xmat (z : ℂ)
    let X₂ : Matrix (Fin 2) (Fin 2) ℂ := Xsum rest
    let M₁ := mnorm X₁
    let M₂ := mnorm X₂
    let B₂ := 1 + δ * M₂ + C₁ * δ ^ 2
    let B₁ := 1 + δ * M₁
    let C := 15 * c ^ 2 * B₂ + B₁ * C₁ + mnorm (X₁ * X₂)
    have hB₂ : 0 ≤ B₂ := by positivity [mnorm_nonneg X₂]
    have hB₁ : 0 ≤ B₁ := by positivity [mnorm_nonneg X₁]
    refine ⟨δ, hδ, C, by positivity [mnorm_nonneg (X₁ * X₂)], fun h hh => ?_⟩
    let U : Matrix (Fin 2) (Fin 2) ℂ := (Aelem z (c * h)).1
    let V : Matrix (Fin 2) (Fin 2) ℂ := (Gprod rest h).1
    let E₁ : Matrix (Fin 2) (Fin 2) ℂ := U - (1 + (h : ℂ) • X₁)
    let E₂ : Matrix (Fin 2) (Fin 2) ℂ := V - (1 + (h : ℂ) • X₂)
    have hE1 : mnorm E₁ ≤ 15 * c ^ 2 * h ^ 2 := by
      have heq : (h : ℂ) • X₁ = ((c * h : ℝ) : ℂ) • Xmat (z : ℂ) := by
        simp only [X₁, smul_smul]; push_cast; rw [mul_comm]
      change mnorm (U - (1 + (h : ℂ) • X₁)) ≤ 15 * c ^ 2 * h ^ 2
      rw [heq]
      have hA := Aelem_approx z (hhc h hh)
      linarith [show (c * h) ^ 2 = c ^ 2 * h ^ 2 by ring]
    have hE2 : mnorm E₂ ≤ C₁ * h ^ 2 := hrest h (hh.trans (min_le_left _ _))
    have hV : mnorm V ≤ B₂ := by
      have hv1 : V = (1 + (h : ℂ) • X₂) + E₂ := by simp [E₂]
      rw [hv1]
      have h12 := mnorm_add (1 + (h : ℂ) • X₂) E₂
      have h1x : mnorm (1 + (h : ℂ) • X₂) ≤ 1 + |h| * M₂ := by
        calc
          mnorm (1 + (h : ℂ) • X₂) ≤ mnorm 1 + mnorm ((h : ℂ) • X₂) := mnorm_add _ _
          _ = 1 + |h| * M₂ := by rw [mnorm_one, mnorm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hh2 : h ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg h]) hh
      calc
        mnorm (1 + (h : ℂ) • X₂ + E₂) ≤ (1 + |h| * M₂) + C₁ * h ^ 2 := by linarith
        _ ≤ 1 + δ * M₂ + C₁ * δ ^ 2 := by gcongr; exact mnorm_nonneg X₂
    have h1X1 : mnorm (1 + (h : ℂ) • X₁) ≤ B₁ := by
      calc
        mnorm (1 + (h : ℂ) • X₁) ≤ mnorm 1 + mnorm ((h : ℂ) • X₁) := mnorm_add _ _
        _ = 1 + |h| * M₁ := by rw [mnorm_one, mnorm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + δ * M₁ := by gcongr; exact mnorm_nonneg X₁
    have hUV : (Gprod ((z, c) :: rest) h).1 -
        (1 + (h : ℂ) • Xsum ((z, c) :: rest)) =
        E₁ * V + (1 + (h : ℂ) • X₁) * E₂ + ((h : ℂ) ^ 2) • (X₁ * X₂) := by
      have hg : (Gprod ((z, c) :: rest) h).1 = U * V := by
        change (Aelem z (c * h) * Gprod rest h).1 = U * V
        rw [sl_mul_val]
      have hx : Xsum ((z, c) :: rest) = X₁ + X₂ := by simp [Xsum, X₁, X₂]
      rw [hg, hx]
      have hmulX : ((h : ℂ) • X₁) * ((h : ℂ) • X₂) = ((h : ℂ) ^ 2) • (X₁ * X₂) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      calc
        U * V - (1 + (h : ℂ) • (X₁ + X₂))
          = (U - (1 + (h : ℂ) • X₁)) * V + (1 + (h : ℂ) • X₁) * (V - (1 + (h : ℂ) • X₂)) +
              ((h : ℂ) • X₁) * ((h : ℂ) • X₂) := by
                simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, smul_add]
                abel
        _ = E₁ * V + (1 + (h : ℂ) • X₁) * E₂ + ((h : ℂ) ^ 2) • (X₁ * X₂) := by
              rw [hmulX]
    rw [hUV]
    have hnorm_sq : ‖(h : ℂ) ^ 2‖ = h ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      mnorm (E₁ * V + (1 + (h : ℂ) • X₁) * E₂ + ((h : ℂ) ^ 2) • (X₁ * X₂))
        ≤ mnorm (E₁ * V + (1 + (h : ℂ) • X₁) * E₂) + mnorm (((h : ℂ) ^ 2) • (X₁ * X₂)) :=
          mnorm_add _ _
      _ ≤ (mnorm (E₁ * V) + mnorm ((1 + (h : ℂ) • X₁) * E₂)) + h ^ 2 * mnorm (X₁ * X₂) := by
          rw [mnorm_smul, hnorm_sq]
          gcongr
          exact mnorm_add _ _
      _ ≤ (mnorm E₁ * mnorm V + mnorm (1 + (h : ℂ) • X₁) * mnorm E₂) +
            h ^ 2 * mnorm (X₁ * X₂) := by
          gcongr <;> exact mnorm_mul _ _
      _ ≤ (15 * c ^ 2 * h ^ 2 * B₂ + B₁ * (C₁ * h ^ 2)) + h ^ 2 * mnorm (X₁ * X₂) := by
          gcongr
          · exact mnorm_nonneg V
          · exact mnorm_nonneg E₂
      _ = C * h ^ 2 := by simp only [C]; ring

lemma tendsto_one_add_smul_of_sq_zero (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hH_cl : IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hH_sub : Set.range f ⊆ H)
    (pts : List (Circle × ℝ)) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT_sq : T * T = 0) (hX : Xsum pts = T) (t : ℝ)
    (hdet : (1 + (t : ℂ) • T).det = 1) :
    (⟨1 + (t : ℂ) • T, hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ H := by
  obtain ⟨δ, hδ, C, hC, happrox⟩ := Gprod_approx pts
  have hpow : ∀ (a : ℂ) (n : ℕ), (1 + a • T) ^ n = 1 + (n : ℂ) • (a • T) := by
    intro a n
    induction n with
    | zero => simp
    | succ k ih =>
      have hzero : ((k : ℂ) • (a • T)) * (a • T) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hT_sq, smul_zero, smul_zero, smul_zero]
      calc
        (1 + a • T) ^ (k + 1)
          = (1 + (k : ℂ) • (a • T)) * (1 + a • T) := by rw [pow_succ, ih]
        _ = 1 + a • T + (k : ℂ) • (a • T) + ((k : ℂ) • (a • T)) * (a • T) := by
            simp only [add_mul, mul_add, one_mul, mul_one]
            abel
        _ = 1 + ((k + 1 : ℕ) : ℂ) • (a • T) := by
            rw [hzero, add_zero, add_assoc]
            congr 1
            push_cast
            rw [add_smul, one_smul, add_comm]
  set K := |t| * mnorm T + C * t ^ 2
  have hK : 0 ≤ K := by positivity [mnorm_nonneg T]
  have htend_mnorm : Tendsto
      (fun n : ℕ => mnorm ((Gprod pts (t / n) ^ n).1 - (1 + (t : ℂ) • T)))
      atTop (nhds 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        mnorm ((Gprod pts (t / n) ^ n).1 - (1 + (t : ℂ) • T)) ≤ Real.exp K * (C * t ^ 2) / n := by
      have hN : ∃ N : ℕ, 1 ≤ N ∧ |t| / δ ≤ N := by
        obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (|t| / δ))
        exact ⟨N, by exact_mod_cast (le_max_left 1 (|t| / δ)).trans hN, (le_max_right _ _).trans hN⟩
      obtain ⟨N, hN1, hNδ⟩ := hN
      refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := hN1.trans hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn0c : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      have hnpos : (0 : ℝ) < n := by positivity
      have htn : |t / (n : ℝ)| ≤ δ := by
        rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
        have hle : |t| / δ ≤ (n : ℝ) := hNδ.trans (by exact_mod_cast hn)
        rw [div_le_iff₀ hδ] at hle
        linarith
      set A := (Gprod pts (t / n)).1
      set B := 1 + ((t / n : ℝ) : ℂ) • T
      have hAB : mnorm (A - B) ≤ C * (t / n) ^ 2 := by
        simpa [A, B, hX] using happrox (t / n) htn
      have hB : mnorm B ≤ 1 + |t| * mnorm T / n := by
        calc
          mnorm B ≤ mnorm 1 + mnorm (((t / n : ℝ) : ℂ) • T) := mnorm_add _ _
          _ = 1 + |t / (n : ℝ)| * mnorm T := by
            rw [mnorm_one, mnorm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ = 1 + |t| * mnorm T / n := by
            rw [abs_div, abs_of_pos hnpos]
            ring
      have hM_A : mnorm A ≤ 1 + K / n := by
        have heq : A = B + (A - B) := by abel
        rw [heq]
        have hct : C * (t / (n : ℝ)) ^ 2 ≤ C * t ^ 2 / n := by
          have hn_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hsq : C * (t / (n : ℝ)) ^ 2 = C * t ^ 2 / ((n : ℝ) * (n : ℝ)) := by ring
          rw [hsq]
          exact div_le_div_of_nonneg_left (by positivity) hnpos (by nlinarith)
        calc
          mnorm (B + (A - B)) ≤ mnorm B + mnorm (A - B) := mnorm_add _ _
          _ ≤ 1 + |t| * mnorm T / n + C * t ^ 2 / n := by linarith
          _ = 1 + K / n := by simp only [K]; ring
      have hM_B : mnorm B ≤ 1 + K / n := by
        have hct : 0 ≤ C * t ^ 2 / n := by positivity
        linarith [show 1 + |t| * mnorm T / n + C * t ^ 2 / n = 1 + K / n by simp only [K]; ring]
      have hBn : B ^ n = 1 + (t : ℂ) • T := by
        rw [hpow]
        congr 1
        rw [smul_smul]
        congr 1
        push_cast
        field_simp [hn0c]
      have hAn : (Gprod pts (t / n) ^ n).1 = A ^ n := by
        have hp : ∀ k : ℕ, (Gprod pts (t / n) ^ k).1 = A ^ k := by
          intro k
          induction k with
          | zero => exact sl_one_val
          | succ m ihm =>
            rw [pow_succ, sl_mul_val, ihm, pow_succ]
        exact hp n
      rw [hAn, ← hBn]
      have hps := mnorm_pow_sub_pow A B (1 + K / n) (by positivity) hM_A hM_B n
      have hexp : (1 + K / (n : ℝ)) ^ (n - 1) ≤ Real.exp K := by
        have hge1 : 1 ≤ 1 + K / (n : ℝ) := by linarith [show 0 ≤ K / (n : ℝ) by positivity]
        have h0 : (1 + K / (n : ℝ)) ^ (n - 1) ≤ (1 + K / (n : ℝ)) ^ n :=
          pow_le_pow_right₀ hge1 (Nat.sub_le n 1)
        have h1 : 1 + K / (n : ℝ) ≤ Real.exp (K / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (K / (n : ℝ))]
        have h2 : (1 + K / (n : ℝ)) ^ n ≤ (Real.exp (K / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
        have h3 : (Real.exp (K / (n : ℝ))) ^ n = Real.exp K := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [hn0]
        exact h0.trans (h2.trans_eq h3)
      calc
        mnorm (A ^ n - B ^ n) ≤ (n : ℝ) * (1 + K / n) ^ (n - 1) * mnorm (A - B) := hps
        _ ≤ (n : ℝ) * Real.exp K * (C * (t / n) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hAB
            (mnorm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = Real.exp K * (C * t ^ 2) / n := by
          field_simp [hn0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n => mnorm_nonneg _) hev
    simpa using (tendsto_const_nhds (x := Real.exp K * (C * t ^ 2))).div_atTop tendsto_natCast_atTop_atTop
  have htend_sl : Tendsto (fun n : ℕ => Gprod pts (t / n) ^ n) atTop
      (nhds (⟨1 + (t : ℂ) • T, hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ)) := by
    let g : ℕ → {M : Matrix (Fin 2) (Fin 2) ℂ // M.det = 1} :=
      fun n => ⟨(Gprod pts (t / n) ^ n).1, (Gprod pts (t / n) ^ n).2⟩
    have hg : Tendsto g atTop (nhds (⟨1 + (t : ℂ) • T, hdet⟩ : {M : Matrix (Fin 2) (Fin 2) ℂ // M.det = 1})) := by
      rw [tendsto_subtype_rng]
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_mnorm
        (fun n => norm_nonneg _) (fun n => ?_)
      exact norm_entry_le_mnorm ((Gprod pts (t / n) ^ n).1 - (1 + (t : ℂ) • T)) i j
    exact hg
  exact hH_cl.mem_of_tendsto htend_sl
    (Filter.Eventually.of_forall fun n => H.pow_mem (Gprod_mem H hH_sub pts (t / n)) n)

noncomputable def uPt : Circle :=
  ⟨(3 + 4 * I) / 5, by
    change dist ((3 + 4 * I) / 5 : ℂ) 0 = 1
    rw [dist_zero_right, norm_div, Complex.norm_ofNat, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num⟩

noncomputable def negUPt : Circle :=
  ⟨-(3 + 4 * I) / 5, by
    change dist (-(3 + 4 * I) / 5 : ℂ) 0 = 1
    rw [dist_zero_right, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num⟩

noncomputable def vPt : Circle :=
  ⟨(3 - 4 * I) / 5, by
    change dist ((3 - 4 * I) / 5 : ℂ) 0 = 1
    rw [dist_zero_right, norm_div, Complex.norm_ofNat,
      show (3 : ℂ) - 4 * I = 3 + (-4 : ℝ) * I by push_cast; ring, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num⟩

noncomputable def negVPt : Circle :=
  ⟨-(3 - 4 * I) / 5, by
    change dist (-(3 - 4 * I) / 5 : ℂ) 0 = 1
    rw [dist_zero_right, norm_div, norm_neg, Complex.norm_ofNat,
      show (3 : ℂ) - 4 * I = 3 + (-4 : ℝ) * I by push_cast; ring, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num⟩

lemma uPt_coe : (uPt : ℂ) = (3 + 4 * I) / 5 := rfl
lemma negUPt_coe : (negUPt : ℂ) = -(3 + 4 * I) / 5 := rfl
lemma vPt_coe : (vPt : ℂ) = (3 - 4 * I) / 5 := rfl
lemma negVPt_coe : (negVPt : ℂ) = -(3 - 4 * I) / 5 := rfl

def upperMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![1, w], ![0, 1]]
def lowerMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![w, 1]]

lemma upperMat_det (w : ℂ) : (upperMat w).det = 1 := by
  rw [mat_det_two]
  simp [upperMat]

lemma lowerMat_det (w : ℂ) : (lowerMat w).det = 1 := by
  rw [mat_det_two]
  simp [lowerMat]

def upperSL (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨upperMat w, upperMat_det w⟩
def lowerSL (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨lowerMat w, lowerMat_det w⟩

lemma upperSL_add (w₁ w₂ : ℂ) : upperSL (w₁ + w₂) = upperSL w₁ * upperSL w₂ := by
  ext i j
  rw [sl_mul_val, mat_mul_entry]
  fin_cases i <;> fin_cases j <;> (simp [upperSL, upperMat]; try ring)

lemma lowerSL_add (w₁ w₂ : ℂ) : lowerSL (w₁ + w₂) = lowerSL w₁ * lowerSL w₂ := by
  ext i j
  rw [sl_mul_val, mat_mul_entry]
  fin_cases i <;> fin_cases j <;> (simp [lowerSL, lowerMat]; try ring)

lemma all_shears_mem (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hH_cl : IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hH_sub : Set.range f ⊆ H) :
    (∀ w : ℂ, upperSL w ∈ H) ∧ (∀ w : ℂ, lowerSL w ∈ H) := by
  let E12 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![0, 0]]
  let iE12 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, I], ![0, 0]]
  let E21 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![1, 0]]
  let iE21 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![I, 0]]
  have hE12_sq : E12 * E12 = 0 := by
    ext i j; rw [mat_mul_entry]; fin_cases i <;> fin_cases j <;> simp [E12]
  have hiE12_sq : iE12 * iE12 = 0 := by
    ext i j; rw [mat_mul_entry]; fin_cases i <;> fin_cases j <;> simp [iE12]
  have hE21_sq : E21 * E21 = 0 := by
    ext i j; rw [mat_mul_entry]; fin_cases i <;> fin_cases j <;> simp [E21]
  have hiE21_sq : iE21 * iE21 = 0 := by
    ext i j; rw [mat_mul_entry]; fin_cases i <;> fin_cases j <;> simp [iE21]
  let iPt : Circle := ⟨I, by change dist (I : ℂ) 0 = 1; simp⟩
  let negIPt : Circle := ⟨-I, by change dist (-I : ℂ) 0 = 1; simp⟩
  let onePt : Circle := 1
  let negOnePt : Circle := -1
  let pts_E12 : List (Circle × ℝ) :=
    [(iPt, 7 / 36), (negIPt, -(7 / 36)),
     (uPt, -(125 / 288)), (negUPt, 125 / 288),
     (vPt, 125 / 288), (negVPt, -(125 / 288))]
  let pts_iE12 : List (Circle × ℝ) := [(onePt, 1 / 2), (negOnePt, -(1 / 2))]
  let pts_E21 : List (Circle × ℝ) :=
    [(iPt, -(25 / 72)), (negIPt, 25 / 72),
     (uPt, 125 / 576), (negUPt, -(125 / 576)),
     (vPt, -(125 / 576)), (negVPt, 125 / 576)]
  let pts_iE21 : List (Circle × ℝ) :=
    [(onePt, -(25 / 128)), (negOnePt, 25 / 128),
     (uPt, 125 / 768), (negUPt, -(125 / 768)),
     (vPt, 125 / 768), (negVPt, -(125 / 768))]
  have hx_E12 : Xsum pts_E12 = E12 := by
    ext i j
    simp only [pts_E12, Xsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [E12, Xmat, iPt, negIPt, uPt_coe, negUPt_coe, vPt_coe, negVPt_coe];
        ring_nf; try simp [Complex.I_sq]; try ring)
  have hx_iE12 : Xsum pts_iE12 = iE12 := by
    ext i j
    simp only [pts_iE12, Xsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [iE12, Xmat, onePt, negOnePt]; try ring)
  have hx_E21 : Xsum pts_E21 = E21 := by
    ext i j
    simp only [pts_E21, Xsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [E21, Xmat, iPt, negIPt, uPt_coe, negUPt_coe, vPt_coe, negVPt_coe];
        ring_nf; try simp [Complex.I_sq]; try ring)
  have hI3 : I ^ 3 = -I := by
    calc
      I ^ 3 = I ^ 2 * I := by ring
      _ = -1 * I := by rw [Complex.I_sq]
      _ = -I := by ring
  have hx_iE21 : Xsum pts_iE21 = iE21 := by
    ext i j
    simp only [pts_iE21, Xsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Matrix.add_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [iE21, Xmat, onePt, negOnePt, uPt_coe, negUPt_coe, vPt_coe, negVPt_coe];
        ring_nf; try simp [hI3]; try ring)
  have hup_re : ∀ t : ℝ, upperSL (t : ℂ) ∈ H := by
    intro t
    have hdet : (1 + (t : ℂ) • E12).det = 1 := by
      rw [mat_det_two]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      simp [E12]
    have hmem := tendsto_one_add_smul_of_sq_zero H hH_cl hH_sub pts_E12 E12 hE12_sq hx_E12 t hdet
    rw [show upperSL (t : ℂ) = ⟨1 + (t : ℂ) • E12, hdet⟩ from by
      ext i j
      change (upperSL (t : ℂ)).1 i j = (1 + (t : ℂ) • E12) i j
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [upperSL, upperMat, E12]]
    exact hmem
  have hup_im : ∀ t : ℝ, upperSL ((t : ℂ) * I) ∈ H := by
    intro t
    have hdet : (1 + (t : ℂ) • iE12).det = 1 := by
      rw [mat_det_two]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      simp [iE12]
    have hmem := tendsto_one_add_smul_of_sq_zero H hH_cl hH_sub pts_iE12 iE12 hiE12_sq hx_iE12 t hdet
    rw [show upperSL ((t : ℂ) * I) = ⟨1 + (t : ℂ) • iE12, hdet⟩ from by
      ext i j
      change (upperSL ((t : ℂ) * I)).1 i j = (1 + (t : ℂ) • iE12) i j
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [upperSL, upperMat, iE12]]
    exact hmem
  have hlo_re : ∀ t : ℝ, lowerSL (t : ℂ) ∈ H := by
    intro t
    have hdet : (1 + (t : ℂ) • E21).det = 1 := by
      rw [mat_det_two]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      simp [E21]
    have hmem := tendsto_one_add_smul_of_sq_zero H hH_cl hH_sub pts_E21 E21 hE21_sq hx_E21 t hdet
    rw [show lowerSL (t : ℂ) = ⟨1 + (t : ℂ) • E21, hdet⟩ from by
      ext i j
      change (lowerSL (t : ℂ)).1 i j = (1 + (t : ℂ) • E21) i j
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [lowerSL, lowerMat, E21]]
    exact hmem
  have hlo_im : ∀ t : ℝ, lowerSL ((t : ℂ) * I) ∈ H := by
    intro t
    have hdet : (1 + (t : ℂ) • iE21).det = 1 := by
      rw [mat_det_two]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      simp [iE21]
    have hmem := tendsto_one_add_smul_of_sq_zero H hH_cl hH_sub pts_iE21 iE21 hiE21_sq hx_iE21 t hdet
    rw [show lowerSL ((t : ℂ) * I) = ⟨1 + (t : ℂ) • iE21, hdet⟩ from by
      ext i j
      change (lowerSL ((t : ℂ) * I)).1 i j = (1 + (t : ℂ) • iE21) i j
      rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [lowerSL, lowerMat, iE21]]
    exact hmem
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [← Complex.re_add_im w, upperSL_add]
    exact H.mul_mem (hup_re w.re) (hup_im w.im)
  · rw [← Complex.re_add_im w, lowerSL_add]
    exact H.mul_mem (hlo_re w.re) (hlo_im w.im)

lemma sl2_eq_top_of_shears (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hup : ∀ w : ℂ, upperSL w ∈ H) (hlo : ∀ w : ℂ, lowerSL w ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let a := (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b := (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let c := (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let d := (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by
    have h : (M : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := M.2
    rw [mat_det_two] at h
    exact h
  have hnz : ∀ (M' : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 → M' ∈ H := by
    intro M' ha'
    let a' := (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    let b' := (M' : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    let c' := (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    let d' := (M' : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have ha'' : a' ≠ 0 := ha'
    have hdet' : a' * d' - b' * c' = 1 := by
      have h : (M' : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := M'.2
      rw [mat_det_two] at h
      exact h
    let W (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![0, x], ![-x⁻¹, 0]]
    let W0 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -1], ![1, 0]]
    let D0 : Matrix (Fin 2) (Fin 2) ℂ := ![![a', 0], ![0, a'⁻¹]]
    have hW1 : ∀ x : ℂ, x ≠ 0 → upperMat x * lowerMat (-x⁻¹) * upperMat x = W x := by
      intro x hx
      ext i j
      rw [mat_mul_entry, mat_mul_entry, mat_mul_entry]
      fin_cases i <;> fin_cases j <;> (simp [upperMat, lowerMat, W, hx]; try ring)
    have hW2 : upperMat (-1) * lowerMat 1 * upperMat (-1) = W0 := by
      ext i j
      rw [mat_mul_entry, mat_mul_entry, mat_mul_entry]
      fin_cases i <;> fin_cases j <;> (simp [upperMat, lowerMat, W0]; try ring)
    have hdiag : W a' * W0 = D0 := by
      ext i j
      rw [mat_mul_entry]
      fin_cases i <;> fin_cases j <;> simp [W, W0, D0]
    have hldu : lowerMat (c' / a') * D0 * upperMat (b' / a') =
        (M' : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [mat_mul_entry, mat_mul_entry, mat_mul_entry]
      fin_cases i <;> fin_cases j <;> simp [lowerMat, upperMat, D0]
      · simp [a']
      · field_simp [ha'']
        rfl
      · field_simp [ha'']
        rfl
      · change c' / a' * a' * (b' / a') + a'⁻¹ = d'
        field_simp [ha'']
        linear_combination -hdet'
    have sl_coe_mul (X Y : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        ((X * Y : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (X : Matrix (Fin 2) (Fin 2) ℂ) * (Y : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    have hdecomp : M' =
        lowerSL (c' / a') * (upperSL a' * lowerSL (-a'⁻¹) * upperSL a') *
          (upperSL (-1) * lowerSL 1 * upperSL (-1)) * upperSL (b' / a') := by
      ext i j
      have hm : ((lowerSL (c' / a') * (upperSL a' * lowerSL (-a'⁻¹) * upperSL a') *
          (upperSL (-1) * lowerSL 1 * upperSL (-1)) * upperSL (b' / a') :
          Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          lowerMat (c' / a') * (upperMat a' * lowerMat (-a'⁻¹) * upperMat a') *
            (upperMat (-1) * lowerMat 1 * upperMat (-1)) * upperMat (b' / a') := by
        simp only [sl_coe_mul]
        rfl
      have hm2 : lowerMat (c' / a') * (upperMat a' * lowerMat (-a'⁻¹) * upperMat a') *
          (upperMat (-1) * lowerMat 1 * upperMat (-1)) * upperMat (b' / a') =
          (M' : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hW1 a' ha'', hW2, Matrix.mul_assoc (lowerMat (c' / a')), hdiag]
        exact hldu
      exact congrArg (fun X => X i j) (hm.trans hm2).symm
    rw [hdecomp]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hlo _)
      (H.mul_mem (H.mul_mem (hup _) (hlo _)) (hup _)))
      (H.mul_mem (H.mul_mem (hup _) (hlo _)) (hup _))) (hup _)
  by_cases ha : a ≠ 0
  · exact hnz M ha
  · have ha0 : a = 0 := not_ne_iff.1 ha
    have hc0 : c ≠ 0 := by
      intro hc
      rw [ha0, hc] at hdet
      norm_num at hdet
    have hUM : (upperSL 1 * M : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ H := by
      refine hnz (upperSL 1 * M) ?_
      rw [sl_mul_val, mat_mul_entry]
      simp [upperSL, upperMat, show (M.1 0 0) = a from rfl, show (M.1 1 0) = c from rfl, ha0, hc0]
    have hM : M = upperSL (-1) * (upperSL 1 * M) := by
      rw [← mul_assoc, ← upperSL_add, neg_add_cancel]
      have h1 : upperSL 0 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [upperSL, upperMat]
      rw [h1, one_mul]
    rw [hM]
    exact H.mul_mem (hup (-1)) hUM

end OMA.P_mo_326727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326727.main) := by
  intro hmain
  have hres := hmain 2 (by norm_num) OMA.P_mo_326727.f OMA.P_mo_326727.f_laurent
  rcases hres with hgrowth | ⟨H, hH_ne, hH_cl, hH_sub⟩
  · exact OMA.P_mo_326727.not_exp_growth hgrowth
  · have ⟨hup, hlo⟩ := OMA.P_mo_326727.all_shears_mem H hH_cl hH_sub
    exact hH_ne (OMA.P_mo_326727.sl2_eq_top_of_shears H hup hlo)
