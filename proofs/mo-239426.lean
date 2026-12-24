import OMAStatements.S_mo_239426
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Mo239426Proof

open OMA.S_mo_239426
open MeasureTheory (IntegrableOn Integrable AEStronglyMeasurable Measure volume ae_restrict_mem)
open MeasureTheory (ae_restrict_of_ae ae_imp_of_ae_restrict ae_eq_set compl_mem_ae_iff)
open MeasureTheory (integrableOn_zero measure_mono_null measure_empty)
open Filter (Eventually Tendsto atTop eventually_of_mem eventuallyEq_iff_exists_mem inter_mem)
open Filter (tendsto_add_atTop_nat)
open intervalIntegral (integral_congr integral_ofReal integral_comp_mul_left)
open intervalIntegral (integral_comp_mul_sub integral_comp_sub_mul)
open intervalIntegral (integral_add_adjacent_intervals integral_nonneg integral_mono_on)
open intervalIntegral (norm_integral_le_of_norm_le_const norm_integral_le_of_norm_le)
open intervalIntegral (hasDerivAt_integral_of_dominated_loc_of_deriv_le)
open Set (Icc Ioo Ico Ioc Ioi Iio uIoc univ)
open Complex (I slitPlane)
open Real (pi sqrt)

private def g8 : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if i.1 / 2 = j.1 / 2 then
    if i.1 % 2 = j.1 % 2 then -2 else -1
  else if i.1 / 2 + 1 = j.1 / 2 then
    if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then 0 else 1
  else if j.1 / 2 + 1 = i.1 / 2 then
    if j.1 % 2 = 1 ∧ i.1 % 2 = 0 then 0 else 1
  else 0

private def g8Inv : Matrix (Fin 8) (Fin 8) ℤ := !![
  -2, 1, -2, 0, -1, -1, 0, -1;
  1, -2, 2, -2, 2, -1, 1, 0;
  -2, 2, -4, 2, -3, 0, -1, -1;
  0, -2, 2, -4, 3, -3, 2, -1;
  -1, 2, -3, 3, -4, 2, -2, 0;
  -1, -1, 0, -3, 2, -4, 2, -2;
  0, 1, -1, 2, -2, 2, -2, 1;
  -1, 0, -1, -1, 0, -2, 1, -2]

private def a8Mat : Matrix (Fin 8) (Fin 8) ℤ := !![
  12, -6, 8, 0, 6, 3, 4, 6;
  0, 12, -4, 6, -6, 3, -8, 0;
  0, 0, 12, -6, 12, 0, 12, 6;
  0, 0, 0, 12, -6, 9, -12, 6;
  0, 0, 0, 0, 12, -6, 16, 0;
  0, 0, 0, 0, 0, 12, -8, 12;
  0, 0, 0, 0, 0, 0, 12, -6;
  0, 0, 0, 0, 0, 0, 0, 12]

private def d8Vec : Fin 8 → ℤ := ![-288, -216, -192, -144, -144, -108, -96, -72]

private def w1Mat : Matrix (Fin 8) (Fin 2) ℤ :=
  !![0, 1; -1, -1; 1, 2; -2, -1; 2, 2; -2, 0; 2, 1; -1, 1]

private def w2Mat : Matrix (Fin 8) (Fin 2) ℤ :=
  !![1, -1; 1, 2; 0, -2; 2, 2; -1, -2; 2, 1; -1, -1; 1, 0]

private def h4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0; 1, 1, 0, 0]

private def h4Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, -1, 1; 1, -1, 0, 0; 0, 1, 0, 0]

private def r4Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, 0; 0, 1, 0, -1; 1, -1, 1, -1; 0, 1, 0, 1]

private def g20 : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  if i.1 / 2 = j.1 / 2 then
    if i.1 % 2 = j.1 % 2 then -2 else -1
  else if i.1 / 2 + 1 = j.1 / 2 then
    if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then 0 else 1
  else if j.1 / 2 + 1 = i.1 / 2 then
    if j.1 % 2 = 1 ∧ i.1 % 2 = 0 then 0 else 1
  else 0

private def p20 : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  if hi : i.1 < 8 then
    if i = j then 1
    else if hj : 8 ≤ j.1 ∧ j.1 < 10 then w1Mat ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
    else 0
  else if _ : i.1 < 12 then
    if i = j then 1 else 0
  else
    if i = j then 1
    else if hj : 10 ≤ j.1 ∧ j.1 < 12 then w2Mat ⟨i.1 - 12, by omega⟩ ⟨j.1 - 10, by omega⟩
    else 0

private def g20Block : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  if hi : i.1 < 8 then
    if hj : j.1 < 8 then g8 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
  else if _ : i.1 < 12 then
    if hj2 : 8 ≤ j.1 ∧ j.1 < 12 then h4 ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0
  else
    if _ : 12 ≤ j.1 then g8 ⟨i.1 - 12, by omega⟩ ⟨j.1 - 12, by omega⟩ else 0

private def g20BlockInv : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  if hi : i.1 < 8 then
    if hj : j.1 < 8 then g8Inv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
  else if _ : i.1 < 12 then
    if hj2 : 8 ≤ j.1 ∧ j.1 < 12 then h4Inv ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0
  else
    if _ : 12 ≤ j.1 then g8Inv ⟨i.1 - 12, by omega⟩ ⟨j.1 - 12, by omega⟩ else 0

private def k3Q : Matrix (Fin 22) (Fin 22) ℤ := fun i j =>
  if i.1 < 2 then
    if j.1 < 2 then
      if i.1 = 0 ∧ j.1 = 0 then 0
      else if i.1 = 1 ∧ j.1 = 1 then -2
      else 1
    else 0
  else if j.1 < 2 then 0
  else g20 ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩

private lemma g8_mul_inv : g8 * g8Inv = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, g8, g8Inv]

private lemma a8_quad : a8Mat.transpose * g8 * a8Mat = Matrix.diagonal d8Vec := by
  have hga : g8 * a8Mat = !![
    -24, 0, 0, 0, 0, 0, 0, 0;
    -12, -18, 0, 0, 0, 0, 0, 0;
    12, -6, -16, 0, 0, 0, 0, 0;
    12, 6, -8, -12, 0, 0, 0, 0;
    0, 0, 12, -6, -12, 0, 0, 0;
    0, 0, 12, 6, -6, -9, 0, 0;
    0, 0, 0, 0, 12, -6, -8, 0;
    0, 0, 0, 0, 12, 6, -4, -6] := by
    ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, g8, a8Mat]
  rw [Matrix.mul_assoc, hga]
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, a8Mat, d8Vec]

private lemma h4_mul_inv : h4 * h4Inv = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, h4, h4Inv]

private lemma r4_quad : r4Mat.transpose * h4 * r4Mat = Matrix.diagonal ![2, 2, -2, -2] := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, Matrix.mul_apply, r4Mat, h4]

private lemma g8_w1_cancel (i : Fin 8) (j : Fin 2) :
    (∑ m : Fin 8, g8 i m * w1Mat m j) + g20 ⟨i.1, by omega⟩ ⟨8 + j.1, by omega⟩ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, g8, w1Mat, g20]

private lemma g8_w2_cancel (i : Fin 8) (j : Fin 2) :
    (∑ m : Fin 8, g8 i m * w2Mat m j) + g20 ⟨12 + i.1, by omega⟩ ⟨10 + j.1, by omega⟩ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, g8, w2Mat, g20]

private lemma w1_mid_cancel (i j : Fin 2) :
    (∑ m : Fin 8, g20 ⟨8 + i.1, by omega⟩ ⟨m.1, by omega⟩ * w1Mat m j) +
      g20 ⟨8 + i.1, by omega⟩ ⟨8 + j.1, by omega⟩ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, w1Mat, g20]

private lemma w2_mid_cancel (i j : Fin 2) :
    (∑ m : Fin 8, g20 ⟨10 + i.1, by omega⟩ ⟨12 + m.1, by omega⟩ * w2Mat m j) +
      g20 ⟨10 + i.1, by omega⟩ ⟨10 + j.1, by omega⟩ = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight, w2Mat, g20]

private lemma sum_fin20_split (F : Fin 20 → ℤ) :
    (∑ m : Fin 20, F m) =
      (∑ m : Fin 8, F ⟨m.1, by omega⟩) + (∑ m : Fin 2, F ⟨8 + m.1, by omega⟩) +
      (∑ m : Fin 2, F ⟨10 + m.1, by omega⟩) + (∑ m : Fin 8, F ⟨12 + m.1, by omega⟩) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel

private lemma g20_isSymm : g20.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, g20]
  by_cases h1 : i.1 / 2 = j.1 / 2
  · simp [h1, eq_comm]
  · have h1' : j.1 / 2 ≠ i.1 / 2 := fun h => h1 h.symm
    by_cases h2 : i.1 / 2 + 1 = j.1 / 2
    · simp [h1, h1', h2, show j.1 / 2 + 1 ≠ i.1 / 2 by omega]
    · by_cases h3 : j.1 / 2 + 1 = i.1 / 2 <;> simp [h1, h1', h2, h3]

private lemma g20_mul_p20 (i j : Fin 20) :
    (g20 * p20) i j =
      if j.1 < 8 then g20 i j
      else if j.1 < 10 then (if 10 ≤ i.1 ∧ i.1 < 12 then g20 i j else 0)
      else if j.1 < 12 then (if 8 ≤ i.1 ∧ i.1 < 10 then g20 i j else 0)
      else g20 i j := by
  rw [Matrix.mul_apply, sum_fin20_split]
  by_cases hj : j.1 < 8
  · simp only [hj, ↓reduceIte]
    have s1 : ∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * p20 ⟨m.1, by omega⟩ j = g20 i j := by
      rw [Finset.sum_eq_single ⟨j.1, hj⟩]
      · simp [p20]
      · intro m _ hm
        simp [p20, show (⟨m.1, by omega⟩ : Fin 20) ≠ j by
          intro h; apply hm; ext; exact (congrArg Fin.val h : m.1 = j.1),
          show ¬(8 ≤ j.1 ∧ j.1 < 10) by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ m : Fin 2, g20 i ⟨8 + m.1, by omega⟩ * p20 ⟨8 + m.1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun m _ => by
        simp [p20, show ¬(8 + m.1 < 8) by omega, show 8 + m.1 < 12 by omega,
          show (⟨8 + m.1, by omega⟩ : Fin 20) ≠ j by
            intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
    have s3 : ∑ m : Fin 2, g20 i ⟨10 + m.1, by omega⟩ * p20 ⟨10 + m.1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun m _ => by
        simp [p20, show ¬(10 + m.1 < 8) by omega, show 10 + m.1 < 12 by omega,
          show (⟨10 + m.1, by omega⟩ : Fin 20) ≠ j by
            intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
    have s4 : ∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * p20 ⟨12 + m.1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun m _ => by
        simp [p20, show ¬(12 + m.1 < 8) by omega, show ¬(12 + m.1 < 12) by omega,
          show ¬(10 ≤ j.1 ∧ j.1 < 12) by omega,
          show (⟨12 + m.1, by omega⟩ : Fin 20) ≠ j by
            intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
    rw [s1, s2, s3, s4]; ring
  · by_cases hj2 : j.1 < 10
    · simp only [hj, hj2, ↓reduceIte]
      have s1 : ∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * p20 ⟨m.1, by omega⟩ j =
          ∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * w1Mat m ⟨j.1 - 8, by omega⟩ :=
        Finset.sum_congr rfl fun m _ => by
          simp [p20, show (⟨m.1, by omega⟩ : Fin 20) ≠ j by
            intro h; rw [Fin.ext_iff] at h; dsimp at h; omega,
            show 8 ≤ j.1 ∧ j.1 < 10 by omega]
      have s2 : ∑ m : Fin 2, g20 i ⟨8 + m.1, by omega⟩ * p20 ⟨8 + m.1, by omega⟩ j = g20 i j := by
        rw [Finset.sum_eq_single ⟨j.1 - 8, by omega⟩]
        · simp [p20, show ¬(8 + (j.1 - 8) < 8) by omega, show 8 + (j.1 - 8) < 12 by omega,
            show (⟨8 + (j.1 - 8), by omega⟩ : Fin 20) = j by ext; dsimp; omega]
        · intro m _ hm
          simp [p20, show ¬(8 + m.1 < 8) by omega, show 8 + m.1 < 12 by omega,
            show (⟨8 + m.1, by omega⟩ : Fin 20) ≠ j by
              intro h; apply hm; ext; rw [Fin.ext_iff] at h; dsimp at h ⊢; omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s3 : ∑ m : Fin 2, g20 i ⟨10 + m.1, by omega⟩ * p20 ⟨10 + m.1, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun m _ => by
          simp [p20, show ¬(10 + m.1 < 8) by omega, show 10 + m.1 < 12 by omega,
            show (⟨10 + m.1, by omega⟩ : Fin 20) ≠ j by
              intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
      have s4 : ∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * p20 ⟨12 + m.1, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun m _ => by
          simp [p20, show ¬(12 + m.1 < 8) by omega, show ¬(12 + m.1 < 12) by omega,
            show ¬(10 ≤ j.1 ∧ j.1 < 12) by omega,
            show (⟨12 + m.1, by omega⟩ : Fin 20) ≠ j by
              intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
      rw [s1, s2, s3, s4, add_zero, add_zero]
      have hje : j = ⟨8 + (j.1 - 8), by omega⟩ := by ext; dsimp; omega
      by_cases hi1 : i.1 < 8
      · simp only [show ¬(10 ≤ i.1 ∧ i.1 < 12) by omega, ↓reduceIte]
        rw [show g20 i j = g20 ⟨i.1, by omega⟩ ⟨8 + (j.1 - 8), by omega⟩ from congrArg (g20 i) hje]
        have hg : ∀ m : Fin 8, g20 i ⟨m.1, by omega⟩ = g8 ⟨i.1, hi1⟩ m := fun _ => rfl
        simp_rw [hg]; exact g8_w1_cancel ⟨i.1, hi1⟩ ⟨j.1 - 8, by omega⟩
      · by_cases hi2 : i.1 < 10
        · simp only [show ¬(10 ≤ i.1 ∧ i.1 < 12) by omega, ↓reduceIte]
          have hsub : (∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * w1Mat m ⟨j.1 - 8, by omega⟩) + g20 i j =
            (∑ m : Fin 8, g20 ⟨8 + (i.1 - 8), by omega⟩ ⟨m.1, by omega⟩ * w1Mat m ⟨j.1 - 8, by
              omega⟩) +
            g20 ⟨8 + (i.1 - 8), by omega⟩ ⟨8 + (j.1 - 8), by omega⟩ := by
            have hie : i = ⟨8 + (i.1 - 8), by omega⟩ := by ext; dsimp; omega
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => by rw [← hie]) (by rw [← hie,
              ← hje])
          rw [hsub]
          exact w1_mid_cancel ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩
        · rw [Finset.sum_eq_zero fun m _ => by
            simp [g20, show i.1 / 2 ≠ m.1 / 2 by omega, show i.1 / 2 + 1 ≠ m.1 / 2 by omega,
              show m.1 / 2 + 1 ≠ i.1 / 2 by omega], zero_add]
          by_cases hi3 : i.1 < 12
          · simp [show 10 ≤ i.1 ∧ i.1 < 12 by omega]
          · simp [show ¬(10 ≤ i.1 ∧ i.1 < 12) by omega, g20, show i.1 / 2 ≠ j.1 / 2 by omega,
              show i.1 / 2 + 1 ≠ j.1 / 2 by omega, show j.1 / 2 + 1 ≠ i.1 / 2 by omega]
    · by_cases hj3 : j.1 < 12
      · simp only [hj, hj2, hj3, ↓reduceIte]
        have s1 : ∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * p20 ⟨m.1, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            simp [p20, show (⟨m.1, by omega⟩ : Fin 20) ≠ j by
              intro h; rw [Fin.ext_iff] at h; dsimp at h; omega,
              show ¬(8 ≤ j.1 ∧ j.1 < 10) by omega]
        have s2 : ∑ m : Fin 2, g20 i ⟨8 + m.1, by omega⟩ * p20 ⟨8 + m.1, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            simp [p20, show ¬(8 + m.1 < 8) by omega, show 8 + m.1 < 12 by omega,
              show (⟨8 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
        have s3 : ∑ m : Fin 2, g20 i ⟨10 + m.1, by omega⟩ * p20 ⟨10 + m.1, by omega⟩ j = g20 i j :=
          by
          rw [Finset.sum_eq_single ⟨j.1 - 10, by omega⟩]
          · simp [p20, show ¬(10 + (j.1 - 10) < 8) by omega, show 10 + (j.1 - 10) < 12 by omega,
              show (⟨10 + (j.1 - 10), by omega⟩ : Fin 20) = j by ext; dsimp; omega]
          · intro m _ hm
            simp [p20, show ¬(10 + m.1 < 8) by omega, show 10 + m.1 < 12 by omega,
              show (⟨10 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; apply hm; ext; rw [Fin.ext_iff] at h; dsimp at h ⊢; omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        have s4 : ∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * p20 ⟨12 + m.1, by omega⟩ j =
            ∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * w2Mat m ⟨j.1 - 10, by omega⟩ :=
          Finset.sum_congr rfl fun m _ => by
            simp [p20, show ¬(12 + m.1 < 8) by omega, show ¬(12 + m.1 < 12) by omega,
              show 10 ≤ j.1 ∧ j.1 < 12 by omega,
              show (⟨12 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
        rw [s1, s2, s3, s4, add_zero, zero_add, add_comm (g20 i j)]
        have hje : j = ⟨10 + (j.1 - 10), by omega⟩ := by ext; dsimp; omega
        by_cases hi1 : 12 ≤ i.1
        · simp only [show ¬(8 ≤ i.1 ∧ i.1 < 10) by omega, ↓reduceIte]
          have hie : i = ⟨12 + (i.1 - 12), by omega⟩ := by ext; dsimp; omega
          rw [show (∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * w2Mat m ⟨j.1 - 10, by
            omega⟩) + g20 i j =
            (∑ m : Fin 8, g20 ⟨12 + (i.1 - 12), by omega⟩ ⟨12 + m.1, by omega⟩ * w2Mat m ⟨j.1 - 10,
              by omega⟩) +
            g20 ⟨12 + (i.1 - 12), by omega⟩ ⟨10 + (j.1 - 10), by omega⟩ from
            congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => by rw [← hie]) (by rw [← hie,
              ← hje])]
          have hg : ∀ m : Fin 8, g20 ⟨12 + (i.1 - 12), by omega⟩ ⟨12 + m.1, by omega⟩ =
              g8 ⟨i.1 - 12, by omega⟩ m := fun m => by
            simp only [g20, g8, show (12 + (i.1 - 12)) / 2 = 6 + (i.1 - 12) / 2 by omega,
              show (12 + m.1) / 2 = 6 + m.1 / 2 by omega,
              show (12 + (i.1 - 12)) % 2 = (i.1 - 12) % 2 by omega,
              show (12 + m.1) % 2 = m.1 % 2 by omega]
            by_cases hq : 6 + (i.1 - 12) / 2 = 6 + m.1 / 2
            · simp [show (i.1 - 12) / 2 = m.1 / 2 by omega]
            · have hq' : (i.1 - 12) / 2 ≠ m.1 / 2 := by omega
              have e1 : (6 + (i.1 - 12) / 2 + 1 = 6 + m.1 / 2) = ((i.1 - 12) / 2 + 1 = m.1 / 2) :=
                propext (by omega)
              have e2 : (6 + m.1 / 2 + 1 = 6 + (i.1 - 12) / 2) = (m.1 / 2 + 1 = (i.1 - 12) / 2) :=
                propext (by omega)
              simp only [hq, hq', e1, e2]
          simp_rw [hg]; exact g8_w2_cancel ⟨i.1 - 12, by omega⟩ ⟨j.1 - 10, by omega⟩
        · by_cases hi2 : 10 ≤ i.1
          · simp only [show ¬(8 ≤ i.1 ∧ i.1 < 10) by omega, ↓reduceIte]
            have hie : i = ⟨10 + (i.1 - 10), by omega⟩ := by ext; dsimp; omega
            rw [show (∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * w2Mat m ⟨j.1 - 10, by
              omega⟩) + g20 i j =
              (∑ m : Fin 8, g20 ⟨10 + (i.1 - 10), by omega⟩ ⟨12 + m.1, by
                omega⟩ * w2Mat m ⟨j.1 - 10, by omega⟩) +
              g20 ⟨10 + (i.1 - 10), by omega⟩ ⟨10 + (j.1 - 10), by omega⟩ from
              congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => by rw [← hie]) (by rw [← hie,
                ← hje])]
            exact w2_mid_cancel ⟨i.1 - 10, by omega⟩ ⟨j.1 - 10, by omega⟩
          · rw [Finset.sum_eq_zero fun m _ => by
              simp [g20, show i.1 / 2 ≠ (12 + m.1) / 2 by omega,
                show i.1 / 2 + 1 ≠ (12 + m.1) / 2 by omega,
                show (12 + m.1) / 2 + 1 ≠ i.1 / 2 by omega], zero_add]
            by_cases hi3 : 8 ≤ i.1
            · simp [show 8 ≤ i.1 ∧ i.1 < 10 by omega]
            · simp [show ¬(8 ≤ i.1 ∧ i.1 < 10) by omega, g20, show i.1 / 2 ≠ j.1 / 2 by omega,
                show i.1 / 2 + 1 ≠ j.1 / 2 by omega, show j.1 / 2 + 1 ≠ i.1 / 2 by omega]
      · simp only [hj, hj2, hj3, ↓reduceIte]
        have s1 : ∑ m : Fin 8, g20 i ⟨m.1, by omega⟩ * p20 ⟨m.1, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            simp [p20, show (⟨m.1, by omega⟩ : Fin 20) ≠ j by
              intro h; rw [Fin.ext_iff] at h; dsimp at h; omega,
              show ¬(8 ≤ j.1 ∧ j.1 < 10) by omega]
        have s2 : ∑ m : Fin 2, g20 i ⟨8 + m.1, by omega⟩ * p20 ⟨8 + m.1, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            simp [p20, show ¬(8 + m.1 < 8) by omega, show 8 + m.1 < 12 by omega,
              show (⟨8 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
        have s3 : ∑ m : Fin 2, g20 i ⟨10 + m.1, by omega⟩ * p20 ⟨10 + m.1, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun m _ => by
            simp [p20, show ¬(10 + m.1 < 8) by omega, show 10 + m.1 < 12 by omega,
              show (⟨10 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; rw [Fin.ext_iff] at h; dsimp at h; omega]
        have s4 : ∑ m : Fin 8, g20 i ⟨12 + m.1, by omega⟩ * p20 ⟨12 + m.1, by omega⟩ j = g20 i j :=
          by
          rw [Finset.sum_eq_single ⟨j.1 - 12, by omega⟩]
          · simp [p20, show ¬(12 + (j.1 - 12) < 8) by omega, show ¬(12 + (j.1 - 12) < 12) by omega,
              show (⟨12 + (j.1 - 12), by omega⟩ : Fin 20) = j by ext; dsimp; omega]
          · intro m _ hm
            simp [p20, show ¬(12 + m.1 < 8) by omega, show ¬(12 + m.1 < 12) by omega,
              show ¬(10 ≤ j.1 ∧ j.1 < 12) by omega,
              show (⟨12 + m.1, by omega⟩ : Fin 20) ≠ j by
                intro h; apply hm; ext; rw [Fin.ext_iff] at h; dsimp at h ⊢; omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [s1, s2, s3, s4]; ring

private lemma p20_quad : p20.transpose * g20 * p20 = g20Block := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hj : j.1 < 8
  · have hsym : (∑ m : Fin 20, p20.transpose i m * (g20 * p20) m j) = (g20 * p20) j i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.transpose_apply, g20_mul_p20, if_pos hj, mul_comm,
        show g20 m j = g20 j m from congr_fun (congr_fun g20_isSymm j) m]
    rw [hsym, g20_mul_p20]
    by_cases hi : i.1 < 8
    · simp only [g20Block, hi, hj, ↓reduceIte, ↓reduceDIte]
      exact congr_fun (congr_fun g20_isSymm i) j
    · by_cases hi2 : i.1 < 10
      · simp [g20Block, hi, hi2, show i.1 < 12 by omega, show ¬(10 ≤ j.1 ∧ j.1 < 12) by omega,
          show ¬(8 ≤ j.1 ∧ j.1 < 12) by omega]
      · by_cases hi3 : i.1 < 12
        · simp [g20Block, hi, hi2, hi3, show ¬(8 ≤ j.1 ∧ j.1 < 10) by omega,
            show ¬(8 ≤ j.1 ∧ j.1 < 12) by omega]
        · simp [g20Block, hi, hi2, hi3, show ¬(12 ≤ j.1) by omega, g20,
            show j.1 / 2 ≠ i.1 / 2 by omega, show j.1 / 2 + 1 ≠ i.1 / 2 by omega,
            show i.1 / 2 + 1 ≠ j.1 / 2 by omega]
  · by_cases hj2 : j.1 < 10
    · simp only [Matrix.transpose_apply, g20_mul_p20, hj, hj2, ↓reduceIte]
      have hsum : (∑ m : Fin 20, p20 m i * (if 10 ≤ m.1 ∧ m.1 < 12 then g20 m j else 0)) =
          p20 10 i * g20 10 j + p20 11 i * g20 11 j := by
        rw [sum_fin20_split]
        have z1 : ∑ m : Fin 8, p20 ⟨m.1, by omega⟩ i *
            (if 10 ≤ m.1 ∧ m.1 < 12 then g20 ⟨m.1, by omega⟩ j else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [show ¬(10 ≤ m.1 ∧ m.1 < 12) by omega]
        have z2 : ∑ m : Fin 2, p20 ⟨8 + m.1, by omega⟩ i *
            (if 10 ≤ 8 + m.1 ∧ 8 + m.1 < 12 then g20 ⟨8 + m.1, by omega⟩ j else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [show ¬(10 ≤ 8 + m.1 ∧ 8 + m.1 < 12) by omega]
        have z4 : ∑ m : Fin 8, p20 ⟨12 + m.1, by omega⟩ i *
            (if 10 ≤ 12 + m.1 ∧ 12 + m.1 < 12 then g20 ⟨12 + m.1, by omega⟩ j else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp
        rw [z1, z2, z4]; simp [Fin.sum_univ_two]
      rw [hsum]
      have hj8 : 8 ≤ j.1 ∧ j.1 < 12 := by omega
      have hja : j = 8 ∨ j = 9 := by
        rcases (show j.1 = 8 ∨ j.1 = 9 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      by_cases hi1 : i.1 < 8
      · have n10 : (10 : Fin 20) ≠ i := by intro h; rw [← h] at hi1; omega
        have n11 : (11 : Fin 20) ≠ i := by intro h; rw [← h] at hi1; omega
        simp [p20, g20Block, hi1, hj, n10, n11]
      · by_cases hi2 : i.1 < 12
        · simp only [g20Block, hi1, hi2, hj8, ↓reduceDIte]
          have hia : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
            rcases (show i.1 = 8 ∨ i.1 = 9 ∨ i.1 = 10 ∨ i.1 = 11 by omega) with h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          rcases hia with rfl | rfl | rfl | rfl <;> rcases hja with rfl | rfl <;>
            simp [p20, g20, h4]
        · have n10 : (10 : Fin 20) ≠ i := by intro h; rw [← h] at hi2; omega
          have n11 : (11 : Fin 20) ≠ i := by intro h; rw [← h] at hi2; omega
          simp [p20, g20Block, hi1, hi2, show ¬(12 ≤ j.1) by omega, n10, n11]
    · by_cases hj3 : j.1 < 12
      · simp only [Matrix.transpose_apply, g20_mul_p20, hj, hj2, hj3, ↓reduceIte]
        have hsum : (∑ m : Fin 20, p20 m i * (if 8 ≤ m.1 ∧ m.1 < 10 then g20 m j else 0)) =
            p20 8 i * g20 8 j + p20 9 i * g20 9 j := by
          rw [sum_fin20_split]
          have z1 : ∑ m : Fin 8, p20 ⟨m.1, by omega⟩ i *
              (if 8 ≤ m.1 ∧ m.1 < 10 then g20 ⟨m.1, by omega⟩ j else 0) = 0 :=
            Finset.sum_eq_zero fun m _ => by simp [show ¬(8 ≤ m.1 ∧ m.1 < 10) by omega]
          have z3 : ∑ m : Fin 2, p20 ⟨10 + m.1, by omega⟩ i *
              (if 8 ≤ 10 + m.1 ∧ 10 + m.1 < 10 then g20 ⟨10 + m.1, by omega⟩ j else 0) = 0 :=
            Finset.sum_eq_zero fun m _ => by simp
          have z4 : ∑ m : Fin 8, p20 ⟨12 + m.1, by omega⟩ i *
              (if 8 ≤ 12 + m.1 ∧ 12 + m.1 < 10 then g20 ⟨12 + m.1, by omega⟩ j else 0) = 0 :=
            Finset.sum_eq_zero fun m _ => by simp [show ¬(12 + m.1 < 10) by omega]
          rw [z1, z3, z4, Fin.sum_univ_two]; simp
        rw [hsum]
        have hj8 : 8 ≤ j.1 ∧ j.1 < 12 := by omega
        have hja : j = 10 ∨ j = 11 := by
          rcases (show j.1 = 10 ∨ j.1 = 11 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        by_cases hi1 : i.1 < 8
        · have n8 : (8 : Fin 20) ≠ i := by intro h; rw [← h] at hi1; omega
          have n9 : (9 : Fin 20) ≠ i := by intro h; rw [← h] at hi1; omega
          simp [p20, g20Block, hi1, hj, n8, n9]
        · by_cases hi2 : i.1 < 12
          · simp only [g20Block, hi1, hi2, hj8, ↓reduceDIte]
            have hia : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
              rcases (show i.1 = 8 ∨ i.1 = 9 ∨ i.1 = 10 ∨ i.1 = 11 by omega) with h | h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
              · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
            rcases hia with rfl | rfl | rfl | rfl <;> rcases hja with rfl | rfl <;>
              simp [p20, g20, h4]
          · have n8 : (8 : Fin 20) ≠ i := by intro h; rw [← h] at hi2; omega
            have n9 : (9 : Fin 20) ≠ i := by intro h; rw [← h] at hi2; omega
            simp [p20, g20Block, hi1, hi2, show ¬(12 ≤ j.1) by omega, n8, n9]
      · have hsym : (∑ m : Fin 20, p20.transpose i m * (g20 * p20) m j) = (g20 * p20) j i := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.transpose_apply, g20_mul_p20, if_neg hj, if_neg hj2, if_neg hj3, mul_comm,
            show g20 m j = g20 j m from congr_fun (congr_fun g20_isSymm j) m]
        rw [hsym, g20_mul_p20]
        by_cases hi1 : i.1 < 8
        · simp [g20Block, hi1, hj, g20, show j.1 / 2 ≠ i.1 / 2 by omega,
            show j.1 / 2 + 1 ≠ i.1 / 2 by omega, show i.1 / 2 + 1 ≠ j.1 / 2 by omega]
        · by_cases hi2 : i.1 < 10
          · simp [g20Block, hi1, hi2, show i.1 < 12 by omega,
              show ¬(10 ≤ j.1 ∧ j.1 < 12) by omega, show ¬(8 ≤ j.1 ∧ j.1 < 12) by omega]
          · by_cases hi3 : i.1 < 12
            · simp [g20Block, hi1, hi2, hi3, show ¬(8 ≤ j.1 ∧ j.1 < 10) by omega,
                show ¬(8 ≤ j.1 ∧ j.1 < 12) by omega]
            · simp only [g20Block, hi1, hi2, hi3, show 12 ≤ j.1 by omega, ↓reduceDIte, g20, g8]
              have d1 : j.1 / 2 = 6 + (j.1 - 12) / 2 := by omega
              have d2 : i.1 / 2 = 6 + (i.1 - 12) / 2 := by omega
              have m1 : j.1 % 2 = (j.1 - 12) % 2 := by omega
              have m2 : i.1 % 2 = (i.1 - 12) % 2 := by omega
              rw [d1, d2, m1, m2]
              have e0 : (6 + (j.1 - 12) / 2 = 6 + (i.1 - 12) / 2) ↔
                  ((i.1 - 12) / 2 = (j.1 - 12) / 2) := by omega
              have e1 : (6 + (j.1 - 12) / 2 + 1 = 6 + (i.1 - 12) / 2) ↔
                  ((j.1 - 12) / 2 + 1 = (i.1 - 12) / 2) := by omega
              have e2 : (6 + (i.1 - 12) / 2 + 1 = 6 + (j.1 - 12) / 2) ↔
                  ((i.1 - 12) / 2 + 1 = (j.1 - 12) / 2) := by omega
              have em : ((j.1 - 12) % 2 = (i.1 - 12) % 2) ↔
                  ((i.1 - 12) % 2 = (j.1 - 12) % 2) := eq_comm
              simp only [e0, e1, e2, em]
              by_cases hq : (i.1 - 12) / 2 = (j.1 - 12) / 2
              · simp [hq]
              · by_cases hr : (i.1 - 12) / 2 + 1 = (j.1 - 12) / 2
                · simp [hq, hr, show (j.1 - 12) / 2 + 1 ≠ (i.1 - 12) / 2 by omega]
                · by_cases hr' : (j.1 - 12) / 2 + 1 = (i.1 - 12) / 2 <;> simp [hq, hr, hr']

private def e20Split : Fin 20 ≃ (Fin 8 ⊕ Fin 4) ⊕ Fin 8 where
  toFun i :=
    if h1 : i.1 < 8 then Sum.inl (Sum.inl ⟨i.1, h1⟩)
    else if h2 : i.1 < 12 then Sum.inl (Sum.inr ⟨i.1 - 8, by omega⟩)
    else Sum.inr ⟨i.1 - 12, by omega⟩
  invFun := Sum.elim
    (Sum.elim (fun a => ⟨a.1, by omega⟩) (fun b => ⟨b.1 + 8, by omega⟩))
    (fun c => ⟨c.1 + 12, by omega⟩)
  left_inv i := by
    by_cases h1 : i.1 < 8
    · simp [h1]
    · by_cases h2 : i.1 < 12 <;> (ext; simp [h1, h2]; omega)
  right_inv s := by
    rcases s with (a | b) | c
    · simp [a.2]
    · simp [show ¬(b.1 + 8 < 8) by omega, show b.1 + 8 < 12 by omega]
    · simp [show ¬(c.1 + 12 < 8) by omega, show ¬(c.1 + 12 < 12) by omega]

private lemma reindex_g20Block :
    Matrix.reindex e20Split e20Split g20Block =
      Matrix.fromBlocks (Matrix.fromBlocks g8 0 0 h4) 0 0 g8 := by
  ext ((a | a) | a) ((b | b) | b) <;>
    simp [e20Split, g20Block, a.2, b.2,
      show ∀ x : Fin 4, ¬(x.1 + 8 < 8) by omega,
      show ∀ x : Fin 4, x.1 + 8 < 12 by omega,
      show ∀ x : Fin 4, 8 ≤ x.1 + 8 by omega,
      show ∀ x : Fin 4, ¬(12 ≤ x.1 + 8) by omega,
      show ∀ x : Fin 8, ¬(8 ≤ x.1 ∧ x.1 < 12) by omega,
      show ∀ x : Fin 8, ¬(12 ≤ x.1) by omega,
      show ∀ x : Fin 8, ¬(x.1 + 12 < 8) by omega,
      show ∀ x : Fin 8, ¬(x.1 + 12 < 12) by omega,
      show ∀ x : Fin 8, 12 ≤ x.1 + 12 by omega]

private lemma g20_det_isUnit : IsUnit g20.det := by
  have hg8 : IsUnit g8.det := isUnit_iff_exists_inv.mpr ⟨g8Inv.det, by
    rw [← Matrix.det_mul, g8_mul_inv, Matrix.det_one]⟩
  have hh4 : IsUnit h4.det := isUnit_iff_exists_inv.mpr ⟨h4Inv.det, by
    rw [← Matrix.det_mul, h4_mul_inv, Matrix.det_one]⟩
  have hblk : IsUnit g20Block.det := by
    have hd := congrArg Matrix.det reindex_g20Block
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁] at hd
    rw [hd]; exact (hg8.mul hh4).mul hg8
  rcases hblk with ⟨u, hu⟩
  have hp := congrArg Matrix.det p20_quad
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hu] at hp
  refine isUnit_iff_exists_inv.mpr ⟨p20.det * p20.det * (u⁻¹ : ℤˣ), ?_⟩
  calc g20.det * (p20.det * p20.det * (u⁻¹ : ℤˣ))
      = (p20.det * g20.det * p20.det) * (u⁻¹ : ℤˣ) := by ring
    _ = (u : ℤ) * (u⁻¹ : ℤˣ) := by rw [hp]
    _ = 1 := Units.mul_inv u

private lemma k3Q_isSymm : k3Q.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, k3Q]
  by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
  · simp only [hi, hj, ↓reduceIte]; omega
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]
    exact congr_fun (congr_fun g20_isSymm ⟨i.1 - 2, by omega⟩) ⟨j.1 - 2, by omega⟩

private def e22Split : Fin 22 ≃ Fin 2 ⊕ Fin 20 where
  toFun i := if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
  invFun := Sum.elim (fun a => ⟨a.1, by omega⟩) (fun b => ⟨b.1 + 2, by omega⟩)
  left_inv i := by by_cases h : i.1 < 2 <;> (ext; simp [h]; try omega)
  right_inv s := by
    rcases s with a | b
    · simp [a.2]
    · simp [show ¬(b.1 + 2 < 2) by omega]

private lemma k3Q_isK3LatticeForm : IsK3LatticeForm k3Q := by
  let uQ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -2]
  have hblk22 : Matrix.reindex e22Split e22Split k3Q = Matrix.fromBlocks uQ 0 0 g20 := by
    ext (a | a) (b | b)
    · fin_cases a <;> fin_cases b <;> simp [e22Split, k3Q, uQ]
    · simp [e22Split, k3Q, a.2, show ¬(b.1 + 2 < 2) by omega]
    · simp [e22Split, k3Q, b.2, show ¬(a.1 + 2 < 2) by omega]
    · simp [e22Split, k3Q, show ¬(a.1 + 2 < 2) by omega, show ¬(b.1 + 2 < 2) by omega]
  have heven : ∀ i : Fin 22, Even (k3Q i i) := fun i => by
    simp only [k3Q]
    by_cases hi : i.1 < 2
    · rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h <;> simp [h]
    · simp only [hi, ↓reduceIte, g20]; exact ⟨-1, by norm_num⟩
  have hunit : IsUnit k3Q.det := by
    have hd := congrArg Matrix.det hblk22
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at hd
    rw [hd, show uQ.det = -1 by simp [uQ, Matrix.det_fin_two]]
    exact (isUnit_iff_exists_inv.mpr ⟨-1, by norm_num⟩).mul g20_det_isUnit
  refine ⟨k3Q_isSymm, heven, hunit, ?_⟩
  let a8R : Matrix (Fin 8) (Fin 8) ℝ := a8Mat.map (Int.cast : ℤ → ℝ)
  let r4R : Matrix (Fin 4) (Fin 4) ℝ := r4Mat.map (Int.cast : ℤ → ℝ)
  let d8R : Fin 8 → ℝ := fun i => (d8Vec i : ℝ)
  let d4R : Fin 4 → ℝ := ![2, 2, -2, -2]
  have ha8R : a8R.transpose * g8.map (Int.cast : ℤ → ℝ) * a8R = Matrix.diagonal d8R := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congr_fun (congr_fun a8_quad i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Int.cast_sum, Int.cast_mul, a8R, d8R] at h ⊢
    rw [h]; split_ifs <;> simp
  have hr4R : r4R.transpose * h4.map (Int.cast : ℤ → ℝ) * r4R = Matrix.diagonal d4R := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congr_fun (congr_fun r4_quad i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Int.cast_sum, Int.cast_mul, r4R, d4R] at h ⊢
    rw [h]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp
    · simp [hij]
  let C20 : Matrix (Fin 20) (Fin 20) ℝ :=
    p20.map (Int.cast : ℤ → ℝ) *
      (Matrix.reindex e20Split.symm e20Split.symm
        (Matrix.fromBlocks (Matrix.fromBlocks a8R 0 0 r4R) 0 0 a8R))
  let d20 : Fin 20 → ℝ :=
    Sum.elim (Sum.elim d8R d4R) d8R ∘ e20Split
  have hC20 : C20.transpose * g20.map (Int.cast : ℤ → ℝ) * C20 = Matrix.diagonal d20 := by
    have hpR : (p20.map (Int.cast : ℤ → ℝ)).transpose * g20.map (Int.cast : ℤ → ℝ) *
        p20.map (Int.cast : ℤ → ℝ) = g20Block.map (Int.cast : ℤ → ℝ) := by
      ext i j
      have h := congrArg (Int.cast : ℤ → ℝ) (congr_fun (congr_fun p20_quad i) j)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Int.cast_sum, Int.cast_mul] using h
    have hblkR : g20Block.map (Int.cast : ℤ → ℝ) =
        Matrix.reindex e20Split.symm e20Split.symm
          (Matrix.fromBlocks
            (Matrix.fromBlocks (g8.map (Int.cast : ℤ → ℝ)) 0 0 (h4.map (Int.cast : ℤ → ℝ)))
            0 0 (g8.map (Int.cast : ℤ → ℝ))) := by
      ext i j
      have h := congrArg (Int.cast : ℤ → ℝ)
        (congr_fun (congr_fun reindex_g20Block (e20Split i)) (e20Split j))
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
      rw [Matrix.map_apply, h, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rcases e20Split i with (a | a) | a <;> rcases e20Split j with (b | b) | b <;>
      (dsimp [Matrix.diagonal]; try simp)
    simp only [C20, Matrix.transpose_mul]
    rw [show (Matrix.reindex e20Split.symm e20Split.symm
          (Matrix.fromBlocks (Matrix.fromBlocks a8R 0 0 r4R) 0 0 a8R)).transpose *
          (p20.map (Int.cast : ℤ → ℝ)).transpose * g20.map (Int.cast : ℤ → ℝ) *
          (p20.map (Int.cast : ℤ → ℝ) *
            Matrix.reindex e20Split.symm e20Split.symm
              (Matrix.fromBlocks (Matrix.fromBlocks a8R 0 0 r4R) 0 0 a8R)) =
        (Matrix.reindex e20Split.symm e20Split.symm
          (Matrix.fromBlocks (Matrix.fromBlocks a8R 0 0 r4R) 0 0 a8R)).transpose *
          ((p20.map (Int.cast : ℤ → ℝ)).transpose * g20.map (Int.cast : ℤ → ℝ) *
            p20.map (Int.cast : ℤ → ℝ)) *
          Matrix.reindex e20Split.symm e20Split.symm
            (Matrix.fromBlocks (Matrix.fromBlocks a8R 0 0 r4R) 0 0 a8R) by
          simp only [Matrix.mul_assoc]]
    rw [hpR, hblkR, Matrix.transpose_reindex]
    simp only [Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      ha8R, hr4R]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, d20, Function.comp_apply]
    have heq : (i = j) ↔ (e20Split i = e20Split j) := e20Split.injective.eq_iff.symm
    simp only [heq]
    rcases e20Split i with (a | a) | a <;> rcases e20Split j with (b | b) | b <;>
      (dsimp [Matrix.diagonal]; try simp)
  let u2R : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 1]
  let d2R : Fin 2 → ℝ := ![2, -2]
  have hu2R : u2R.transpose * uQ.map (Int.cast : ℤ → ℝ) * u2R = Matrix.diagonal d2R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, u2R, uQ, d2R]
  let A22 : Matrix (Fin 22) (Fin 22) ℝ :=
    Matrix.reindex e22Split.symm e22Split.symm (Matrix.fromBlocks u2R 0 0 C20)
  let d22 : Fin 22 → ℝ := Sum.elim d2R d20 ∘ e22Split
  have hquad : A22.transpose * k3Q.map (Int.cast : ℤ → ℝ) * A22 = Matrix.diagonal d22 := by
    have hkR : k3Q.map (Int.cast : ℤ → ℝ) =
        Matrix.reindex e22Split.symm e22Split.symm
          (Matrix.fromBlocks (uQ.map (Int.cast : ℤ → ℝ)) 0 0 (g20.map (Int.cast : ℤ → ℝ))) := by
      ext i j
      have h := congrArg (Int.cast : ℤ → ℝ)
        (congr_fun (congr_fun hblk22 (e22Split i)) (e22Split j))
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
      rw [Matrix.map_apply, h, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rcases e22Split i with a | a <;> rcases e22Split j with b | b <;>
      (dsimp [Matrix.diagonal]; try simp)
    rw [show A22 = Matrix.reindex e22Split.symm e22Split.symm (Matrix.fromBlocks u2R 0 0 C20)
      from rfl, hkR, Matrix.transpose_reindex]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hu2R, hC20]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, d22, Function.comp_apply]
    have heq : (i = j) ↔ (e22Split i = e22Split j) := e22Split.injective.eq_iff.symm
    simp only [heq]
    rcases e22Split i with a | a <;> rcases e22Split j with b | b <;>
      (dsimp [Matrix.diagonal]; try simp)
  have hd_pos : Finset.univ.filter (fun i : Fin 22 => 0 < d22 i) = {0, 10, 11} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> simp [d22, d2R, d20, d8R, d4R, d8Vec, e22Split, e20Split, Fin.ext_iff]
  have hd_neg : Finset.univ.filter (fun i : Fin 22 => d22 i < 0) =
      ((Finset.univ.erase 0).erase 10).erase 11 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    fin_cases i <;> simp [d22, d2R, d20, d8R, d4R, d8Vec, e22Split, e20Split, Fin.ext_iff]
  have hd_ne : ∀ i : Fin 22, d22 i ≠ 0 := fun i => by
    by_cases h : i ∈ ({0, 10, 11} : Finset (Fin 22))
    · rw [← hd_pos, Finset.mem_filter] at h; exact ne_of_gt h.2
    · have hm : i ∈ ((Finset.univ.erase 0).erase 10).erase 11 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        simp [h]
      rw [← hd_neg, Finset.mem_filter] at hm; exact ne_of_lt hm.2
  have hAdet : IsUnit A22.det := by
    have hdet := congrArg Matrix.det hquad
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
    have hp : (∏ i : Fin 22, d22 i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
    exact Ne.isUnit fun h0 => hp (by rw [← hdet, h0]; ring)
  refine ⟨A22, d22, hAdet, hquad, ?_, ?_⟩
  · rw [hd_pos]; simp [Fin.ext_iff]
  · rw [hd_neg]; simp [Fin.ext_iff]

private def fVec : Fin 22 → ℤ := Pi.single 0 1
private def sVec : Fin 22 → ℤ := Pi.single 1 1
private def tVec (k : Fin 20) : Fin 22 → ℤ := Pi.single ⟨k.1 + 2, by omega⟩ 1

private lemma fVec_primitiveIsotropic : IsPrimitiveIsotropic k3Q fVec := by
  refine ⟨fun h => by simpa [fVec] using congr_fun h 0, fun k w h => ?_, ?_⟩
  · have h0 := congr_fun h 0
    simp only [fVec, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at h0
    exact isUnit_iff_exists_inv.mpr ⟨w 0, h0.symm⟩
  · simp [fVec, Matrix.mulVec_single, k3Q]

private lemma sVec_self : dotProduct sVec (k3Q.mulVec sVec) = -2 := by
  simp [sVec, Matrix.mulVec_single, k3Q]

private lemma fVec_sVec : dotProduct fVec (k3Q.mulVec sVec) = 1 := by
  simp [fVec, sVec, Matrix.mulVec_single, k3Q]

private lemma tVec_perp_f (k : Fin 20) : dotProduct fVec (k3Q.mulVec (tVec k)) = 0 := by
  simp [fVec, tVec, Matrix.mulVec_single, k3Q, show ¬(k.1 + 2 < 2) by omega]

private lemma tVec_perp_s (k : Fin 20) : dotProduct sVec (k3Q.mulVec (tVec k)) = 0 := by
  simp [sVec, tVec, Matrix.mulVec_single, k3Q, show ¬(k.1 + 2 < 2) by omega]

private lemma tVec_pairing (j k : Fin 20) :
    dotProduct (tVec j) (k3Q.mulVec (tVec k)) = g20 j k := by
  simp [tVec, Matrix.mulVec_single, k3Q, show ¬(j.1 + 2 < 2) by omega,
    show ¬(k.1 + 2 < 2) by omega]

private lemma std_marking_unimodular : IsUnit (markingMatrix fVec sVec tVec).det := by
  have hid : markingMatrix fVec sVec tVec = 1 := by
    ext i ⟨n, hn⟩
    rcases n with _ | _ | m
    · change fVec i = _; simp [fVec, Matrix.one_apply, Pi.single_apply]
    · change sVec i = _; simp [sVec, Matrix.one_apply, Pi.single_apply]
    · change tVec ⟨m, _⟩ i = _
      simp [tVec, Matrix.one_apply, Pi.single_apply]
  rw [hid, Matrix.det_one]; exact isUnit_one

private noncomputable def x12 : ℂ := Complex.exp (I * (pi / 6))
private noncomputable def zt6 : ℂ := x12 ^ 2
private noncomputable def zt3 : ℂ := x12 ^ 4

private lemma xi12_val : x12 = (sqrt 3 / 2 : ℝ) + (1 / 2 : ℝ) * I := by
  rw [x12, show I * (pi / 6 : ℂ) = ((pi / 6 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]

private lemma norm_xi12 : ‖x12‖ = 1 := by
  rw [x12, show I * (pi / 6 : ℂ) = ((pi / 6 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma xi12_pow_six : x12 ^ 6 = -1 := by
  rw [x12, ← Complex.exp_nat_mul,
    show (6 : ℕ) * (I * (pi / 6 : ℂ)) = (pi : ℂ) * I by
      push_cast; ring, Complex.exp_pi_mul_I]

private lemma xi12_pow_twelve : x12 ^ 12 = 1 := by
  rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, xi12_pow_six]; norm_num

private lemma xi12_minpoly : x12 ^ 4 = x12 ^ 2 - 1 := by
  have h3 : ((sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [xi12_val]; push_cast
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by rw [show 3 = 2 + 1 by rfl, pow_add, hI2]; ring
  have hI4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have h3c : (sqrt 3 : ℂ) ^ 3 = 3 * (sqrt 3 : ℂ) := by
    rw [show 3 = 2 + 1 by rfl, pow_add, h3]; ring
  have h3d : (sqrt 3 : ℂ) ^ 4 = 9 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h3]; norm_num
  ring_nf; simp only [hI4, hI3, hI2, h3d, h3c, h3]; ring

private lemma conj_xi12 : starRingEnd ℂ x12 = x12 - x12 ^ 3 := by
  have h3 : ((sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [xi12_val, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by rw [show 3 = 2 + 1 by rfl, pow_add, hI2]; ring
  have h3c : (sqrt 3 : ℂ) ^ 3 = 3 * (sqrt 3 : ℂ) := by
    rw [show 3 = 2 + 1 by rfl, pow_add, h3]; ring
  ring_nf; simp only [hI3, hI2, h3c, h3]; ring

private lemma zeta6_val : zt6 = (1 / 2 : ℝ) + (sqrt 3 / 2 : ℝ) * I := by
  have h3 : ((sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [zt6, xi12_val]; push_cast; ring_nf; simp only [h3, Complex.I_sq]; ring

private lemma conj_zeta6 : starRingEnd ℂ zt6 = 1 - zt6 := by
  rw [zeta6_val, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma zeta3_val : zt3 = -(1 / 2 : ℝ) + (sqrt 3 / 2 : ℝ) * I := by
  rw [zt3, xi12_minpoly, ← zt6, zeta6_val]; push_cast; ring

private lemma zeta3_cubed : zt3 ^ 3 = 1 := by
  rw [zt3, ← pow_mul, xi12_pow_twelve]

private lemma zeta3_sum : 1 + zt3 + zt3 ^ 2 = 0 := by
  have h : (zt3 - 1) * (1 + zt3 + zt3 ^ 2) = 0 := by linear_combination zeta3_cubed
  refine (mul_eq_zero.mp h).resolve_left fun h1 => ?_
  have him := congrArg Complex.im (sub_eq_zero.mp h1)
  rw [zeta3_val] at him
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.one_im] at him
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

private noncomputable def cBasis0 : Fin 20 → ℂ
  | ⟨0, _⟩ => x12 + -x12 ^ 3
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (1 : ℂ) + x12 + -x12 ^ 3
  | ⟨3, _⟩ => x12 + -x12 ^ 3
  | ⟨4, _⟩ => (1 : ℂ) + x12
  | ⟨5, _⟩ => (1 : ℂ) + 2 * x12 + -2 * x12 ^ 3
  | ⟨6, _⟩ => x12 ^ 2 + x12 ^ 3
  | ⟨7, _⟩ => (2 : ℂ) + 3 * x12 + -2 * x12 ^ 3
  | ⟨8, _⟩ => (-1 : ℂ) + -x12 + x12 ^ 2 + 2 * x12 ^ 3
  | ⟨9, _⟩ => (2 : ℂ) + 3 * x12 + x12 ^ 2 + -x12 ^ 3
  | ⟨10, _⟩ => (-2 : ℂ) + -x12 + x12 ^ 2 + x12 ^ 3
  | ⟨11, _⟩ => (1 : ℂ) + 2 * x12 + 2 * x12 ^ 2 + x12 ^ 3
  | ⟨12, _⟩ => (-1 : ℂ) + -x12
  | ⟨13, _⟩ => (-1 : ℂ) + x12 + 3 * x12 ^ 2 + 2 * x12 ^ 3
  | ⟨14, _⟩ => -x12 ^ 2 + -x12 ^ 3
  | ⟨15, _⟩ => (-2 : ℂ) + 3 * x12 ^ 2 + 2 * x12 ^ 3
  | ⟨16, _⟩ => (1 : ℂ) + -x12 ^ 2 + -x12 ^ 3
  | ⟨17, _⟩ => (-2 : ℂ) + 2 * x12 ^ 2 + x12 ^ 3
  | ⟨18, _⟩ => (1 : ℂ) + -x12 ^ 2
  | ⟨19, _⟩ => (-1 : ℂ) + x12 ^ 2
  | ⟨_ + 20, h⟩ => absurd h (by omega)

private noncomputable def cBasis1 : Fin 20 → ℂ
  | ⟨0, _⟩ => -x12 + x12 ^ 3
  | ⟨1, _⟩ => x12 + -x12 ^ 3
  | ⟨2, _⟩ => (-1 : ℂ) + -2 * x12 + 2 * x12 ^ 3
  | ⟨3, _⟩ => (1 : ℂ) + x12 + -x12 ^ 3
  | ⟨4, _⟩ => (-2 : ℂ) + -3 * x12 + 2 * x12 ^ 3
  | ⟨5, _⟩ => (1 : ℂ) + x12
  | ⟨6, _⟩ => (-2 : ℂ) + -3 * x12 + -x12 ^ 2 + x12 ^ 3
  | ⟨7, _⟩ => x12 ^ 2 + x12 ^ 3
  | ⟨8, _⟩ => (-1 : ℂ) + -2 * x12 + -2 * x12 ^ 2 + -x12 ^ 3
  | ⟨9, _⟩ => (-1 : ℂ) + -x12 + x12 ^ 2 + 2 * x12 ^ 3
  | ⟨10, _⟩ => (1 : ℂ) + -x12 + -3 * x12 ^ 2 + -2 * x12 ^ 3
  | ⟨11, _⟩ => (-2 : ℂ) + -x12 + x12 ^ 2 + x12 ^ 3
  | ⟨12, _⟩ => (2 : ℂ) + -3 * x12 ^ 2 + -2 * x12 ^ 3
  | ⟨13, _⟩ => (-1 : ℂ) + -x12
  | ⟨14, _⟩ => (2 : ℂ) + -2 * x12 ^ 2 + -x12 ^ 3
  | ⟨15, _⟩ => -x12 ^ 2 + -x12 ^ 3
  | ⟨16, _⟩ => (1 : ℂ) + -x12 ^ 2
  | ⟨17, _⟩ => (1 : ℂ) + -x12 ^ 2 + -x12 ^ 3
  | ⟨18, _⟩ => 0
  | ⟨19, _⟩ => (1 : ℂ) + -x12 ^ 2
  | ⟨_ + 20, h⟩ => absurd h (by omega)

private lemma xi12_small_pows :
    x12 ^ 4 = x12 ^ 2 - 1 ∧ x12 ^ 5 = x12 ^ 3 - x12 ∧ x12 ^ 6 = -1 ∧
    x12 ^ 7 = -x12 ∧ x12 ^ 8 = -x12 ^ 2 ∧ x12 ^ 9 = -x12 ^ 3 := by
  have h4 := xi12_minpoly
  have h5 : x12 ^ 5 = x12 ^ 3 - x12 := by rw [show 5 = 4 + 1 by rfl, pow_add, h4]; ring
  have h6 := xi12_pow_six
  exact ⟨h4, h5, h6,
    by rw [show 7 = 6 + 1 by rfl, pow_add, h6]; ring,
    by rw [show 8 = 6 + 2 by rfl, pow_add, h6]; ring,
    by rw [show 9 = 6 + 3 by rfl, pow_add, h6]; ring⟩

private lemma g20_mulVec_eq (v : Fin 20 → ℂ) (k : Fin 20) :
    (∑ j : Fin 20, (g20 k j : ℂ) * v j) =
      (if h0 : 0 < k.1 / 2 then
        (if k.1 % 2 = 0 then v ⟨2 * (k.1 / 2 - 1), by omega⟩
         else v ⟨2 * (k.1 / 2 - 1), by omega⟩ + v ⟨2 * (k.1 / 2 - 1) + 1, by omega⟩)
       else 0) +
      (if k.1 % 2 = 0 then
        -2 * v ⟨2 * (k.1 / 2), by omega⟩ - v ⟨2 * (k.1 / 2) + 1, by omega⟩
       else
        -v ⟨2 * (k.1 / 2), by omega⟩ - 2 * v ⟨2 * (k.1 / 2) + 1, by omega⟩) +
      (if h9 : k.1 / 2 < 9 then
        (if k.1 % 2 = 0 then
          v ⟨2 * (k.1 / 2 + 1), by omega⟩ + v ⟨2 * (k.1 / 2 + 1) + 1, by omega⟩
         else v ⟨2 * (k.1 / 2 + 1) + 1, by omega⟩)
       else 0) := by
  have hpair : (∑ j : Fin 20, (g20 k j : ℂ) * v j) =
      ∑ m : Fin 10, ((g20 k ⟨2 * m.1, by omega⟩ : ℂ) * v ⟨2 * m.1, by omega⟩ +
        (g20 k ⟨2 * m.1 + 1, by omega⟩ : ℂ) * v ⟨2 * m.1 + 1, by omega⟩) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Fin.succ_zero_eq_one, Nat.reduceAdd, Nat.reduceMul, add_zero]
    abel
  rw [hpair]
  set q := k.1 / 2
  have hq : q < 10 := by omega
  have hterm : ∀ m : Fin 10,
      (g20 k ⟨2 * m.1, by omega⟩ : ℂ) * v ⟨2 * m.1, by omega⟩ +
        (g20 k ⟨2 * m.1 + 1, by omega⟩ : ℂ) * v ⟨2 * m.1 + 1, by omega⟩ =
      (if m.1 + 1 = q then
        (if k.1 % 2 = 0 then v ⟨2 * m.1, by omega⟩
         else v ⟨2 * m.1, by omega⟩ + v ⟨2 * m.1 + 1, by omega⟩) else 0) +
      (if m.1 = q then
        (if k.1 % 2 = 0 then -2 * v ⟨2 * m.1, by omega⟩ - v ⟨2 * m.1 + 1, by omega⟩
         else -v ⟨2 * m.1, by omega⟩ - 2 * v ⟨2 * m.1 + 1, by omega⟩) else 0) +
      (if q + 1 = m.1 then
        (if k.1 % 2 = 0 then v ⟨2 * m.1, by omega⟩ + v ⟨2 * m.1 + 1, by omega⟩
         else v ⟨2 * m.1 + 1, by omega⟩) else 0) := by
    intro m
    simp only [g20, show (2 * m.1) / 2 = m.1 by omega, show (2 * m.1 + 1) / 2 = m.1 by omega,
      show (2 * m.1) % 2 = 0 by omega, show (2 * m.1 + 1) % 2 = 1 by omega]
    have eq_q : k.1 / 2 = q := rfl
    rw [eq_q]
    by_cases e1 : m.1 = q
    · have n2 : m.1 + 1 ≠ q := by omega
      have n3 : q + 1 ≠ m.1 := by omega
      rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with hk | hk <;>
        simp only [hk, e1, one_ne_zero, ↓reduceIte] <;> norm_num <;> ring
    · by_cases e2 : m.1 + 1 = q
      · have n1 : q ≠ m.1 := Ne.symm e1
        have n3 : q + 1 ≠ m.1 := by omega
        rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with hk | hk <;>
          simp only [hk, e1, n1, e2, n3, one_ne_zero, zero_ne_one, and_self, and_false,
            false_and, ↓reduceIte] <;> norm_num
      · by_cases e3 : q + 1 = m.1
        · have n1 : q ≠ m.1 := Ne.symm e1
          rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with hk | hk <;>
            simp only [hk, e1, n1, e2, e3, one_ne_zero, zero_ne_one, and_self, and_false,
              false_and, ↓reduceIte] <;> norm_num
        · have n1 : q ≠ m.1 := Ne.symm e1
          simp only [e1, n1, e2, e3, ↓reduceIte]; norm_num
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1; congr 1
  · by_cases h0 : 0 < q
    · rw [dif_pos h0, Finset.sum_eq_single ⟨q - 1, by omega⟩]
      · exact if_pos (show q - 1 + 1 = q by omega)
      · intro m _ hm
        exact if_neg (by intro h; apply hm; ext; dsimp; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg h0]; exact Finset.sum_eq_zero fun m _ => if_neg (by omega)
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · exact if_pos rfl
    · intro m _ hm; exact if_neg (fun h => hm (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h9 : q < 9
    · rw [dif_pos h9, Finset.sum_eq_single ⟨q + 1, by omega⟩]
      · exact if_pos rfl
      · intro m _ hm; exact if_neg (by intro h; apply hm; ext; dsimp; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg h9]; exact Finset.sum_eq_zero fun m _ => if_neg (by omega)

private lemma g20_mulVec_cBasis0 (k : Fin 20) :
    (∑ j : Fin 20, (g20 k j : ℂ) * cBasis0 j) =
      if k.1 % 2 = 0 then x12 ^ (k.1 / 2) else 0 := by
  rcases xi12_small_pows with ⟨h4, h5, h6, h7, h8, h9⟩
  rw [g20_mulVec_eq]
  have go : ∀ x y : ℂ, x - y = 0 → x = y := fun _ _ h => sub_eq_zero.mp h
  fin_cases k <;> apply go <;>
    (dsimp only; simp only [Nat.reduceLT, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, one_ne_zero, ↓reduceDIte, ↓reduceIte, cBasis0]
     try rw [h9]
     try rw [h8]
     try rw [h7]
     try rw [h6]
     try rw [h5]
     try rw [h4]
     ring)

private lemma g20_mulVec_cBasis1 (k : Fin 20) :
    (∑ j : Fin 20, (g20 k j : ℂ) * cBasis1 j) =
      if k.1 % 2 = 0 then 0 else x12 ^ (k.1 / 2) := by
  rcases xi12_small_pows with ⟨h4, h5, h6, h7, h8, h9⟩
  rw [g20_mulVec_eq]
  have go : ∀ x y : ℂ, x - y = 0 → x = y := fun _ _ h => sub_eq_zero.mp h
  fin_cases k <;> apply go <;>
    (dsimp only; simp only [Nat.reduceLT, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, one_ne_zero, ↓reduceDIte, ↓reduceIte, cBasis1]
     try rw [h9]
     try rw [h8]
     try rw [h7]
     try rw [h6]
     try rw [h5]
     try rw [h4]
     ring)

private noncomputable def liftVec (p0 p1 : ℂ) : Fin 22 → ℂ := fun i =>
  if hi : i.1 < 2 then 0
  else p0 * cBasis0 ⟨i.1 - 2, by omega⟩ + p1 * cBasis1 ⟨i.1 - 2, by omega⟩

private lemma k3Q_mulVec_liftVec (p0 p1 : ℂ) (i : Fin 22) :
    ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec (liftVec p0 p1)) i =
      if i.1 < 2 then 0
      else x12 ^ ((i.1 - 2) / 2) * if (i.1 - 2) % 2 = 0 then p0 else p1 := by
  have hsum22 : ∀ F : Fin 22 → ℂ,
      (∑ m : Fin 22, F m) = F 0 + F 1 + ∑ r : Fin 20, F ⟨r.1 + 2, by omega⟩ := fun F => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]; exact (add_assoc _ _ _).symm
  rw [Matrix.mulVec, dotProduct, hsum22]
  simp only [liftVec, Fin.val_zero, Fin.val_one, Nat.reduceLT, ↓reduceDIte,
    mul_zero, add_zero, zero_add, Matrix.map_apply]
  by_cases hi : i.1 < 2
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun r _ => by simp [k3Q, hi, show ¬(r.1 + 2 < 2) by omega]
  · simp only [hi, ↓reduceIte]
    have hlin : (∑ r : Fin 20, (k3Q i ⟨r.1 + 2, by omega⟩ : ℂ) *
        (if h : r.1 + 2 < 2 then 0
         else p0 * cBasis0 ⟨r.1 + 2 - 2, by omega⟩ + p1 * cBasis1 ⟨r.1 + 2 - 2, by omega⟩)) =
        p0 * (∑ r : Fin 20, (g20 ⟨i.1 - 2, by omega⟩ r : ℂ) * cBasis0 r) +
        p1 * (∑ r : Fin 20, (g20 ⟨i.1 - 2, by omega⟩ r : ℂ) * cBasis1 r) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr : ¬(r.1 + 2 < 2) := by omega
      simp only [k3Q, hi, hr, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]; ring
    rw [hlin, g20_mulVec_cBasis0, g20_mulVec_cBasis1]
    split_ifs <;> ring

private lemma innerC_single_right (v : Fin 22 → ℂ) (j : Fin 22) :
    innerC k3Q v (intVecToC (Pi.single j 1)) =
      ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec v) j := by
  simp only [innerC, intVecToC, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [show k3Q i j = k3Q j i from congr_fun (congr_fun k3Q_isSymm j) i]
  simp [mul_comm]

private noncomputable def lPer (p0 p1 : ℂ) : fPerpC k3Q fVec :=
  ⟨liftVec p0 p1, by
    change innerC k3Q (liftVec p0 p1) (intVecToC (Pi.single 0 1)) = 0
    rw [innerC_single_right, k3Q_mulVec_liftVec]; simp⟩

private lemma liftPeriod_inner_s (p0 p1 : ℂ) :
    innerC k3Q (lPer p0 p1).1 (intVecToC sVec) = 0 := by
  change innerC k3Q (liftVec p0 p1) (intVecToC (Pi.single 1 1)) = 0
  rw [innerC_single_right, k3Q_mulVec_liftVec]; simp

private lemma liftPeriod_inner_t (p0 p1 : ℂ) (k : Fin 20) :
    innerC k3Q (lPer p0 p1).1 (intVecToC (tVec k)) =
      x12 ^ (k.1 / 2) * if k.1 % 2 = 0 then p0 else p1 := by
  change innerC k3Q (liftVec p0 p1) (intVecToC (Pi.single ⟨k.1 + 2, by omega⟩ 1)) = _
  rw [innerC_single_right, k3Q_mulVec_liftVec]
  simp [show ¬(k.1 + 2 < 2) by omega]

private lemma cBasis_dot_xi :
    (∑ k : Fin 10, cBasis0 ⟨2 * k.1, by omega⟩ * x12 ^ k.1) = 0 ∧
    (∑ k : Fin 10, cBasis0 ⟨2 * k.1 + 1, by omega⟩ * x12 ^ k.1) = 0 ∧
    (∑ k : Fin 10, cBasis1 ⟨2 * k.1, by omega⟩ * x12 ^ k.1) = 0 ∧
    (∑ k : Fin 10, cBasis1 ⟨2 * k.1 + 1, by omega⟩ * x12 ^ k.1) = 0 := by
  rcases xi12_small_pows with ⟨h4, h5, h6, h7, h8, h9⟩
  have h10 : x12 ^ 10 = 1 - x12 ^ 2 := by rw [show 10 = 6 + 4 by rfl, pow_add, h6, h4]; ring
  have h11 : x12 ^ 11 = x12 - x12 ^ 3 := by rw [show 11 = 6 + 5 by rfl, pow_add, h6, h5]; ring
  have h12 := xi12_pow_twelve

  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceAdd, cBasis0]; ring_nf
    simp only [h11, h10, h8, h7, h5, h4]; ring
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceAdd, cBasis0]; ring_nf
    simp only [h11, h10, h9, h8, h5, h4]; ring
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceAdd, cBasis1]; ring_nf
    simp only [h10, h9, h8, h7, h4]; ring
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.reduceAdd, cBasis1]; ring_nf
    simp only [h11, h10, h8, h7, h5, h4]; ring

private lemma sum22_drop2 (F : Fin 22 → ℂ) (h0 : F 0 = 0) (h1 : F 1 = 0) :
    (∑ i : Fin 22, F i) =
      ∑ k : Fin 10, (F ⟨2 * k.1 + 2, by omega⟩ + F ⟨2 * k.1 + 3, by omega⟩) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, Nat.reduceAdd, Nat.reduceMul, h0, h1, zero_add, add_zero]
  abel

private lemma liftPeriod_isotropic (p0 p1 : ℂ) :
    innerC k3Q (lPer p0 p1).1 (lPer p0 p1).1 = 0 := by
  rcases cBasis_dot_xi with ⟨z00, z01, z10, z11⟩
  change dotProduct (liftVec p0 p1) ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec (liftVec p0 p1)) = 0
  have hsplit : dotProduct (liftVec p0 p1) ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec (liftVec p0 p1)) =
      p0 * p0 * (∑ k : Fin 10, cBasis0 ⟨2 * k.1, by omega⟩ * x12 ^ k.1) +
      p0 * p1 * (∑ k : Fin 10, cBasis0 ⟨2 * k.1 + 1, by omega⟩ * x12 ^ k.1) +
      p1 * p0 * (∑ k : Fin 10, cBasis1 ⟨2 * k.1, by omega⟩ * x12 ^ k.1) +
      p1 * p1 * (∑ k : Fin 10, cBasis1 ⟨2 * k.1 + 1, by omega⟩ * x12 ^ k.1) := by
    simp only [dotProduct]
    rw [sum22_drop2 _ (by simp [liftVec]) (by simp [liftVec])]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [liftVec, k3Q_mulVec_liftVec, show ¬(2 * k.1 + 2 < 2) by omega,
      show ¬(2 * k.1 + 3 < 2) by omega, show 2 * k.1 + 2 - 2 = 2 * k.1 by omega,
      show 2 * k.1 + 3 - 2 = 2 * k.1 + 1 by omega, show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) / 2 = k.1 by omega, show (2 * k.1) % 2 = 0 by omega,
      show (2 * k.1 + 1) % 2 = 1 by omega, ↓reduceDIte, ↓reduceIte, one_ne_zero]
    ring
  rw [hsplit, z00, z01, z10, z11]; ring

private lemma innerC_k3Q_conj_im (v : Fin 22 → ℂ) :
    (innerC k3Q v (conjVec v)).im = 0 := by
  have hconj : starRingEnd ℂ (innerC k3Q v (conjVec v)) = innerC k3Q v (conjVec v) := by
    simp only [innerC, conjVec, dotProduct, Matrix.mulVec, Matrix.map_apply,
      Finset.mul_sum, map_sum, map_mul, map_intCast, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show k3Q j i = k3Q i j from congr_fun (congr_fun k3Q_isSymm i) j]; ring
  exact Complex.conj_eq_iff_im.mp hconj

private lemma liftPeriod_herm_zero_pos (p0 : ℂ) (hp0 : p0 ≠ 0) :
    0 < (innerC k3Q (lPer p0 (starRingEnd ℂ zt6 * p0)).1
      (conjVec (lPer p0 (starRingEnd ℂ zt6 * p0)).1)).re := by
  let p1 : ℂ := starRingEnd ℂ zt6 * p0
  have hsym : innerC k3Q (liftVec p0 p1) (conjVec (liftVec p0 p1)) =
      dotProduct (conjVec (liftVec p0 p1))
        ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec (liftVec p0 p1)) := by
    simp only [innerC, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show k3Q j i = k3Q i j from congr_fun (congr_fun k3Q_isSymm i) j]; ring
  change 0 < (innerC k3Q (liftVec p0 p1) (conjVec (liftVec p0 p1))).re
  rw [hsym]
  have hp1 : p1 = (1 - x12 ^ 2) * p0 := by rw [show p1 = starRingEnd ℂ zt6 * p0 from rfl,
    conj_zeta6, zt6]
  have hfac : dotProduct (conjVec (liftVec p0 p1))
      ((k3Q.map (Int.cast : ℤ → ℂ)).mulVec (liftVec p0 p1)) =
      (p0 * starRingEnd ℂ p0) * (
        (∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
        (1 - x12 ^ 2) *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1) +
        x12 ^ 2 *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
        (x12 ^ 2 * (1 - x12 ^ 2)) *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1)) := by
    have hc12 : starRingEnd ℂ (1 - x12 ^ 2) = x12 ^ 2 := by
      rw [map_sub, map_one, show x12 ^ 2 = zt6 from rfl, conj_zeta6, zt6]; ring
    simp only [dotProduct]
    rw [sum22_drop2 _ (by simp [conjVec, liftVec]) (by simp [conjVec, liftVec])]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjVec, liftVec, k3Q_mulVec_liftVec, show ¬(2 * k.1 + 2 < 2) by omega,
      show ¬(2 * k.1 + 3 < 2) by omega, show 2 * k.1 + 2 - 2 = 2 * k.1 by omega,
      show 2 * k.1 + 3 - 2 = 2 * k.1 + 1 by omega, show (2 * k.1) / 2 = k.1 by omega,
      show (2 * k.1 + 1) / 2 = k.1 by omega, show (2 * k.1) % 2 = 0 by omega,
      show (2 * k.1 + 1) % 2 = 1 by omega, ↓reduceDIte, ↓reduceIte, one_ne_zero,
      hp1, map_add, map_mul, hc12]
    ring
  have hval : ((∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
      (1 - x12 ^ 2) *
        (∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1) +
      x12 ^ 2 *
        (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
      (x12 ^ 2 * (1 - x12 ^ 2)) *
        (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1)) =
      ((36 + 24 * sqrt 3 : ℝ) : ℂ) := by
    rcases xi12_small_pows with ⟨h4, h5, h6, h7, h8, h9⟩
    have h10 : x12 ^ 10 = 1 - x12 ^ 2 := by rw [show 10 = 6 + 4 by rfl, pow_add, h6, h4]; ring
    have h11 : x12 ^ 11 = x12 - x12 ^ 3 := by rw [show 11 = 6 + 5 by rfl, pow_add, h6, h5]; ring
    have h12 := xi12_pow_twelve
    have h13 : x12 ^ 13 = x12 := by rw [show 13 = 12 + 1 by rfl, pow_add, h12]; ring
    have h14 : x12 ^ 14 = x12 ^ 2 := by rw [show 14 = 12 + 2 by rfl, pow_add, h12]; ring
    have h15 : x12 ^ 15 = x12 ^ 3 := by rw [show 15 = 12 + 3 by rfl, pow_add, h12]; ring
    have hc1 : starRingEnd ℂ x12 = x12 - x12 ^ 3 := conj_xi12
    have hc2 : starRingEnd ℂ (x12 ^ 2) = 1 - x12 ^ 2 := by simpa [zt6] using conj_zeta6
    have hc3 : starRingEnd ℂ (x12 ^ 3) = -x12 ^ 3 := by
      rw [map_pow, hc1]; ring_nf; simp only [h9, h7, h5]; ring
    have heq36 : ((∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
        (1 - x12 ^ 2) *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis0 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1) +
        x12 ^ 2 *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1, by omega⟩) * x12 ^ k.1) +
        (x12 ^ 2 * (1 - x12 ^ 2)) *
          (∑ k : Fin 10, starRingEnd ℂ (cBasis1 ⟨2 * k.1 + 1, by omega⟩) * x12 ^ k.1)) =
        36 + 48 * x12 - 24 * x12 ^ 3 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Nat.reduceAdd, cBasis0, cBasis1, map_zero, map_add, map_neg, map_mul, map_ofNat, map_one,
          hc1, hc2, hc3]
      ring_nf
      simp only [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4]
      ring
    rw [heq36, xi12_val]
    have h3 : ((sqrt 3 : ℂ)) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    push_cast
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hI3 : I ^ 3 = -I := by rw [show 3 = 2 + 1 by rfl, pow_add, hI2]; ring
    have h3c : (sqrt 3 : ℂ) ^ 3 = 3 * (sqrt 3 : ℂ) := by
      rw [show 3 = 2 + 1 by rfl, pow_add, h3]; ring
    ring_nf; simp only [hI3, hI2, h3c, h3]; ring
  rw [hfac, hval, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (Complex.normSq_pos.mpr hp0)
    (by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)])

private lemma liftPeriod_continuous :
    Continuous (fun p : ℂ × ℂ => (lPer p.1 p.2).1) := by
  refine continuous_pi fun i => ?_
  change Continuous fun p : ℂ × ℂ => liftVec p.1 p.2 i
  simp only [liftVec]
  split_ifs
  · exact continuous_const
  · exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)

private lemma liftPeriod_differentiableOn {S : Set ℂ} {f0 f1 : ℂ → ℂ}
    (h0 : DifferentiableOn ℂ f0 S) (h1 : DifferentiableOn ℂ f1 S) :
    DifferentiableOn ℂ (fun b => (lPer (f0 b) (f1 b)).1) S := by
  rw [differentiableOn_pi]
  intro i
  change DifferentiableOn ℂ (fun b => liftVec (f0 b) (f1 b) i) S
  simp only [liftVec]
  split_ifs
  · exact differentiableOn_const 0
  · exact (h0.mul_const _).add (h1.mul_const _)

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x : ℝ => ((f x : ℝ) : ℂ)) (f' : ℂ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  simp_rw [Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  exact ((Complex.continuous_ofReal.tendsto f').comp hf).congr fun _ => rfl

private noncomputable def lRd : ℝ := (1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)
private noncomputable def bR0 : ℝ := (1 : ℝ) / (10 : ℝ) ^ (10 : ℕ)
private noncomputable def aSh : ℝ := (1 : ℝ) / 10

private lemma loopRad_pos : 0 < lRd := by unfold lRd; positivity
private lemma baseRad0_pos : 0 < bR0 := by unfold bR0; positivity

private lemma baseRad0_cube_bound :
    4 * bR0 ^ 3 ≤ (lRd / 4) ^ 2 / 1000 := by
  unfold bR0 lRd; norm_num

private noncomputable def clB (b : ℂ) : ℂ :=
  if ‖b‖ < bR0 then b else 0

private lemma clampBase_eq {b : ℂ} (hb : ‖b‖ < bR0) : clB b = b :=
  if_pos hb

private lemma norm_clampBase_lt (b : ℂ) : ‖clB b‖ < bR0 := by
  unfold clB
  split_ifs with h
  · exact h
  · simpa using baseRad0_pos

private lemma norm_four_b_cube_lt_one (b : ℂ) (hb : ‖b‖ < bR0) :
    ‖4 * b ^ 3‖ < (1 : ℝ) / 1000 := by
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg b
  rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have h1 : ‖b‖ ^ 3 ≤ bR0 ^ 3 := pow_le_pow_left₀ hb0 hb.le 3
  unfold bR0 at h1; linarith

private noncomputable def k3G2 (b : ℂ) : Polynomial ℂ :=
  Polynomial.C (-3 * clB b)

private noncomputable def k3G3 : Polynomial ℂ :=
  Polynomial.X ^ 12 - 1

private lemma k3G3_natDegree : k3G3.natDegree = 12 := by
  unfold k3G3
  have h1 : (1 : Polynomial ℂ).natDegree < (Polynomial.X ^ 12 : Polynomial ℂ).natDegree := by
    simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

private noncomputable def k3S (b : ℂ) : WeierstrassEllipticK3 where
  g2 := k3G2 b
  g3 := k3G3
  deg_g2 := by unfold k3G2; rw [Polynomial.natDegree_C]; norm_num
  deg_g3 := by rw [k3G3_natDegree]
  proper_k3 := Or.inr (by rw [k3G3_natDegree]; norm_num)
  disc_ne_zero := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [k3G2, k3G3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
    have heq : (4 : ℂ) * (clB b) ^ 3 = 1 := by linear_combination -(1 / 27 : ℂ) * hev
    have hn : ‖4 * (clB b) ^ 3‖ < (1 : ℝ) / 1000 :=
      norm_four_b_cube_lt_one _ (norm_clampBase_lt b)
    rw [heq, norm_one] at hn; norm_num at hn
  smooth_affine := by
    intro t x hxy
    by_contra hnot
    rcases not_or.mp hnot with ⟨hdx, hdt⟩
    replace hdx := not_not.mp hdx
    replace hdt := not_not.mp hdt
    simp only [k3G2, k3G3, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.derivative_C, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X_pow, sub_zero, Polynomial.eval_zero,
      zero_mul, zero_add, Polynomial.eval_mul] at hxy hdx hdt
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp hdt with h12 | ht11
      · norm_num at h12
      · exact eq_zero_of_pow_eq_zero ht11
    have hx2 : x ^ 2 = clB b := by linear_combination (1 / 3 : ℂ) * hdx
    rw [ht0] at hxy
    have hbx : -2 * clB b * x = 1 := by
      linear_combination hxy - x * hx2
    have hcube : 4 * (clB b) ^ 3 = 1 := by
      calc 4 * (clB b) ^ 3 = 4 * (clB b) ^ 2 * x ^ 2 := by rw [hx2]; ring
        _ = (-2 * clB b * x) ^ 2 := by ring
        _ = 1 := by rw [hbx, one_pow]
    have hn := norm_four_b_cube_lt_one _ (norm_clampBase_lt b)
    rw [hcube, norm_one] at hn; norm_num at hn
  smooth_infty := by
    intro x hx
    left
    have hc8 : (k3G2 b).coeff 8 = 0 := by
      unfold k3G2; rw [Polynomial.coeff_C]; simp
    have hc12 : k3G3.coeff 12 = 1 := by
      unfold k3G3
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp
    rw [hc8, hc12, zero_mul, add_zero] at hx
    rw [hc8, add_zero]
    intro h3
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · norm_num at h
      · exact eq_zero_of_pow_eq_zero h
    rw [hx0] at hx; norm_num at hx

private lemma k3Surface_singular_iff {b : ℂ} (hb : ‖b‖ < bR0) (t : ℂ) :
    IsSingularAffineFiber (k3S b) t ↔ (t ^ 12 - 1) ^ 2 = 4 * b ^ 3 := by
  simp only [IsSingularAffineFiber, k3S, k3G2, k3G3, clampBase_eq hb,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  constructor <;> intro h
  · linear_combination (1 / 27 : ℂ) * h
  · linear_combination (27 : ℂ) * h

private lemma k3Surface_not_singular_of_norm {b t : ℂ} (hb : ‖b‖ < bR0)
    (ht : lRd / 4 ≤ ‖1 - t ^ 12‖) :
    ¬IsSingularAffineFiber (k3S b) t := by
  rw [k3Surface_singular_iff hb]
  intro heq
  have h1 : (lRd / 4) ^ 2 ≤ ‖(t ^ 12 - 1) ^ 2‖ := by
    rw [norm_pow, norm_sub_rev]
    exact pow_le_pow_left₀ (by linarith [loopRad_pos]) ht 2
  have h2 : ‖4 * b ^ 3‖ ≤ 4 * bR0 ^ 3 := by
    rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb.le 3) (by norm_num)
  rw [heq] at h1
  have h3 := baseRad0_cube_bound
  have hpos : 0 < (lRd / 4) ^ 2 := by positivity [loopRad_pos]
  linarith

private lemma k3Surface_onFiber_iff {b : ℂ} (hb : ‖b‖ < bR0) (t : ℂ) (p : ℂ × ℂ) :
    OnAffineFiber (k3S b) t p ↔ p.2 ^ 2 = p.1 ^ 3 - 3 * b * p.1 + (t ^ 12 - 1) := by
  simp only [OnAffineFiber, k3S, k3G2, k3G3, clampBase_eq hb, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  constructor <;> intro h <;> (rw [h]; ring)

private noncomputable def gPoly (w : ℂ) : ℂ :=
  (∑ m ∈ Finset.range 12,
    (-1 : ℂ) ^ m * (Nat.choose 12 (m + 1) : ℂ) * w ^ m) / 12

private lemma one_sub_pow12_eq (w : ℂ) :
    1 - (1 - w) ^ 12 = 12 * w * gPoly w := by
  unfold gPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  norm_num; ring

private lemma norm_gPoly_sub_one {w : ℂ} (hw : ‖w‖ ≤ lRd) :
    ‖gPoly w - 1‖ ≤ (1 : ℝ) / 100 := by
  have hsub : gPoly w - 1 = (∑ m ∈ Finset.range 11,
      (-1 : ℂ) ^ (m + 1) * (Nat.choose 12 (m + 2) : ℂ) * w ^ (m + 1)) / 12 := by
    unfold gPoly
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_one, show (Nat.choose 12 1 : ℂ) = 12 by norm_num]
    ring
  rw [hsub, norm_div, show ‖(12 : ℂ)‖ = 12 by norm_num]
  have hsum : ‖∑ m ∈ Finset.range 11,
      (-1 : ℂ) ^ (m + 1) * (Nat.choose 12 (m + 2) : ℂ) * w ^ (m + 1)‖ ≤
      ∑ m ∈ Finset.range 11, (Nat.choose 12 (m + 2) : ℝ) * lRd := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hw1 : ‖w‖ ≤ 1 := le_trans hw (by unfold lRd; norm_num)
    exact le_trans (pow_le_of_le_one (norm_nonneg w) hw1 (Nat.succ_ne_zero m)) hw
  have hval : (∑ m ∈ Finset.range 11, (Nat.choose 12 (m + 2) : ℝ) * lRd) / 12 ≤
      (1 : ℝ) / 100 := by
    unfold lRd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    norm_num
  linarith

private lemma gPoly_re_pos {w : ℂ} (hw : ‖w‖ ≤ lRd) : (99 : ℝ) / 100 ≤ (gPoly w).re := by
  have h := norm_gPoly_sub_one hw
  have hre : |(gPoly w - 1).re| ≤ ‖gPoly w - 1‖ := Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re, abs_le] at hre
  linarith

private lemma gPoly_ne_zero {w : ℂ} (hw : ‖w‖ ≤ lRd) : gPoly w ≠ 0 := by
  intro h0
  have h := gPoly_re_pos hw
  rw [h0, Complex.zero_re] at h; norm_num at h

private lemma gPoly_slitPlane {w : ℂ} (hw : ‖w‖ ≤ lRd) : gPoly w ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [gPoly_re_pos hw]))

private lemma abs_log_gPoly_im {w : ℂ} (hw : ‖w‖ ≤ lRd) :
    |(Complex.log (gPoly w)).im| ≤ pi / 2 := by
  rw [Complex.log_im, abs_le]
  have hre : 0 < (gPoly w).re := by linarith [gPoly_re_pos hw]
  exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)).le,
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)).le⟩

private lemma contDiff_gPoly {n : WithTop ℕ∞} : ContDiff ℂ n gPoly := by
  unfold gPoly
  refine ContDiff.div_const (ContDiff.sum fun m _ => ?_) _
  exact contDiff_const.mul (contDiff_id.pow m)

private noncomputable def hRd (τ : ℝ) : ℝ := (1 - τ / 2) * lRd

private lemma homRad_bounds {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    lRd / 2 ≤ hRd τ ∧ hRd τ ≤ lRd := by
  unfold hRd
  have hpos := loopRad_pos
  exact ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩

private noncomputable def hBp (τ : ℝ) : ℂ :=
  ((τ / 4 : ℝ) : ℂ) * Complex.exp (I * (pi / 12))

private noncomputable def hE0 (τ : ℝ) : ℂ :=
  1 - (hRd τ : ℂ) * Complex.exp (I * (-(τ * aSh) : ℝ))

private noncomputable def hE1 (τ : ℝ) : ℂ :=
  x12 * (1 - (hRd τ : ℂ) * Complex.exp (I * ((τ * aSh) : ℝ)))

private lemma norm_one_sub_rad_exp {r φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ lRd)
    (hφ : |φ| ≤ aSh) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (I * (φ : ℂ))‖ ≤ 1 - r / 2 := by
  have hcos : (9 : ℝ) / 10 ≤ Real.cos φ := by
    have h1 : 1 - φ ^ 2 / 2 ≤ Real.cos φ := by
      have hc2 := Real.cos_two_mul (φ / 2)
      have hsc := Real.sin_sq_add_cos_sq (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at hc2
      have hsq : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
      linarith
    have h2 : φ ^ 2 ≤ aSh ^ 2 := by
      have ha : |aSh| = aSh := abs_of_pos (by unfold aSh; norm_num)
      exact sq_le_sq.mpr (by rwa [ha])
    unfold aSh at h2; linarith
  have hr_small : r ≤ (1 : ℝ) / 100 := le_trans hr1 (by unfold lRd; norm_num)
  have hnsq : Complex.normSq ((1 : ℂ) - (r : ℂ) * Complex.exp (I * (φ : ℂ))) =
      1 - 2 * r * Real.cos φ + r ^ 2 := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im,
      Complex.one_im, Complex.mul_im, Complex.add_im]
    have hsc := Real.sin_sq_add_cos_sq φ
    nlinarith
  have hle : Complex.normSq ((1 : ℂ) - (r : ℂ) * Complex.exp (I * (φ : ℂ))) ≤
      (1 - r / 2) ^ 2 := by
    rw [hnsq]; nlinarith
  rw [Complex.norm_def]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hle⟩

private lemma norm_homSeg_le {τ u : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖hBp τ‖ ≤ 1 - hRd τ / 2 ∧
    ‖hE0 τ‖ ≤ 1 - hRd τ / 2 ∧
    ‖hE1 τ‖ ≤ 1 - hRd τ / 2 ∧
    ∀ p q : ℂ, ‖p‖ ≤ 1 - hRd τ / 2 → ‖q‖ ≤ 1 - hRd τ / 2 →
      ‖((1 - u : ℝ) : ℂ) * p + (u : ℂ) * q‖ ≤ 1 - hRd τ / 2 := by
  have hrb := homRad_bounds hτ
  have hr0 : 0 ≤ hRd τ := by linarith [loopRad_pos, hrb.1]
  have hr_small : hRd τ ≤ (1 : ℝ) / 100 := le_trans hrb.2 (by unfold lRd; norm_num)
  have hφ : |τ * aSh| ≤ aSh := by
    rw [abs_of_nonneg (mul_nonneg hτ.1 (by unfold aSh; norm_num))]
    exact mul_le_of_le_one_left (by unfold aSh; norm_num) hτ.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hBp
    rw [norm_mul, Complex.norm_real,
      show I * (pi / 12 : ℂ) = ((pi / 12 : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith [hτ.1])]
    linarith [hτ.2]
  · unfold hE0
    exact norm_one_sub_rad_exp hr0 hrb.2 (by rwa [abs_neg])
  · unfold hE1
    rw [norm_mul, show ‖x12‖ = 1 by
      rw [x12, show I * (pi / 6 : ℂ) = ((pi / 6 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_mul]
    exact norm_one_sub_rad_exp hr0 hrb.2 hφ
  · intro p q hp hq
    calc ‖((1 - u : ℝ) : ℂ) * p + (u : ℂ) * q‖
        ≤ ‖((1 - u : ℝ) : ℂ) * p‖ + ‖(u : ℂ) * q‖ := norm_add_le _ _
      _ = (1 - u) * ‖p‖ + u * ‖q‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hu.2]), Real.norm_of_nonneg hu.1]
      _ ≤ (1 - u) * (1 - hRd τ / 2) + u * (1 - hRd τ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by linarith [hu.2]))
            (mul_le_mul_of_nonneg_left hq hu.1)
      _ = 1 - hRd τ / 2 := by ring

private noncomputable def hLp (τ s : ℝ) : ℂ :=
  if s ≤ 1 / 6 then
    let u := 6 * s
    ((1 - u : ℝ) : ℂ) * hBp τ + (u : ℂ) * hE0 τ
  else if s ≤ 2 / 6 then
    let u := 6 * s - 1
    1 - (hRd τ : ℂ) * Complex.exp (I * ((-(τ * aSh) + 2 * pi * u : ℝ) : ℂ))
  else if s ≤ 3 / 6 then
    let u := 6 * s - 2
    ((1 - u : ℝ) : ℂ) * hE0 τ + (u : ℂ) * hBp τ
  else if s ≤ 4 / 6 then
    let u := 6 * s - 3
    ((1 - u : ℝ) : ℂ) * hBp τ + (u : ℂ) * hE1 τ
  else if s ≤ 5 / 6 then
    let u := 6 * s - 4
    x12 * (1 - (hRd τ : ℂ) *
      Complex.exp (I * ((τ * aSh - 2 * pi * u : ℝ) : ℂ)))
  else
    let u := 6 * s - 5
    ((1 - u : ℝ) : ℂ) * hE1 τ + (u : ℂ) * hBp τ

private noncomputable def hLog (τ s : ℝ) : ℂ :=
  if s ≤ 1 / 6 then
    Complex.log (1 - (hLp τ s) ^ 12)
  else if s ≤ 2 / 6 then
    let u := 6 * s - 1
    let φ : ℝ := -(τ * aSh) + 2 * pi * u
    let w : ℂ := (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))
    (Real.log (12 * hRd τ) : ℂ) + I * (φ : ℂ) + Complex.log (gPoly w)
  else if s ≤ 3 / 6 then
    Complex.log (1 - (hLp τ s) ^ 12) + I * (2 * pi : ℝ)
  else if s ≤ 4 / 6 then
    Complex.log (1 - (hLp τ s) ^ 12) + I * (2 * pi : ℝ)
  else if s ≤ 5 / 6 then
    let u := 6 * s - 4
    let φ : ℝ := τ * aSh - 2 * pi * u
    let w : ℂ := (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))
    (Real.log (12 * hRd τ) : ℂ) + I * ((φ + 2 * pi : ℝ) : ℂ) +
      Complex.log (gPoly w)
  else
    Complex.log (1 - (hLp τ s) ^ 12)

private lemma log_circle_seam {r φ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ lRd)
    (hφ : |φ| ≤ aSh) :
    let w : ℂ := (r : ℂ) * Complex.exp (I * (φ : ℂ))
    Complex.log (1 - (1 - w) ^ 12) =
      (Real.log (12 * r) : ℂ) + I * (φ : ℂ) + Complex.log (gPoly w) := by
  intro w
  have hw : ‖w‖ ≤ lRd := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hexp : Complex.exp ((Real.log (12 * r) : ℂ) + I * (φ : ℂ) +
      Complex.log (gPoly w)) = 1 - (1 - w) ^ 12 := by
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by linarith), Complex.exp_log (gPoly_ne_zero hw), one_sub_pow12_eq]
    simp only [w]; push_cast; ring
  have him : (((Real.log (12 * r) : ℂ) + I * (φ : ℂ) +
      Complex.log (gPoly w)).im) ∈ Ioc (-pi) pi := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul]
    have hg := abs_log_gPoly_im hw
    rw [abs_le] at hφ hg
    have hpi : (3 : ℝ) < pi := Real.pi_gt_three
    unfold aSh at hφ
    exact ⟨by linarith, by linarith⟩
  have hne : 1 - (1 - w) ^ 12 ≠ 0 := by
    rw [← hexp]; exact Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp.trans (Complex.exp_log hne).symm)
  have hki : (↑(Real.log (12 * r)) + I * ↑φ + Complex.log (gPoly w)).im =
      (Complex.log (1 - (1 - w) ^ 12)).im + (k : ℝ) * (2 * pi) := by
    have h0 := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] at h0 ⊢
    linarith
  have hlt : -pi < (Complex.log (1 - (1 - w) ^ 12)).im :=
    (Complex.log_im _) ▸ Complex.neg_pi_lt_arg _
  have hle : (Complex.log (1 - (1 - w) ^ 12)).im ≤ pi :=
    (Complex.log_im _) ▸ Complex.arg_le_pi _
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith [him.1, Real.pi_pos])
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 1 by nlinarith [him.2, Real.pi_pos])
  have hk0 : k = 0 := by omega
  rw [hk0] at hk; simpa using hk.symm

private lemma paste_six_segs {f : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)} (hD : IsClosed D)
    (h1 : ContinuousOn f (D ∩ {p | p.2 ≤ 1 / 6}))
    (h2 : ContinuousOn f (D ∩ {p | 1 / 6 ≤ p.2 ∧ p.2 ≤ 2 / 6}))
    (h3 : ContinuousOn f (D ∩ {p | 2 / 6 ≤ p.2 ∧ p.2 ≤ 3 / 6}))
    (h4 : ContinuousOn f (D ∩ {p | 3 / 6 ≤ p.2 ∧ p.2 ≤ 4 / 6}))
    (h5 : ContinuousOn f (D ∩ {p | 4 / 6 ≤ p.2 ∧ p.2 ≤ 5 / 6}))
    (h6 : ContinuousOn f (D ∩ {p | 5 / 6 ≤ p.2})) :
    ContinuousOn f D := by
  have step : ∀ {A B : Set (ℝ × ℝ)}, IsClosed A → IsClosed B →
      ContinuousOn f (D ∩ A) → ContinuousOn f (D ∩ B) → ContinuousOn f (D ∩ (A ∪ B)) :=
    fun hA hB cA cB => by
      rw [Set.inter_union_distrib_left]; exact cA.union_of_isClosed cB (hD.inter hA) (hD.inter hB)
  have c1 : IsClosed {p : ℝ × ℝ | p.2 ≤ 1 / 6} := isClosed_le continuous_snd continuous_const
  have c2 : IsClosed {p : ℝ × ℝ | 1 / 6 ≤ p.2 ∧ p.2 ≤ 2 / 6} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd
      continuous_const)
  have c3 : IsClosed {p : ℝ × ℝ | 2 / 6 ≤ p.2 ∧ p.2 ≤ 3 / 6} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd
      continuous_const)
  have c4 : IsClosed {p : ℝ × ℝ | 3 / 6 ≤ p.2 ∧ p.2 ≤ 4 / 6} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd
      continuous_const)
  have c5 : IsClosed {p : ℝ × ℝ | 4 / 6 ≤ p.2 ∧ p.2 ≤ 5 / 6} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd
      continuous_const)
  have c6 : IsClosed {p : ℝ × ℝ | 5 / 6 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have u2 := step c1 c2 h1 h2
  have u3 := step (c1.union c2) c3 u2 h3
  have u4 := step ((c1.union c2).union c3) c4 u3 h4
  have u5 := step (((c1.union c2).union c3).union c4) c5 u4 h5
  have u6 := step ((((c1.union c2).union c3).union c4).union c5) c6 u5 h6
  refine u6.mono fun ⟨τ, s⟩ hm => ⟨hm, ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases a : s ≤ 1 / 6
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a))))
  · by_cases b : s ≤ 2 / 6
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨le_of_not_ge a, b⟩))))
    · by_cases c : s ≤ 3 / 6
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨le_of_not_ge b, c⟩)))
      · by_cases d : s ≤ 4 / 6
        · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge c, d⟩))
        · by_cases e : s ≤ 5 / 6
          · exact Or.inl (Or.inr ⟨le_of_not_ge d, e⟩)
          · exact Or.inr (le_of_not_ge e)

private lemma exp_add_two_pi_I_phase (φ : ℝ) :
    Complex.exp (I * ((φ + 2 * pi : ℝ) : ℂ)) =
      Complex.exp (I * (φ : ℂ)) := by
  rw [show I * ((φ + 2 * pi : ℝ) : ℂ) =
      I * (φ : ℂ) + 2 * pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_sub_two_pi_I_phase (φ : ℝ) :
    Complex.exp (I * ((φ - 2 * pi : ℝ) : ℂ)) =
      Complex.exp (I * (φ : ℂ)) := by
  rw [show I * ((φ - 2 * pi : ℝ) : ℂ) =
      I * (φ : ℂ) - 2 * pi * I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private lemma homLoop0_cont :
    ContinuousOn (Function.uncurry hLp) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hbp : Continuous hBp := by unfold hBp; fun_prop
  have hr : Continuous hRd := by unfold hRd; fun_prop
  have he0 : Continuous hE0 := by
    unfold hE0
    exact continuous_const.sub ((Complex.continuous_ofReal.comp hr).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))))
  have he1 : Continuous hE1 := by
    unfold hE1
    exact continuous_const.mul (continuous_const.sub ((Complex.continuous_ofReal.comp hr).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))))
  have hlin : ∀ (f g : ℝ → ℂ) (a : ℝ), Continuous f → Continuous g →
      Continuous (fun p : ℝ × ℝ =>
        ((1 - (6 * p.2 - a) : ℝ) : ℂ) * f p.1 + ((6 * p.2 - a : ℝ) : ℂ) * g p.1) :=
    fun f g a hf hg =>
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul (hf.comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul (hg.comp continuous_fst))
  have hc1 : Continuous (fun p : ℝ × ℝ =>
      (1 : ℂ) - (hRd p.1 : ℂ) * Complex.exp (I *
        ((-(p.1 * aSh) + 2 * pi * (6 * p.2 - 1) : ℝ) : ℂ))) :=
    continuous_const.sub (((Complex.continuous_ofReal.comp (hr.comp continuous_fst))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))))
  have hc4 : Continuous (fun p : ℝ × ℝ =>
      x12 * ((1 : ℂ) - (hRd p.1 : ℂ) * Complex.exp (I *
        ((p.1 * aSh - 2 * pi * (6 * p.2 - 4) : ℝ) : ℂ)))) :=
    continuous_const.mul (continuous_const.sub
      (((Complex.continuous_ofReal.comp (hr.comp continuous_fst))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))))
  refine paste_six_segs (isClosed_Icc.prod isClosed_Icc) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hlin _ _ 0 hbp he0).continuousOn.congr fun ⟨τ, s⟩ ⟨_, hs⟩ => by
      simp only [Function.uncurry, hLp, show s ≤ 1 / 6 from hs, ↓reduceIte, sub_zero]
  · refine hc1.continuousOn.congr fun ⟨τ, s⟩ ⟨_, h1, h2⟩ => ?_
    dsimp only at h1 h2
    by_cases hs : s ≤ 1 / 6
    · have := le_antisymm hs h1; subst this
      simp only [Function.uncurry, hLp, le_refl, ↓reduceIte, hE0]
      norm_num
    · simp only [Function.uncurry, hLp, hs, h2, ↓reduceIte]
  · refine (hlin _ _ 2 he0 hbp).continuousOn.congr fun ⟨τ, s⟩ ⟨_, h1, h2⟩ => ?_
    dsimp only at h1 h2
    have n1 : ¬(s ≤ 1 / 6) := by linarith
    by_cases hs : s ≤ 2 / 6
    · have := le_antisymm hs h1; subst this
      simp only [Function.uncurry, hLp, n1, le_refl, ↓reduceIte, hE0,
        show (6 : ℝ) * (2 / 6) - 1 = 1 by norm_num, show (6 : ℝ) * (2 / 6) - 2 = 0 by norm_num,
        mul_one, exp_add_two_pi_I_phase, sub_zero, Complex.ofReal_one, one_mul,
        Complex.ofReal_zero, zero_mul, add_zero]
    · simp only [Function.uncurry, hLp, n1, hs, h2, ↓reduceIte]
  · refine (hlin _ _ 3 hbp he1).continuousOn.congr fun ⟨τ, s⟩ ⟨_, h1, h2⟩ => ?_
    dsimp only at h1 h2
    have n1 : ¬(s ≤ 1 / 6) := by linarith
    have n2 : ¬(s ≤ 2 / 6) := by linarith
    by_cases hs : s ≤ 3 / 6
    · have := le_antisymm hs h1; subst this
      simp only [Function.uncurry, hLp, n1, n2, le_refl, ↓reduceIte]; norm_num
    · simp only [Function.uncurry, hLp, n1, n2, hs, h2, ↓reduceIte]
  · refine hc4.continuousOn.congr fun ⟨τ, s⟩ ⟨_, h1, h2⟩ => ?_
    dsimp only at h1 h2
    have n1 : ¬(s ≤ 1 / 6) := by linarith
    have n2 : ¬(s ≤ 2 / 6) := by linarith
    have n3 : ¬(s ≤ 3 / 6) := by linarith
    by_cases hs : s ≤ 4 / 6
    · have := le_antisymm hs h1; subst this
      simp only [Function.uncurry, hLp, n1, n2, n3, le_refl, ↓reduceIte, hE1,
        show (6 : ℝ) * (4 / 6) - 3 = 1 by norm_num, show (6 : ℝ) * (4 / 6) - 4 = 0 by norm_num,
        sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
        mul_zero, sub_zero]
    · simp only [Function.uncurry, hLp, n1, n2, n3, hs, h2, ↓reduceIte]
  · refine (hlin _ _ 5 he1 hbp).continuousOn.congr fun ⟨τ, s⟩ ⟨_, h1⟩ => ?_
    replace h1 : 5 / 6 ≤ s := h1
    have n1 : ¬(s ≤ 1 / 6) := by linarith
    have n2 : ¬(s ≤ 2 / 6) := by linarith
    have n3 : ¬(s ≤ 3 / 6) := by linarith
    have n4 : ¬(s ≤ 4 / 6) := by linarith
    by_cases hs : s ≤ 5 / 6
    · have := le_antisymm hs h1; subst this
      simp only [Function.uncurry, hLp, n1, n2, n3, n4, le_refl, ↓reduceIte, hE1,
        show (6 : ℝ) * (5 / 6) - 4 = 1 by norm_num, show (6 : ℝ) * (5 / 6) - 5 = 0 by norm_num,
        mul_one, exp_sub_two_pi_I_phase, sub_zero, Complex.ofReal_one, one_mul,
        Complex.ofReal_zero, zero_mul, add_zero]
    · simp only [Function.uncurry, hLp, n1, n2, n3, n4, hs, ↓reduceIte]

private lemma homLoop0_closed {τ : ℝ} : hLp τ 0 = hLp τ 1 := by
  simp only [hLp]; norm_num

private lemma homLoop0_one_sub_pow12_re {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hseg : s ≤ 1 / 6 ∨ (2 / 6 ≤ s ∧ s ≤ 4 / 6) ∨ 5 / 6 ≤ s) :
    lRd / 4 ≤ (1 - (hLp τ s) ^ 12).re := by
  have hrb := homRad_bounds hτ
  have hnorm : ‖hLp τ s‖ ≤ 1 - hRd τ / 2 := by
    unfold hLp
    by_cases h1 : s ≤ 1 / 6
    · simp only [h1, ↓reduceIte]
      exact (norm_homSeg_le hτ ⟨by linarith [hs.1], by linarith⟩).2.2.2 _ _
        (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).1 (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).2.1
    · by_cases h2 : s ≤ 2 / 6
      · have hs2 : s = 2 / 6 := by
          rcases hseg with h | ⟨h, _⟩ | h <;> linarith
        subst hs2; simp only [h1, le_refl, ↓reduceIte]
        rw [show (6 : ℝ) * (2 / 6) - 1 = 1 by norm_num, mul_one, exp_add_two_pi_I_phase]
        exact (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).2.1
      · by_cases h3 : s ≤ 3 / 6
        · simp only [h1, h2, h3, ↓reduceIte]
          have hu : 6 * s - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          exact (norm_homSeg_le hτ hu).2.2.2 _ _
            (norm_homSeg_le hτ hu).2.1 (norm_homSeg_le hτ hu).1
        · by_cases h4 : s ≤ 4 / 6
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            have hu : 6 * s - 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
            exact (norm_homSeg_le hτ hu).2.2.2 _ _
              (norm_homSeg_le hτ hu).1 (norm_homSeg_le hτ hu).2.2.1
          · by_cases h5 : s ≤ 5 / 6
            · have hs5 : s = 5 / 6 := by
                rcases hseg with h | ⟨_, h⟩ | h <;> linarith
              subst hs5; simp only [h1, h2, h3, h4, le_refl, ↓reduceIte]
              rw [show (6 : ℝ) * (5 / 6) - 4 = 1 by norm_num, mul_one, exp_sub_two_pi_I_phase]
              exact (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).2.2.1
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
              have hu : 6 * s - 5 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
              exact (norm_homSeg_le hτ hu).2.2.2 _ _
                (norm_homSeg_le hτ hu).2.2.1 (norm_homSeg_le hτ hu).1
  have hp12 : ‖(hLp τ s) ^ 12‖ ≤ 1 - hRd τ / 2 := by
    rw [norm_pow]
    have hle1 : ‖hLp τ s‖ ≤ 1 := by linarith [loopRad_pos, hrb.1]
    exact le_trans (pow_le_of_le_one (norm_nonneg _) hle1 (by norm_num)) hnorm
  have hre : ((hLp τ s) ^ 12).re ≤ ‖(hLp τ s) ^ 12‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith [hrb.1]

private lemma homLoop0_one_sub_pow12_norm {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    lRd / 4 ≤ ‖1 - (hLp τ s) ^ 12‖ := by
  by_cases hseg : s ≤ 1 / 6 ∨ (2 / 6 ≤ s ∧ s ≤ 4 / 6) ∨ 5 / 6 ≤ s
  · exact le_trans (homLoop0_one_sub_pow12_re hτ hs hseg)
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  · have hrb := homRad_bounds hτ
    have hr0 : 0 ≤ hRd τ := by linarith [loopRad_pos, hrb.1]
    have hcirc : ∀ φ : ℝ,
        lRd / 4 ≤ ‖1 - (1 - (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))) ^ 12‖ := by
      intro φ
      set w : ℂ := (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))
      have hwn : ‖w‖ = hRd τ := by
        simp [w, Complex.norm_real, Real.norm_of_nonneg hr0,
          mul_comm I, Complex.norm_exp_ofReal_mul_I]
      have hgw : (99 : ℝ) / 100 ≤ ‖gPoly w‖ :=
        le_trans (gPoly_re_pos (hwn ▸ hrb.2))
          (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      rw [one_sub_pow12_eq, norm_mul, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num, hwn]
      nlinarith [hrb.1, loopRad_pos]
    unfold hLp
    by_cases h1 : s ≤ 1 / 6
    · exact absurd (Or.inl h1) hseg
    · by_cases h2 : s ≤ 2 / 6
      · simp only [h1, h2, ↓reduceIte]; exact hcirc _
      · by_cases h4 : s ≤ 4 / 6
        · exact absurd (Or.inr (Or.inl ⟨by linarith, h4⟩)) hseg
        · by_cases h5 : s ≤ 5 / 6
          · have h3 : ¬(s ≤ 3 / 6) := by linarith
            simp only [h1, h2, h3, h4, h5, ↓reduceIte, mul_pow, xi12_pow_twelve, one_mul]
            exact hcirc _
          · exact absurd (Or.inr (Or.inr (by linarith))) hseg

private lemma homLogNegC0_exp {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Complex.exp (hLog τ s) = 1 - (hLp τ s) ^ 12 := by
  have hne : 1 - (hLp τ s) ^ 12 ≠ 0 := by
    intro h0
    have h := homLoop0_one_sub_pow12_norm hτ hs
    rw [h0, norm_zero] at h; linarith [loopRad_pos]
  have hrb := homRad_bounds hτ
  have hrpos : 0 < hRd τ := by linarith [loopRad_pos, hrb.1]
  have hcirc : ∀ φ : ℝ,
      let w : ℂ := (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))
      Complex.exp ((Real.log (12 * hRd τ) : ℂ) + I * (φ : ℂ) +
        Complex.log (gPoly w)) = 1 - (1 - w) ^ 12 := by
    intro φ w
    have hw : ‖w‖ ≤ lRd := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrb.2
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by linarith), Complex.exp_log (gPoly_ne_zero hw), one_sub_pow12_eq]
    simp only [w]; push_cast; ring
  unfold hLog
  by_cases h1 : s ≤ 1 / 6
  · simp only [h1, ↓reduceIte]; exact Complex.exp_log hne
  · by_cases h2 : s ≤ 2 / 6
    · simp only [h1, h2, ↓reduceIte, hLp]; exact hcirc _
    · by_cases h3 : s ≤ 3 / 6
      · simp only [h1, h2, h3, ↓reduceIte, Complex.exp_add, Complex.exp_log hne,
          mul_comm I, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I, mul_one]
      · by_cases h4 : s ≤ 4 / 6
        · simp only [h1, h2, h3, h4, ↓reduceIte, Complex.exp_add, Complex.exp_log hne,
            mul_comm I, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
        · by_cases h5 : s ≤ 5 / 6
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            have hex : I *
                (((τ * aSh - 2 * pi * (6 * s - 4) + 2 * pi : ℝ) : ℂ)) =
                I * (((τ * aSh - 2 * pi * (6 * s - 4) : ℝ) : ℂ)) +
                  2 * pi * I := by push_cast; ring
            rw [add_right_comm, hex, ← add_assoc, Complex.exp_add, Complex.exp_two_pi_mul_I,
              mul_one, add_right_comm]
            simp only [hLp, h1, h2, h3, h4, h5, ↓reduceIte, mul_pow, xi12_pow_twelve, one_mul]
            exact hcirc _
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; exact Complex.exp_log hne

private lemma homLogNegC0_closed {τ : ℝ} : hLog τ 0 = hLog τ 1 := by
  simp only [hLog, show (0 : ℝ) ≤ 1 / 6 by norm_num, ↓reduceIte,
    show ¬((1 : ℝ) ≤ 1 / 6) by norm_num, show ¬((1 : ℝ) ≤ 2 / 6) by norm_num,
    show ¬((1 : ℝ) ≤ 3 / 6) by norm_num, show ¬((1 : ℝ) ≤ 4 / 6) by norm_num,
    show ¬((1 : ℝ) ≤ 5 / 6) by norm_num, homLoop0_closed]

private lemma homLogNegC0_cont :
    ContinuousOn (Function.uncurry hLog) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hlogSeg : ∀ S : Set (ℝ × ℝ), S ⊆ Icc 0 1 ×ˢ Icc 0 1 →
      (∀ p ∈ S, p.2 ≤ 1 / 6 ∨ (2 / 6 ≤ p.2 ∧ p.2 ≤ 4 / 6) ∨ 5 / 6 ≤ p.2) →
      ContinuousOn (fun p : ℝ × ℝ => Complex.log (1 - (hLp p.1 p.2) ^ 12)) S := by
    intro S hS hseg
    refine ContinuousOn.clog (continuousOn_const.sub ((homLoop0_cont.mono hS).pow 12)) ?_
    intro p hp
    exact Complex.mem_slitPlane_iff.mpr (Or.inl
      (lt_of_lt_of_le (by linarith [loopRad_pos])
        (homLoop0_one_sub_pow12_re (hS hp).1 (hS hp).2 (hseg p hp))))
  have hcircCont : ∀ (φfn : ℝ × ℝ → ℝ) (off : ℝ), Continuous φfn →
      ContinuousOn (fun p : ℝ × ℝ =>
        let φ := φfn p
        let w : ℂ := (hRd p.1 : ℂ) * Complex.exp (I * (φ : ℂ))
        (Real.log (12 * hRd p.1) : ℂ) + I * ((φ + off : ℝ) : ℂ) +
          Complex.log (gPoly w)) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro φfn off hφ
    have hr : Continuous hRd := by unfold hRd; fun_prop
    have hw : Continuous (fun p : ℝ × ℝ =>
        (hRd p.1 : ℂ) * Complex.exp (I * ((φfn p : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hφ)))
    have hrl : ContinuousOn (fun p : ℝ × ℝ => (Real.log (12 * hRd p.1) : ℂ))
        (Icc 0 1 ×ˢ Icc 0 1) := by
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log ?_ ?_)
      · exact (continuous_const.mul (hr.comp continuous_fst)).continuousOn
      · intro p hp; linarith [(homRad_bounds hp.1).1, loopRad_pos]
    have hmid : Continuous (fun p : ℝ × ℝ => I * ((φfn p + off : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (hφ.add continuous_const))
    have hgl : ContinuousOn (fun p : ℝ × ℝ =>
        Complex.log (gPoly ((hRd p.1 : ℂ) * Complex.exp (I * ((φfn p : ℝ) : ℂ)))))
        (Icc 0 1 ×ˢ Icc 0 1) := by
      refine ContinuousOn.clog ((contDiff_gPoly (n :=
        1)).continuous.comp hw).continuousOn fun p hp => ?_
      refine gPoly_slitPlane ?_
      have hrb := homRad_bounds hp.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [loopRad_pos, hrb.1]),
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrb.2
    exact (hrl.add hmid.continuousOn).add hgl
  have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, |τ * aSh| ≤ aSh := fun τ hτ => by
    rw [abs_of_nonneg (mul_nonneg hτ.1 (by unfold aSh; norm_num))]
    exact mul_le_of_le_one_left (by unfold aSh; norm_num) hτ.2
  let D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have h1 : ContinuousOn (Function.uncurry hLog) (D ∩ {p | p.2 ≤ 1 / 6}) :=
    (hlogSeg _ Set.inter_subset_left fun _ h => Or.inl h.2).congr fun p hp => by
      have hs : p.2 ≤ 1 / 6 := hp.2
      simp only [Function.uncurry, hLog, hs, ↓reduceIte]
  have h2 : ContinuousOn (Function.uncurry hLog) (D ∩ {p | 1 / 6 ≤ p.2 ∧ p.2 ≤ 2 / 6}) := by
    refine ((hcircCont (fun p => -(p.1 * aSh) + 2 * pi * (6 * p.2 - 1)) 0
      (by fun_prop)).mono Set.inter_subset_left).congr fun ⟨τ, s⟩ ⟨hD, hs1, hs2⟩ => ?_
    dsimp only at hs1 hs2
    simp only [Function.uncurry, hLog, add_zero]
    by_cases he : s ≤ 1 / 6
    · have hs : s = 1 / 6 := le_antisymm he hs1
      subst hs
      have hl : hLp τ (1 / 6) =
          1 - (hRd τ : ℂ) * Complex.exp (I * ((-(τ * aSh) : ℝ) : ℂ)) := by
        simp only [hLp, le_refl, ↓reduceIte, hE0,
          show (6 : ℝ) * (1 / 6) = 1 by norm_num, sub_self, Complex.ofReal_zero, zero_mul,
          zero_add, Complex.ofReal_one, one_mul]
      simp only [le_refl, ↓reduceIte, hl, show (6 : ℝ) * (1 / 6) - 1 = 0 by norm_num,
        mul_zero, add_zero]
      have hrb := homRad_bounds hD.1
      exact log_circle_seam (by linarith [loopRad_pos, hrb.1]) hrb.2
        (by rw [abs_neg]; exact hφ_bd τ hD.1)
    · simp only [he, hs2, ↓reduceIte]
  have h3 : ContinuousOn (Function.uncurry hLog) (D ∩ {p | 2 / 6 ≤ p.2 ∧ p.2 ≤ 4 / 6}) := by
    refine (((hlogSeg _ Set.inter_subset_left fun _ h => Or.inr (Or.inl h.2)).add
      (continuousOn_const (c := I * ((2 * pi : ℝ) : ℂ)))).congr
      fun ⟨τ, s⟩ ⟨hD, hs1, hs2⟩ => ?_)
    simp only [Function.uncurry, hLog, show ¬(s ≤ 1 / 6) by linarith, ↓reduceIte]
    by_cases he : s ≤ 2 / 6
    · have hs : s = 2 / 6 := le_antisymm he hs1
      subst hs; simp only [le_refl, ↓reduceIte]
      have hrb := homRad_bounds hD.1
      have hseam := log_circle_seam (by linarith [loopRad_pos, hrb.1]) hrb.2
        (by rw [abs_neg]; exact hφ_bd τ hD.1)
      have hl : hLp τ (2 / 6) =
          1 - (hRd τ : ℂ) * Complex.exp (I * ((-(τ * aSh) : ℝ) : ℂ)) := by
        simp only [hLp, show ¬((2 : ℝ) / 6 ≤ 1 / 6) by norm_num, le_refl, ↓reduceIte,
          show (6 : ℝ) * (2 / 6) - 1 = 1 by norm_num, mul_one, exp_add_two_pi_I_phase]
      simp only [Pi.add_apply]
      rw [show (6 : ℝ) * (2 / 6) - 1 = 1 by norm_num, mul_one, exp_add_two_pi_I_phase, hl, hseam]
      push_cast; ring
    · by_cases h3' : s ≤ 3 / 6 <;> simp [he, h3', hs2]
  have h4 : ContinuousOn (Function.uncurry hLog) (D ∩ {p | 4 / 6 ≤ p.2 ∧ p.2 ≤ 5 / 6}) := by
    refine ((hcircCont (fun p => p.1 * aSh - 2 * pi * (6 * p.2 - 4)) (2 * pi)
      (by fun_prop)).mono Set.inter_subset_left).congr fun ⟨τ, s⟩ ⟨hD, hs1, hs2⟩ => ?_
    simp only [Function.uncurry, hLog, show ¬(s ≤ 1 / 6) by linarith,
      show ¬(s ≤ 2 / 6) by linarith, show ¬(s ≤ 3 / 6) by linarith, ↓reduceIte]
    by_cases he : s ≤ 4 / 6
    · have hs : s = 4 / 6 := le_antisymm he hs1
      subst hs; simp only [le_refl, ↓reduceIte]
      have hrb := homRad_bounds hD.1
      have hseam := log_circle_seam (by linarith [loopRad_pos, hrb.1]) hrb.2 (hφ_bd τ hD.1)
      have hl : (hLp τ (4 / 6)) ^ 12 =
          (1 - (hRd τ : ℂ) * Complex.exp (I * ((τ * aSh : ℝ) : ℂ))) ^ 12 := by
        simp only [hLp, show ¬((4 : ℝ) / 6 ≤ 1 / 6) by norm_num,
          show ¬((4 : ℝ) / 6 ≤ 2 / 6) by norm_num, show ¬((4 : ℝ) / 6 ≤ 3 / 6) by norm_num,
          le_refl, ↓reduceIte, hE1, show (6 : ℝ) * (4 / 6) - 3 = 1 by norm_num,
          sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
        rw [mul_pow, xi12_pow_twelve, one_mul]
      rw [show (6 : ℝ) * (4 / 6) - 4 = 0 by norm_num, mul_zero, sub_zero, hl, hseam]
      push_cast; ring
    · simp [he, hs2]
  have h5 : ContinuousOn (Function.uncurry hLog) (D ∩ {p | 5 / 6 ≤ p.2}) := by
    refine (hlogSeg _ Set.inter_subset_left fun _ h => Or.inr (Or.inr h.2)).congr
      fun ⟨τ, s⟩ ⟨hD, hs1⟩ => ?_
    replace hs1 : 5 / 6 ≤ s := hs1
    simp only [Function.uncurry, hLog, show ¬(s ≤ 1 / 6) by linarith,
      show ¬(s ≤ 2 / 6) by linarith, show ¬(s ≤ 3 / 6) by linarith,
      show ¬(s ≤ 4 / 6) by linarith, ↓reduceIte]
    by_cases he : s ≤ 5 / 6
    · have hs : s = 5 / 6 := le_antisymm he hs1
      subst hs; simp only [le_refl, ↓reduceIte]
      have hrb := homRad_bounds hD.1
      have hseam := log_circle_seam (by linarith [loopRad_pos, hrb.1]) hrb.2 (hφ_bd τ hD.1)
      have hl : (hLp τ (5 / 6)) ^ 12 =
          (1 - (hRd τ : ℂ) * Complex.exp (I * ((τ * aSh : ℝ) : ℂ))) ^ 12 := by
        simp only [hLp, show ¬((5 : ℝ) / 6 ≤ 1 / 6) by norm_num,
          show ¬((5 : ℝ) / 6 ≤ 2 / 6) by norm_num, show ¬((5 : ℝ) / 6 ≤ 3 / 6) by norm_num,
          show ¬((5 : ℝ) / 6 ≤ 4 / 6) by norm_num, le_refl, ↓reduceIte,
          show (6 : ℝ) * (5 / 6) - 4 = 1 by norm_num, mul_one, exp_sub_two_pi_I_phase]
        rw [mul_pow, xi12_pow_twelve, one_mul]
      rw [show (6 : ℝ) * (5 / 6) - 4 = 1 by norm_num, mul_one, exp_sub_two_pi_I_phase, hl, hseam]
      push_cast; ring
    · simp only [he, ↓reduceIte]
  have paste : ∀ {A B : Set (ℝ × ℝ)}, IsClosed A → IsClosed B →
      ContinuousOn (Function.uncurry hLog) (D ∩ A) →
      ContinuousOn (Function.uncurry hLog) (D ∩ B) →
      ContinuousOn (Function.uncurry hLog) (D ∩ (A ∪ B)) := by
    intro A B hA hB hcA hcB
    have hDcl : IsClosed D := isClosed_Icc.prod isClosed_Icc
    rw [Set.inter_union_distrib_left]
    exact hcA.union_of_isClosed hcB (hDcl.inter hA) (hDcl.inter hB)
  have h12 := paste (isClosed_le continuous_snd continuous_const)
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) h1 h2
  have h123 := paste ((isClosed_le continuous_snd continuous_const).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) h12 h3
  have h1234 := paste (((isClosed_le continuous_snd continuous_const).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)) h123 h4
  have h12345 := paste ((((isClosed_le continuous_snd continuous_const).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).union
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))
    (isClosed_le continuous_const continuous_snd) h1234 h5
  refine h12345.mono fun ⟨τ, s⟩ hD => ⟨hD, ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases a : s ≤ 1 / 6
  · exact Or.inl (Or.inl (Or.inl (Or.inl a)))
  · by_cases b : s ≤ 2 / 6
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨le_of_not_ge a, b⟩)))
    · by_cases c : s ≤ 4 / 6
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge b, c⟩))
      · by_cases d : s ≤ 5 / 6
        · exact Or.inl (Or.inr ⟨le_of_not_ge c, d⟩)
        · exact Or.inr (le_of_not_ge d)

private noncomputable def lPt : Finset ℝ :=
  {1 / 6, 2 / 6, 3 / 6, 4 / 6, 5 / 6}

private lemma mem_open_seg_of_not_mem_part {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ)) :
    s ∈ Ioo (0 : ℝ) (1 / 6) ∨ s ∈ Ioo (1 / 6 : ℝ) (2 / 6) ∨
    s ∈ Ioo (2 / 6 : ℝ) (3 / 6) ∨ s ∈ Ioo (3 / 6 : ℝ) (4 / 6) ∨
    s ∈ Ioo (4 / 6 : ℝ) (5 / 6) ∨ s ∈ Ioo (5 / 6 : ℝ) 1 := by
  rcases hs with ⟨⟨h0, h1⟩, hnp⟩
  simp only [lPt, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hnp
  rcases hnp with ⟨n1, n2, n3, n4, n5⟩
  rcases lt_or_gt_of_ne n1 with l1 | g1
  · exact Or.inl ⟨h0, l1⟩
  · rcases lt_or_gt_of_ne n2 with l2 | g2
    · exact Or.inr (Or.inl ⟨g1, l2⟩)
    · rcases lt_or_gt_of_ne n3 with l3 | g3
      · exact Or.inr (Or.inr (Or.inl ⟨g2, l3⟩))
      · rcases lt_or_gt_of_ne n4 with l4 | g4
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, l4⟩)))
        · rcases lt_or_gt_of_ne n5 with l5 | g5
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, l5⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g5, h1⟩))))

private lemma contDiffAt_real_clog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 1 f x) (hsl : f x ∈ slitPlane) :
    ContDiffAt ℝ 1 (fun y => Complex.log (f y)) x :=
  ((Complex.contDiffAt_log hsl (n := 1)).restrict_scalars ℝ).comp x hf

private lemma homLoop0_contDiffAt {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ)) :
    ContDiffAt ℝ 1 (hLp τ) s ∧ ContDiffAt ℝ 1 (hLog τ) s := by
  have hrb := homRad_bounds hτ
  have hrpos : 0 < hRd τ := by linarith [loopRad_pos, hrb.1]
  have hlogAt : ∀ {f : ℝ → ℂ}, ContDiffAt ℝ 1 f s → f s = hLp τ s →
      (s ≤ 1 / 6 ∨ (2 / 6 ≤ s ∧ s ≤ 4 / 6) ∨ 5 / 6 ≤ s) →
      ContDiffAt ℝ 1 (fun x => Complex.log (1 - (f x) ^ 12)) s := by
    intro f hf hfs hseg
    have hsub : ContDiffAt ℝ 1 (fun x => (1 : ℂ) - (f x) ^ 12) s :=
      contDiffAt_const.sub (hf.pow 12)
    have hsl : 1 - (f s) ^ 12 ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        rw [hfs]
        exact lt_of_lt_of_le (by linarith [loopRad_pos])
          (homLoop0_one_sub_pow12_re hτ ⟨hs.1.1.le, hs.1.2.le⟩ hseg)))
    exact contDiffAt_real_clog hsub hsl
  have hcircAt : ∀ (a b off : ℝ),
      ContDiffAt ℝ 1 (fun x : ℝ =>
        let φ := a + b * x
        let w : ℂ := (hRd τ : ℂ) * Complex.exp (I * (φ : ℂ))
        (Real.log (12 * hRd τ) : ℂ) + I * ((φ + off : ℝ) : ℂ) +
          Complex.log (gPoly w)) s := by
    intro a b off
    have hw : ContDiff ℝ 1 (fun x : ℝ =>
        (hRd τ : ℂ) * Complex.exp (I * ((a + b * x : ℝ) : ℂ))) :=
      contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (contDiff_const.mul contDiff_id)))))
    have hgw : ContDiffAt ℝ 1 (fun x : ℝ =>
        gPoly ((hRd τ : ℂ) * Complex.exp (I * ((a + b * x : ℝ) : ℂ)))) s :=
      (((contDiff_gPoly (n := 1)).restrict_scalars ℝ).contDiffAt.comp s hw.contDiffAt)
    have hsl : gPoly ((hRd τ : ℂ) * Complex.exp (I * ((a + b * s : ℝ) : ℂ))) ∈
        slitPlane := gPoly_slitPlane (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrb.2)
    have hlin : ContDiff ℝ 1 (fun x : ℝ =>
        (Real.log (12 * hRd τ) : ℂ) + I * ((a + b * x + off : ℝ) : ℂ)) :=
      contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).add contDiff_const)))
    exact hlin.contDiffAt.add (contDiffAt_real_clog hgw hsl)
  have hlinSeg : ∀ (p q a : ℂ) (b : ℝ),
      ContDiff ℝ 1 (fun x : ℝ => ((1 - (6 * x - b) : ℝ) : ℂ) * p +
        ((6 * x - b : ℝ) : ℂ) * q + a) := fun p q a b =>
    (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
        contDiff_const).add
      ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)).add
      contDiff_const
  rcases mem_open_seg_of_not_mem_part hs with h | h | h | h | h | h
  · have hnhd : Iio (1 / 6 : ℝ) ∈ nhds s := Iio_mem_nhds h.2
    have hf := ((hlinSeg (hBp τ) (hE0 τ) 0 0).contDiffAt (x := s))
    have heq : hLp τ =ᶠ[nhds s] fun x =>
        ((1 - (6 * x - 0) : ℝ) : ℂ) * hBp τ + ((6 * x - 0 : ℝ) : ℂ) * hE0 τ + 0 :=
      eventually_of_mem hnhd fun x hx => by
        have hle : x ≤ 1 / 6 := le_of_lt hx
        simp only [hLp, hle, ↓reduceIte, sub_zero, add_zero]
    refine ⟨hf.congr_of_eventuallyEq heq, (hlogAt hf heq.self_of_nhds.symm
      (Or.inl h.2.le)).congr_of_eventuallyEq (eventually_of_mem hnhd fun x hx => ?_)⟩
    have hxle : x ≤ 1 / 6 := le_of_lt hx
    simp only [hLog, hxle, ↓reduceIte, hLp, sub_zero, add_zero]
  · have hnhd : Ioo (1 / 6 : ℝ) (2 / 6) ∈ nhds s := Ioo_mem_nhds h.1 h.2
    have hf : ContDiff ℝ 1 (fun x : ℝ => (1 : ℂ) - (hRd τ : ℂ) *
        Complex.exp (I * ((-(τ * aSh) + 2 * pi * (6 * x - 1) : ℝ) : ℂ))) :=
      contDiff_const.sub (contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (contDiff_const.mul
            ((contDiff_const.mul contDiff_id).sub contDiff_const)))))))
    refine ⟨hf.contDiffAt.congr_of_eventuallyEq (eventually_of_mem hnhd fun x hx => by
        simp only [hLp, not_le.mpr hx.1, hx.2.le, ↓reduceIte]),
      (hcircAt (-(τ * aSh) - 2 * pi) (12 * pi) 0).congr_of_eventuallyEq
        (eventually_of_mem hnhd fun x hx => by
          simp only [hLog, not_le.mpr hx.1, hx.2.le, ↓reduceIte, add_zero]
          have he : -(τ * aSh) - 2 * pi + 12 * pi * x = -(τ * aSh) + 2 * pi * (6 * x - 1) := by ring
          simp only [he])⟩
  · have hnhd : Ioo (2 / 6 : ℝ) (3 / 6) ∈ nhds s := Ioo_mem_nhds h.1 h.2
    have hf := ((hlinSeg (hE0 τ) (hBp τ) 0 2).contDiffAt (x := s))
    have heq : hLp τ =ᶠ[nhds s] fun x =>
        ((1 - (6 * x - 2) : ℝ) : ℂ) * hE0 τ + ((6 * x - 2 : ℝ) : ℂ) * hBp τ + 0 :=
      eventually_of_mem hnhd fun x hx => by
        simp only [hLp, ↓reduceIte, add_zero, show ¬(x ≤ 1 / 6) by linarith [hx.1], not_le.mpr hx.1,
          hx.2.le]
    refine ⟨hf.congr_of_eventuallyEq heq,
      ((hlogAt hf heq.self_of_nhds.symm (Or.inr (Or.inl ⟨h.1.le, by linarith [h.2]⟩))).add
        contDiffAt_const).congr_of_eventuallyEq (eventually_of_mem hnhd fun x hx => by
        simp only [hLog, hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
          not_le.mpr hx.1, hx.2.le, ↓reduceIte, add_zero]; rfl)⟩
  · have hnhd : Ioo (3 / 6 : ℝ) (4 / 6) ∈ nhds s := Ioo_mem_nhds h.1 h.2
    have hf := ((hlinSeg (hBp τ) (hE1 τ) 0 3).contDiffAt (x := s))
    have heq : hLp τ =ᶠ[nhds s] fun x =>
        ((1 - (6 * x - 3) : ℝ) : ℂ) * hBp τ + ((6 * x - 3 : ℝ) : ℂ) * hE1 τ + 0 :=
      eventually_of_mem hnhd fun x hx => by
        simp only [hLp, ↓reduceIte, add_zero, show ¬(x ≤ 1 / 6) by linarith [hx.1],
          show ¬(x ≤ 2 / 6) by linarith [hx.1], not_le.mpr hx.1, hx.2.le]
    refine ⟨hf.congr_of_eventuallyEq heq,
      ((hlogAt hf heq.self_of_nhds.symm (Or.inr (Or.inl ⟨by linarith [h.1], h.2.le⟩))).add
        contDiffAt_const).congr_of_eventuallyEq (eventually_of_mem hnhd fun x hx => by
        simp only [hLog, hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
          show ¬(x ≤ 2 / 6) by linarith [hx.1], not_le.mpr hx.1, hx.2.le, ↓reduceIte, add_zero];
            rfl)⟩
  · have hnhd : Ioo (4 / 6 : ℝ) (5 / 6) ∈ nhds s := Ioo_mem_nhds h.1 h.2
    have hf : ContDiff ℝ 1 (fun x : ℝ => x12 * ((1 : ℂ) - (hRd τ : ℂ) *
        Complex.exp (I * ((τ * aSh - 2 * pi * (6 * x - 4) : ℝ) : ℂ)))) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul
            ((contDiff_const.mul contDiff_id).sub contDiff_const))))))))
    refine ⟨hf.contDiffAt.congr_of_eventuallyEq (eventually_of_mem hnhd fun x hx => by
        simp only [hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
          show ¬(x ≤ 2 / 6) by linarith [hx.1], show ¬(x ≤ 3 / 6) by linarith [hx.1],
          not_le.mpr hx.1, hx.2.le, ↓reduceIte]),
      (hcircAt (τ * aSh + 8 * pi) (-(12 * pi)) (2 * pi)).congr_of_eventuallyEq
        (eventually_of_mem hnhd fun x hx => by
          simp only [hLog, show ¬(x ≤ 1 / 6) by linarith [hx.1],
            show ¬(x ≤ 2 / 6) by linarith [hx.1], show ¬(x ≤ 3 / 6) by linarith [hx.1],
            not_le.mpr hx.1, hx.2.le, ↓reduceIte]
          have he : τ * aSh + 8 * pi + -(12 * pi) * x = τ * aSh - 2 * pi * (6 * x - 4) := by ring
          simp only [he])⟩
  · have hnhd : Ioi (5 / 6 : ℝ) ∈ nhds s := Ioi_mem_nhds h.1
    have hf := ((hlinSeg (hE1 τ) (hBp τ) 0 5).contDiffAt (x := s))
    have heq : hLp τ =ᶠ[nhds s] fun x =>
        ((1 - (6 * x - 5) : ℝ) : ℂ) * hE1 τ + ((6 * x - 5 : ℝ) : ℂ) * hBp τ + 0 :=
      eventually_of_mem hnhd fun x hx => by
        have hx' : 5 / 6 < x := hx
        simp only [hLp, ↓reduceIte, add_zero, show ¬(x ≤ 1 / 6) by linarith, show ¬(x ≤ 2 / 6) by
          linarith,
          show ¬(x ≤ 3 / 6) by linarith, show ¬(x ≤ 4 / 6) by linarith, not_le.mpr hx']
    refine ⟨hf.congr_of_eventuallyEq heq,
      (hlogAt hf heq.self_of_nhds.symm (Or.inr (Or.inr h.1.le))).congr_of_eventuallyEq
        (eventually_of_mem hnhd fun x hx => by
          have hx' : 5 / 6 < x := hx
          simp only [hLog, hLp, show ¬(x ≤ 1 / 6) by linarith,
            show ¬(x ≤ 2 / 6) by linarith, show ¬(x ≤ 3 / 6) by linarith,
            show ¬(x ≤ 4 / 6) by linarith, not_le.mpr hx', ↓reduceIte, add_zero])⟩

private noncomputable def cU (b c : ℂ) : ℂ :=
  (1 + (1 - 4 * b ^ 3 / c ^ 2) ^ ((1 : ℂ) / 2)) / 2

private lemma cardanoU_near_one {b c : ℂ} (hb : ‖b‖ < bR0)
    (hc : lRd / 4 ≤ ‖c‖) :
    ‖4 * b ^ 3 / c ^ 2‖ ≤ (1 : ℝ) / 1000 ∧
    (1 : ℝ) / 2 ≤ (cU b c).re ∧
    cU b c ∈ slitPlane ∧
    cU b c ≠ 0 ∧
    (1 - 4 * b ^ 3 / c ^ 2) ∈ slitPlane ∧
    cU b c * (1 - cU b c) = b ^ 3 / c ^ 2 := by
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by linarith [loopRad_pos]) hc
  have hq : ‖4 * b ^ 3 / c ^ 2‖ ≤ (1 : ℝ) / 1000 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num,
      div_le_iff₀ (sq_pos_of_pos hc_pos)]
    have hb3 : 4 * ‖b‖ ^ 3 ≤ 4 * bR0 ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb.le 3) (by norm_num)
    have hc2 : (lRd / 4) ^ 2 ≤ ‖c‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [loopRad_pos]) hc 2
    linarith [baseRad0_cube_bound,
      div_le_div_of_nonneg_right hc2 (show (0 : ℝ) ≤ 1000 by norm_num)]
  set z : ℂ := 1 - 4 * b ^ 3 / c ^ 2
  have hz_re : (999 : ℝ) / 1000 ≤ z.re := by
    have h1 : |(4 * b ^ 3 / c ^ 2).re| ≤ (1 : ℝ) / 1000 :=
      le_trans (Complex.abs_re_le_norm _) hq
    simp only [z, Complex.sub_re, Complex.one_re]; linarith [(abs_le.mp h1).2]
  have hz_sl : z ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_sl
  have hsq_re : 0 < (z ^ ((1 : ℂ) / 2)).re := by
    rw [Complex.cpow_def_of_ne_zero hz_ne]
    have hexp : Complex.log z * ((1 : ℂ) / 2) =
        ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((Complex.arg z / 2 : ℝ) : ℂ) * I := by
      rw [← Complex.re_add_im (Complex.log _), Complex.log_re, Complex.log_im]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre_eq : (↑(Real.exp (Real.log ‖z‖ / 2)) *
        (↑(Real.cos (z.arg / 2)) + ↑(Real.sin (z.arg / 2)) * I)).re =
        Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre_eq]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have ha1 : -(pi / 2) < Complex.arg z :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith))
    have ha2 : Complex.arg z < pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    constructor <;> linarith
  have hu_re : (1 : ℝ) / 2 ≤ (cU b c).re := by
    simp only [cU, Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    linarith
  have hu_sl : cU b c ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hsq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
    rw [← Complex.cpow_nat_mul, show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring,
      Complex.cpow_one]
  have hid : cU b c * (1 - cU b c) = b ^ 3 / c ^ 2 := by
    change ((1 + z ^ ((1 : ℂ) / 2)) / 2) * (1 - (1 + z ^ ((1 : ℂ) / 2)) / 2) = b ^ 3 / c ^ 2
    linear_combination -(1 / 4 : ℂ) * hsq
  exact ⟨hq, hu_re, hu_sl, Complex.slitPlane_ne_zero hu_sl, hz_sl, hid⟩

private noncomputable def cFlq (b lq : ℂ) (shift : ℕ) : ℂ :=
  (lq + Complex.log (cU b (-Complex.exp lq))) / 3 +
    I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ)

private noncomputable def cRt (b q : ℂ) (j : ℕ) : ℂ :=
  zt3 ^ j * q + b / (zt3 ^ j * q)

private lemma cardano_cubic_factor {b lq : ℂ} (hb : ‖b‖ < bR0)
    (hc : lRd / 4 ≤ ‖Complex.exp lq‖) (shift : ℕ) (x : ℂ) :
    let q := Complex.exp (cFlq b lq shift)
    (x - cRt b q 0) * (x - cRt b q 1) * (x - cRt b q 2) =
      x ^ 3 - 3 * b * x - Complex.exp lq := by
  intro q
  set c : ℂ := -Complex.exp lq
  have hcn : lRd / 4 ≤ ‖c‖ := by simpa [c] using hc
  have hc_ne : c ≠ 0 := fun h0 => by
    have := hcn; rw [h0, norm_zero] at this; linarith [loopRad_pos]
  rcases cardanoU_near_one hb hcn with ⟨_, _, _, hu_ne, _, huid⟩
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq3 : q ^ 3 = (-c) * cU b c := by
    simp only [q, cFlq, ← Complex.exp_nat_mul]
    have hex : (3 : ℕ) * ((lq + Complex.log (cU b c)) / 3 +
        I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ)) =
        lq + Complex.log (cU b c) +
          (shift : ℂ) * (2 * pi * I) := by push_cast; ring
    rw [hex, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, mul_one, Complex.exp_log hu_ne]
    simp [c]
  have hsum_q : q ^ 3 + b ^ 3 / q ^ 3 = -c := by
    have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq_ne
    rw [eq_comm, ← sub_eq_iff_eq_add', eq_div_iff hq3_ne, hq3]
    have h1 : (-c - (-c) * cU b c) * ((-c) * cU b c) =
        c ^ 2 * (cU b c * (1 - cU b c)) := by ring
    rw [h1, huid, mul_div_cancel₀ _ (pow_ne_zero 2 hc_ne)]
  have hz_ne : zt3 ≠ 0 := fun h0 => by
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hinv1 : (zt3 * q)⁻¹ = zt3 ^ 2 * q⁻¹ := by
    rw [mul_inv, show zt3⁻¹ = zt3 ^ 2 from
      mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, ← pow_succ', zeta3_cubed])]
  have hinv2 : (zt3 ^ 2 * q)⁻¹ = zt3 * q⁻¹ := by
    rw [mul_inv, show (zt3 ^ 2)⁻¹ = zt3 from
      mul_left_cancel₀ (pow_ne_zero 2 hz_ne)
        (by rw [mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), ← pow_succ, zeta3_cubed])]
  simp only [cRt, pow_zero, one_mul, pow_one, div_eq_mul_inv, hinv1, hinv2]
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq_ne
  have hq3i : q ^ 3 + b ^ 3 * (q⁻¹) ^ 3 = Complex.exp lq := by
    simpa [c, div_eq_mul_inv, inv_pow] using hsum_q
  have hz3 := zeta3_cubed
  have hzs := zeta3_sum
  have hprod : (x - (q + b * q⁻¹)) * (x - (zt3 * q + b * (zt3 ^ 2 * q⁻¹))) *
      (x - (zt3 ^ 2 * q + b * (zt3 * q⁻¹))) =
      x ^ 3 - 3 * b * x - (q ^ 3 + b ^ 3 * (q⁻¹) ^ 3) := by
    have hzs2 : zt3 ^ 2 = -1 - zt3 := by linear_combination hzs
    have hq2 : q ^ 2 * q⁻¹ = q := by rw [sq, mul_assoc, hqq, mul_one]
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    have hmul : (x * q - (q ^ 2 + b)) * (x * q - (zt3 * q ^ 2 + b * zt3 ^ 2)) *
        (x * q - (zt3 ^ 2 * q ^ 2 + b * zt3)) =
        (x * q) ^ 3 - 3 * b * q ^ 2 * (x * q) - (q ^ 6 + b ^ 3) := by
      linear_combination
        (x * q - (q ^ 2 + b)) * (b * q ^ 2 - x * q * (q ^ 2 + b)) * hzs +
        (x * q - (q ^ 2 + b)) * (q ^ 4 + b * q ^ 2 * zt3 + b ^ 2) * hz3
    apply mul_right_cancel₀ (pow_ne_zero 3 hq_ne)
    calc (x - (q + b * q⁻¹)) * (x - (zt3 * q + b * (zt3 ^ 2 * q⁻¹))) *
            (x - (zt3 ^ 2 * q + b * (zt3 * q⁻¹))) * q ^ 3
        = ((x - (q + b * q⁻¹)) * q) * ((x - (zt3 * q + b * (zt3 ^ 2 * q⁻¹))) * q) *
            ((x - (zt3 ^ 2 * q + b * (zt3 * q⁻¹))) * q) := by ring
      _ = (x * q - (q ^ 2 + b)) * (x * q - (zt3 * q ^ 2 + b * zt3 ^ 2)) *
            (x * q - (zt3 ^ 2 * q ^ 2 + b * zt3)) := by
          simp only [sub_mul, add_mul, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]; ring
      _ = (x * q) ^ 3 - 3 * b * q ^ 2 * (x * q) - (q ^ 6 + b ^ 3) := hmul
      _ = (x ^ 3 - 3 * b * x - (q ^ 3 + b ^ 3 * (q⁻¹) ^ 3)) * q ^ 3 := by
          have hq3 : (q⁻¹) ^ 3 * q ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq_ne, one_pow]
          linear_combination b ^ 3 * hq3
  rw [hprod, hq3i]

private noncomputable def cRat (b q zAng : ℂ) : ℂ :=
  let r0 := cRt b q 0
  let r1 := cRt b q 1
  let r2 := cRt b q 2
  let x := (r0 + r1) / 2 + (r0 - r1) / 2 * Complex.cos zAng
  (x - r2) / (-(3 / 2 : ℂ) * zt3 ^ 2 * q)

private noncomputable def a0A (zAng : ℂ) : ℂ :=
  1 - (I / (sqrt 3 : ℂ)) * Complex.cos zAng

private lemma cardanoRatio_eq {b q : ℂ} (hq : q ≠ 0) (zAng : ℂ) :
    cRat b q zAng =
      a0A zAng + (b / q ^ 2) * (zt3 ^ 2 *
        (1 + (I / (sqrt 3 : ℂ)) * Complex.cos zAng)) := by
  have hz_ne : zt3 ≠ 0 := fun h0 => by
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hden : -(3 / 2 : ℂ) * zt3 ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz_ne)) hq
  have hs3_ne : (sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num))
  have hs3_sq : (sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hc1 : (1 - zt3) / 2 = (3 / 2 : ℂ) * zt3 ^ 2 *
      (I / (sqrt 3 : ℂ)) := by
    have hi2 := Complex.I_sq
    rw [eq_comm, mul_div_assoc', div_eq_iff hs3_ne, zeta3_val]; push_cast
    linear_combination (-(1 / 8 : ℂ) * I) * hs3_sq +
      ((3 / 8 : ℂ) * I * (sqrt 3 : ℂ) ^ 2 - (3 / 4 : ℂ) * (sqrt 3 : ℂ)) * hi2
  have hc2 : (1 - zt3 ^ 2) / 2 = -(3 / 2 : ℂ) * zt3 *
      (I / (sqrt 3 : ℂ)) := by
    have hi2 := Complex.I_sq
    rw [eq_comm, mul_div_assoc', div_eq_iff hs3_ne, zeta3_val]; push_cast
    linear_combination (-(1 / 4 : ℂ) * I +
        (1 / 8 : ℂ) * I ^ 2 * (sqrt 3 : ℂ)) * hs3_sq +
      (-(3 / 8 : ℂ) * (sqrt 3 : ℂ)) * hi2
  have hinv1 : (zt3 * q)⁻¹ = zt3 ^ 2 * q⁻¹ := by
    rw [mul_inv, show zt3⁻¹ = zt3 ^ 2 from
      mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, ← pow_succ', zeta3_cubed])]
  have hinv2 : (zt3 ^ 2 * q)⁻¹ = zt3 * q⁻¹ := by
    rw [mul_inv, show (zt3 ^ 2)⁻¹ = zt3 from
      mul_left_cancel₀ (pow_ne_zero 2 hz_ne)
        (by rw [mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), ← pow_succ, zeta3_cubed])]
  unfold cRat a0A cRt
  rw [div_eq_iff hden]
  simp only [pow_zero, one_mul, pow_one, div_eq_mul_inv, hinv1, hinv2]
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hd1 : (1 + zt3) / 2 - zt3 ^ 2 = -(3 / 2 : ℂ) * zt3 ^ 2 := by
    linear_combination (1 / 2 : ℂ) * zeta3_sum
  have hd2 : (1 + zt3 ^ 2) / 2 - zt3 = -(3 / 2 : ℂ) * zt3 := by
    linear_combination (1 / 2 : ℂ) * zeta3_sum
  have hz4 : zt3 ^ 4 = zt3 := by
    calc zt3 ^ 4 = zt3 ^ 3 * zt3 := by ring
      _ = zt3 := by rw [zeta3_cubed, one_mul]
  calc ((q + b * q⁻¹ + (zt3 * q + b * (zt3 ^ 2 * q⁻¹))) / 2 +
        (q + b * q⁻¹ - (zt3 * q + b * (zt3 ^ 2 * q⁻¹))) / 2 * Complex.cos zAng -
        (zt3 ^ 2 * q + b * (zt3 * q⁻¹)))
      = (((1 + zt3) / 2 - zt3 ^ 2) + ((1 - zt3) / 2) * Complex.cos zAng) * q +
        (((1 + zt3 ^ 2) / 2 - zt3) + ((1 - zt3 ^ 2) / 2) * Complex.cos zAng) *
          (b * q⁻¹) := by ring
    _ = (1 - I * (sqrt 3 : ℂ)⁻¹ * Complex.cos zAng +
          b * (q ^ 2)⁻¹ * (zt3 ^ 2 *
            (1 + I * (sqrt 3 : ℂ)⁻¹ * Complex.cos zAng))) *
          (-(3 * 2⁻¹ : ℂ) * zt3 ^ 2 * q) := by
        rw [hd1, hd2, hc1, hc2, ← inv_pow]
        apply mul_right_cancel₀ (mul_ne_zero hs3_ne hq)
        have h1 : (sqrt 3 : ℂ)⁻¹ * (sqrt 3 : ℂ) = 1 := inv_mul_cancel₀ hs3_ne
        have h2 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
        simp only [div_eq_mul_inv]
        calc ((-(3 * 2⁻¹) * zt3 ^ 2 + 3 * 2⁻¹ * zt3 ^ 2 * (I * (↑√3)⁻¹) *
                Complex.cos zAng) * q +
              (-(3 * 2⁻¹) * zt3 + -(3 * 2⁻¹) * zt3 * (I * (↑√3)⁻¹) *
                Complex.cos zAng) * (b * q⁻¹)) * (↑√3 * q)
            = -(3 / 2) * zt3 ^ 2 * q ^ 2 * (↑√3 - I * Complex.cos zAng) -
                3 / 2 * b * zt3 * (↑√3 + I * Complex.cos zAng) := by
              linear_combination
                (3 / 2 * zt3 ^ 2 * q ^ 2 * I * Complex.cos zAng -
                  3 / 2 * b * zt3 * I * Complex.cos zAng * (q⁻¹ * q)) * h1 +
                (-(3 / 2) * b * zt3 * (↑√3 + I * Complex.cos zAng)) * h2
          _ = -(3 / 2) * zt3 ^ 2 * q ^ 2 * (↑√3 - I * Complex.cos zAng) -
                3 / 2 * b * zt3 ^ 4 * (↑√3 + I * Complex.cos zAng) := by rw [hz4]
          _ = (1 - I * (↑√3)⁻¹ * Complex.cos zAng +
                b * q⁻¹ ^ 2 * (zt3 ^ 2 * (1 + I * (↑√3)⁻¹ * Complex.cos zAng))) *
                (-(3 * 2⁻¹) * zt3 ^ 2 * q) * (↑√3 * q) := by
              linear_combination
                (-(3 / 2) * zt3 ^ 2 * q ^ 2 * I * Complex.cos zAng +
                  3 / 2 * b * zt3 ^ 4 * I * Complex.cos zAng * (q⁻¹ * q) ^ 2) * h1 +
                (3 / 2 * b * zt3 ^ 4 * (↑√3 + I * Complex.cos zAng) * (q⁻¹ * q + 1)) * h2

private lemma cardano_b_div_q_sq_small {b lq : ℂ} (hb : ‖b‖ < bR0)
    (hc : lRd / 4 ≤ ‖Complex.exp lq‖) (shift : ℕ) :
    ‖b / (Complex.exp (cFlq b lq shift)) ^ 2‖ ≤ (1 : ℝ) / 10 := by
  set q := Complex.exp (cFlq b lq shift)
  rcases cardanoU_near_one hb (show lRd / 4 ≤ ‖-Complex.exp lq‖ by simpa using hc) with
    ⟨_, hu_re, _, hu_ne, _, _⟩
  have hq3 : ‖q‖ ^ 3 = ‖Complex.exp lq‖ * ‖cU b (-Complex.exp lq)‖ := by
    rw [← norm_pow]
    have hq3_eq : q ^ 3 = Complex.exp lq * cU b (-Complex.exp lq) := by
      simp only [q, cFlq, ← Complex.exp_nat_mul]
      have hex : (3 : ℕ) * ((lq + Complex.log (cU b (-Complex.exp lq))) / 3 +
          I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ)) =
          lq + Complex.log (cU b (-Complex.exp lq)) +
            (shift : ℂ) * (2 * pi * I) := by push_cast; ring
      rw [hex, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
        Complex.exp_two_pi_mul_I, one_pow, mul_one, Complex.exp_log hu_ne]
    rw [hq3_eq, norm_mul]
  have hu_n : (1 : ℝ) / 2 ≤ ‖cU b (-Complex.exp lq)‖ :=
    le_trans hu_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hq3_lb : lRd / 8 ≤ ‖q‖ ^ 3 := by
    rw [hq3]
    calc lRd / 8 = (lRd / 4) * (1 / 2) := by ring
      _ ≤ ‖Complex.exp lq‖ * ‖cU b (-Complex.exp lq)‖ :=
          mul_le_mul hc hu_n (by norm_num) (by linarith [loopRad_pos])
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  rw [norm_div, norm_pow, div_le_iff₀ (sq_pos_of_pos hq_pos)]
  have hcube : ‖b‖ ^ 3 ≤ ((1 : ℝ) / 10 * ‖q‖ ^ 2) ^ 3 := by
    have hb3 : ‖b‖ ^ 3 ≤ bR0 ^ 3 := pow_le_pow_left₀ (norm_nonneg b) hb.le 3
    have hq6 : (lRd / 8) ^ 2 ≤ (‖q‖ ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith [loopRad_pos]) hq3_lb 2
    have hnum : bR0 ^ 3 ≤ ((1 : ℝ) / 10) ^ 3 * (lRd / 8) ^ 2 := by
      unfold bR0 lRd; norm_num
    calc ‖b‖ ^ 3 ≤ ((1 : ℝ) / 10) ^ 3 * (lRd / 8) ^ 2 := le_trans hb3 hnum
      _ ≤ ((1 : ℝ) / 10) ^ 3 * (‖q‖ ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_left hq6 (by norm_num)
      _ = ((1 : ℝ) / 10 * ‖q‖ ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

private lemma cardanoRatio_re_pos {b lq : ℂ} (hb : ‖b‖ < bR0)
    (hc : lRd / 4 ≤ ‖Complex.exp lq‖) (shift : ℕ) {η : ℝ} (hη : |η| ≤ 1 / 10) (θ : ℝ) :
    (1 : ℝ) / 2 ≤
      (cRat b (Complex.exp (cFlq b lq shift))
        ((θ : ℂ) - I * (η : ℂ))).re := by
  set q := Complex.exp (cFlq b lq shift)
  set zAng : ℂ := (θ : ℂ) - I * (η : ℂ)
  rw [cardanoRatio_eq (Complex.exp_ne_zero _)]
  have hcos : Complex.cos zAng =
      ((Real.cos θ * Real.cosh η : ℝ) : ℂ) +
        I * ((Real.sin θ * Real.sinh η : ℝ) : ℂ) := by
    simp only [zAng, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show I * (η : ℂ) = (η : ℂ) * I by ring,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hsh : |Real.sinh η| ≤ (1 : ℝ) / 5 := by
    rw [Real.sinh_eq, abs_le]
    have h1 := abs_le.mp hη
    have he1 : Real.exp η ≤ Real.exp (1 / 10) := Real.exp_le_exp.mpr h1.2
    have he2 : Real.exp (-(1 / 10)) ≤ Real.exp η := Real.exp_le_exp.mpr h1.1
    have he3 : Real.exp (-η) ≤ Real.exp (1 / 10) := Real.exp_le_exp.mpr (by linarith)
    have he4 : Real.exp (-(1 / 10)) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have hup : Real.exp (1 / 10 : ℝ) ≤ 6 / 5 := by
      have h0 := Real.add_one_le_exp (-(1 / 10 : ℝ))
      rw [Real.exp_neg] at h0
      have hinv : Real.exp (1 / 10 : ℝ) ≤ ((9 : ℝ) / 10)⁻¹ :=
        (le_inv_comm₀ (by norm_num : (0 : ℝ) < 9 / 10) (Real.exp_pos _)).mp (by linarith)
      norm_num at hinv; linarith
    have hlo : (9 : ℝ) / 10 ≤ Real.exp (-(1 / 10 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    constructor <;> linarith
  have hch : Real.cosh η ≤ (6 : ℝ) / 5 := by
    rw [Real.cosh_eq]
    have h1 := abs_le.mp hη
    have hup : Real.exp (1 / 10 : ℝ) ≤ 6 / 5 := by
      have h0 := Real.add_one_le_exp (-(1 / 10 : ℝ))
      rw [Real.exp_neg] at h0
      have hinv : Real.exp (1 / 10 : ℝ) ≤ ((9 : ℝ) / 10)⁻¹ :=
        (le_inv_comm₀ (by norm_num : (0 : ℝ) < 9 / 10) (Real.exp_pos _)).mp (by linarith)
      norm_num at hinv; linarith
    linarith [Real.exp_le_exp.mpr h1.2, Real.exp_le_exp.mpr (show -η ≤ 1 / 10 by linarith)]
  have hs3_gt : (1 : ℝ) ≤ sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have ha0_re : (4 : ℝ) / 5 ≤ (a0A zAng).re := by
    simp only [a0A, hcos, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    have hprod : |Real.sin θ * Real.sinh η| ≤ (1 : ℝ) / 5 := by
      rw [abs_mul];
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)) hsh
    have hinv : (sqrt 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs3_gt
    have hbd : |(sqrt 3)⁻¹ * (Real.sin θ * Real.sinh η)| ≤ (1 : ℝ) / 5 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hinv) hprod
    linarith [(abs_le.mp hbd).1, (abs_le.mp hbd).2]
  have hcos_n : ‖Complex.cos zAng‖ ≤ (7 : ℝ) / 5 := by
    rw [hcos]
    refine le_trans (norm_add_le _ _) ?_
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul,
      Real.norm_eq_abs, abs_of_pos (Real.cosh_pos η)]
    have h1 : |Real.cos θ| * Real.cosh η ≤ 6 / 5 :=
      le_trans (mul_le_of_le_one_left (Real.cosh_pos η).le (Real.abs_cos_le_one θ)) hch
    have h2 : |Real.sin θ| * |Real.sinh η| ≤ 1 / 5 :=
      le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)) hsh
    linarith
  have herr : ‖(b / q ^ 2) * (zt3 ^ 2 *
      (1 + (I / (sqrt 3 : ℂ)) * Complex.cos zAng))‖ ≤ (3 : ℝ) / 10 := by
    rw [norm_mul, norm_mul, norm_pow, show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow],
      one_pow, one_mul]
    have h1 := cardano_b_div_q_sq_small hb hc shift
    have h2 : ‖(1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos zAng‖ ≤ 3 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_one, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
      have : 1 / sqrt 3 ≤ 1 := div_le_one_of_le₀ hs3_gt (Real.sqrt_nonneg 3)
      nlinarith [norm_nonneg (Complex.cos zAng)]
    nlinarith [norm_nonneg (b / q ^ 2),
      norm_nonneg ((1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos zAng)]
  have herr_re : -((3 : ℝ) / 10) ≤ ((b / q ^ 2) * (zt3 ^ 2 *
      (1 + (I / (sqrt 3 : ℂ)) * Complex.cos zAng))).re := by
    linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) herr)).1]
  simp only [Complex.add_re]; linarith

private noncomputable def cSqr (b lq : ℂ) (shift : ℕ) (zAng : ℂ) : ℂ :=
  let flq := cFlq b lq shift
  let q := Complex.exp flq
  (sqrt (3 / 2) : ℂ) * I * zt3 * Complex.exp (flq / 2) *
    (cRat b q zAng) ^ ((1 : ℂ) / 2)

private noncomputable def cFib (b lq : ℂ) (shift : ℕ) (η θ : ℝ) : ℂ × ℂ :=
  let flq := cFlq b lq shift
  let q := Complex.exp flq
  let r0 := cRt b q 0
  let r1 := cRt b q 1
  let zAng : ℂ := (θ : ℂ) - I * (η : ℂ)
  let x := (r0 + r1) / 2 + (r0 - r1) / 2 * Complex.cos zAng
  let y := I * ((r0 - r1) / 2) * Complex.sin zAng * cSqr b lq shift zAng
  (x, y)

private lemma cardanoSqrtXR2_sq (b lq : ℂ) (shift : ℕ) (zAng : ℂ) :
    let q := Complex.exp (cFlq b lq shift)
    let r0 := cRt b q 0
    let r1 := cRt b q 1
    let r2 := cRt b q 2
    let x := (r0 + r1) / 2 + (r0 - r1) / 2 * Complex.cos zAng
    (cSqr b lq shift zAng) ^ 2 = x - r2 := by
  intro q r0 r1 r2 x
  have hden : -(3 / 2 : ℂ) * zt3 ^ 2 * q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)) (Complex.exp_ne_zero _)
    intro h0; have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hsq1 : ((sqrt (3 / 2) : ℂ)) ^ 2 = (3 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have hsq2 : (Complex.exp (cFlq b lq shift / 2)) ^ 2 = q := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (cFlq b lq shift / 2) =
      cFlq b lq shift by push_cast; ring]
  have hsq3 : ((cRat b q zAng) ^ ((1 : ℂ) / 2)) ^ 2 = cRat b q zAng := by
    rw [← Complex.cpow_nat_mul, show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring,
      Complex.cpow_one]
  unfold cSqr
  calc ((sqrt (3 / 2) : ℂ) * I * zt3 *
        Complex.exp (cFlq b lq shift / 2) *
        (cRat b q zAng) ^ ((1 : ℂ) / 2)) ^ 2
      = ((sqrt (3 / 2) : ℂ) ^ 2 * I ^ 2 * zt3 ^ 2 *
          (Complex.exp (cFlq b lq shift / 2)) ^ 2) *
          ((cRat b q zAng) ^ ((1 : ℂ) / 2)) ^ 2 := by ring
    _ = (-(3 / 2 : ℂ) * zt3 ^ 2 * q) * cRat b q zAng := by
        rw [hsq1, Complex.I_sq, hsq2, hsq3]; ring
    _ = x - r2 := mul_div_cancel₀ (x - r2) hden

private lemma cardanoFiber_onFiber {b t lq : ℂ} (hb : ‖b‖ < bR0)
    (hlq : Complex.exp lq = 1 - t ^ 12) (hc : lRd / 4 ≤ ‖1 - t ^ 12‖)
    (shift : ℕ) (η θ : ℝ) :
    OnAffineFiber (k3S b) t (cFib b lq shift η θ) := by
  rw [k3Surface_onFiber_iff hb]
  have hcn : lRd / 4 ≤ ‖Complex.exp lq‖ := by rwa [hlq]
  set q := Complex.exp (cFlq b lq shift)
  set r0 := cRt b q 0
  set r1 := cRt b q 1
  set r2 := cRt b q 2
  set zAng : ℂ := (θ : ℂ) - I * (η : ℂ)
  set x := (r0 + r1) / 2 + (r0 - r1) / 2 * Complex.cos zAng
  have hsq := cardanoSqrtXR2_sq b lq shift zAng
  have hsc : Complex.sin zAng ^ 2 = 1 - Complex.cos zAng ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq zAng
  have hcub := cardano_cubic_factor hb hcn shift x
  dsimp [cFib]
  calc (I * ((r0 - r1) / 2) * Complex.sin zAng *
        cSqr b lq shift zAng) ^ 2
      = I ^ 2 * ((r0 - r1) / 2) ^ 2 * Complex.sin zAng ^ 2 *
          (cSqr b lq shift zAng) ^ 2 := by ring
    _ = (x - r0) * (x - r1) * (x - r2) := by
        rw [Complex.I_sq, hsc, hsq]; dsimp [x]; ring
    _ = x ^ 3 - 3 * b * x + (t ^ 12 - 1) := by
        rw [hcub, hlq]; ring

private lemma cardanoFiber_formCoeff {b t lq : ℂ} (hb : ‖b‖ < bR0)
    (hlq : Complex.exp lq = 1 - t ^ 12) (hc : lRd / 4 ≤ ‖1 - t ^ 12‖)
    (shift : ℕ) {η : ℝ} (hη : |η| ≤ 1 / 10) (θ : ℝ) :
    fiberFormCoeff (k3S b) t (cFib b lq shift η θ)
      (deriv (cFib b lq shift η) θ) =
      (I / 2) / cSqr b lq shift ((θ : ℂ) - I * (η : ℂ)) := by
  have hcn : lRd / 4 ≤ ‖Complex.exp lq‖ := by rwa [hlq]
  set q := Complex.exp (cFlq b lq shift)
  set r0 := cRt b q 0
  set r1 := cRt b q 1
  set r2 := cRt b q 2
  set zf : ℝ → ℂ := fun u => (u : ℂ) - I * (η : ℂ)
  set xf : ℝ → ℂ := fun u => (r0 + r1) / 2 + (r0 - r1) / 2 * Complex.cos (zf u)
  set sf : ℝ → ℂ := fun u => cSqr b lq shift (zf u)
  set yf : ℝ → ℂ := fun u => I * ((r0 - r1) / 2) * Complex.sin (zf u) * sf u
  have hzf : HasDerivAt zf 1 θ := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := θ)).sub_const (I * (η : ℂ))
    simpa [zf] using h1
  have hxf : HasDerivAt xf (-((r0 - r1) / 2) * Complex.sin (zf θ)) θ := by
    have h1 := (Complex.hasDerivAt_cos (zf θ)).comp θ hzf
    have h2 := (h1.const_mul ((r0 - r1) / 2)).const_add ((r0 + r1) / 2)
    simpa [xf, mul_comm, mul_left_comm, mul_assoc] using h2
  have hsf_diff : DifferentiableAt ℝ sf θ := by
    have hrat_sl : cRat b q (zf θ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [cardanoRatio_re_pos hb hcn shift hη θ]))
    have hrat : DifferentiableAt ℝ (fun u => cRat b q (zf u)) θ := by
      unfold cRat
      exact ((hxf.differentiableAt.sub_const r2).div_const _)
    exact (((Complex.hasStrictDerivAt_cpow_const
      hrat_sl).hasDerivAt.differentiableAt.restrictScalars ℝ).comp θ hrat).const_mul _
  have hyf : HasDerivAt yf
      ((I * ((r0 - r1) / 2) * Complex.cos (zf θ)) * sf θ +
        (I * ((r0 - r1) / 2) * Complex.sin (zf θ)) * deriv sf θ) θ := by
    have hsin : HasDerivAt (fun u => I * ((r0 - r1) / 2) * Complex.sin (zf u))
        (I * ((r0 - r1) / 2) * Complex.cos (zf θ)) θ := by
      simpa [mul_assoc] using ((Complex.hasDerivAt_sin (zf θ)).comp θ hzf).const_mul
        (I * ((r0 - r1) / 2))
    exact hsin.mul hsf_diff.hasDerivAt
  have hpair : HasDerivAt (cFib b lq shift η)
      (deriv xf θ, deriv yf θ) θ :=
    hxf.differentiableAt.hasDerivAt.prodMk hyf.differentiableAt.hasDerivAt
  have hsf_ne : sf θ ≠ 0 := by
    simp only [sf, cSqr]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) ?_)
      (Complex.exp_ne_zero _)) ?_
    · exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
    · intro h0; have := zeta3_cubed; rw [h0] at this; norm_num at this
    · intro h0
      have hre := cardanoRatio_re_pos hb hcn shift hη θ
      have hne : cRat b q (zf θ) ≠ 0 := fun hr => by
        rw [hr, Complex.zero_re] at hre; norm_num at hre
      rw [Complex.cpow_def_of_ne_zero hne] at h0
      exact Complex.exp_ne_zero _ h0
  rw [hpair.deriv, hxf.deriv, hyf.deriv]
  change (if yf θ ≠ 0 then (-((r0 - r1) / 2) * Complex.sin (zf θ)) / (2 * yf θ)
    else ((I * ((r0 - r1) / 2) * Complex.cos (zf θ)) * sf θ +
      (I * ((r0 - r1) / 2) * Complex.sin (zf θ)) * deriv sf θ) /
      (3 * (xf θ) ^ 2 + (k3S b).g2.eval t)) = (I / 2) / sf θ
  by_cases hy0 : yf θ ≠ 0
  · simp only [ne_eq, hy0, not_false_eq_true, ↓reduceIte]
    have hfac_ne : ((r0 - r1) / 2) * Complex.sin (zf θ) ≠ 0 := fun h0 => hy0 (by
      simp only [yf]; linear_combination I * sf θ * h0)
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hy0) hsf_ne]
    have _ := hfac_ne; simp only [yf]; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [hy0, ↓reduceIte]
    replace hy0 := not_not.mp hy0
    have hr01_ne : r0 - r1 ≠ 0 := by
      have hsub : r0 - r1 = q * ((1 - zt3) * (1 - (b / q ^ 2) * zt3 ^ 2)) := by
        have hz_ne : zt3 ≠ 0 := fun h0 => by
          have := zeta3_cubed; rw [h0] at this; norm_num at this
        have hinv1 : (zt3 * q)⁻¹ = zt3 ^ 2 * q⁻¹ := by
          rw [mul_inv, show zt3⁻¹ = zt3 ^ 2 from
            mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, ← pow_succ', zeta3_cubed])]
        have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
        simp only [r0, r1, cRt, pow_zero, one_mul, pow_one, div_eq_mul_inv, hinv1]
        have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
        field_simp [hq_ne]
        linear_combination -b * zeta3_cubed
      rw [hsub]
      refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
      · intro h0
        have := congrArg Complex.im (sub_eq_zero.mp h0)
        rw [zeta3_val] at this; simp at this
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
      · intro h0
        have hn : ‖(b / q ^ 2) * zt3 ^ 2‖ ≤ 1 / 10 := by
          rw [norm_mul, norm_pow, show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow],
            one_pow, mul_one]
          exact cardano_b_div_q_sq_small hb hcn shift
        have h1 : (b / q ^ 2) * zt3 ^ 2 = 1 := (sub_eq_zero.mp h0).symm
        rw [h1, norm_one] at hn; norm_num at hn
    have hsin0 : Complex.sin (zf θ) = 0 := by
      have h1 : (I * ((r0 - r1) / 2) * sf θ) * Complex.sin (zf θ) = 0 := by
        linear_combination hy0
      exact (mul_eq_zero.mp h1).resolve_left
        (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (div_ne_zero hr01_ne two_ne_zero)) hsf_ne)
    have hcos_sq : Complex.cos (zf θ) ^ 2 = 1 := by
      have := Complex.sin_sq_add_cos_sq (zf θ); rw [hsin0] at this
      linear_combination this
    have hg2 : (k3S b).g2.eval t = -3 * b := by
      simp [k3S, k3G2, clampBase_eq hb]
    have hderiv_cub : 3 * (xf θ) ^ 2 - 3 * b =
        (xf θ - r0) * (xf θ - r1) + (xf θ - r0) * (xf θ - r2) +
          (xf θ - r1) * (xf θ - r2) := by
      have h2 : (xf θ + 1) ^ 3 - 3 * b * (xf θ + 1) - Complex.exp lq =
          (xf θ + 1 - r0) * (xf θ + 1 - r1) * (xf θ + 1 - r2) :=
        (cardano_cubic_factor hb hcn shift (xf θ + 1)).symm
      have h3 : (xf θ - 1) ^ 3 - 3 * b * (xf θ - 1) - Complex.exp lq =
          (xf θ - 1 - r0) * (xf θ - 1 - r1) * (xf θ - 1 - r2) :=
        (cardano_cubic_factor hb hcn shift (xf θ - 1)).symm
      linear_combination (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h3
    have hprod_eq : 3 * (xf θ) ^ 2 - 3 * b =
        (r0 - r1) * Complex.cos (zf θ) * (sf θ) ^ 2 := by
      have hsq : (sf θ) ^ 2 = xf θ - r2 := cardanoSqrtXR2_sq b lq shift (zf θ)
      rw [hderiv_cub, ← hsq]
      have hx0 : xf θ - r0 = ((r0 - r1) / 2) * (Complex.cos (zf θ) - 1) := by dsimp [xf]; ring
      have hx1 : xf θ - r1 = ((r0 - r1) / 2) * (Complex.cos (zf θ) + 1) := by dsimp [xf]; ring
      rw [hx0, hx1]
      calc (r0 - r1) / 2 * (Complex.cos (zf θ) - 1) * ((r0 - r1) / 2 * (Complex.cos (zf θ) + 1)) +
            (r0 - r1) / 2 * (Complex.cos (zf θ) - 1) * sf θ ^ 2 +
            (r0 - r1) / 2 * (Complex.cos (zf θ) + 1) * sf θ ^ 2
          = ((r0 - r1) / 2) ^ 2 * (Complex.cos (zf θ) ^ 2 - 1) +
              (r0 - r1) * Complex.cos (zf θ) * sf θ ^ 2 := by ring
        _ = (r0 - r1) * Complex.cos (zf θ) * sf θ ^ 2 := by rw [hcos_sq]; ring
    have hcos_ne : Complex.cos (zf θ) ≠ 0 := fun h0 => by
      rw [h0] at hcos_sq; norm_num at hcos_sq
    have hden_ne : (r0 - r1) * Complex.cos (zf θ) * (sf θ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hr01_ne hcos_ne) (pow_ne_zero 2 hsf_ne)
    rw [hg2, show 3 * (xf θ) ^ 2 + -3 * b = 3 * (xf θ) ^ 2 - 3 * b by ring,
      hprod_eq, hsin0, mul_zero, zero_mul, add_zero, div_eq_div_iff hden_ne hsf_ne]
    ring

private lemma cardanoFiber_joint_cont :
    ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ => cFib p.1 p.2.1 0 p.2.2.1 p.2.2.2)
      ({p : ℂ × ℂ × ℝ × ℝ | ‖p.1‖ < bR0 ∧ lRd / 4 ≤ ‖Complex.exp p.2.1‖ ∧
        |p.2.2.1| ≤ 1 / 10}) := by
  let S := {p : ℂ × ℂ × ℝ × ℝ | ‖p.1‖ < bR0 ∧ lRd / 4 ≤ ‖Complex.exp p.2.1‖ ∧
    |p.2.2.1| ≤ 1 / 10}
  have hc : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ => -Complex.exp p.2.1) S :=
    (Complex.continuous_exp.comp (continuous_fst.comp continuous_snd)).neg.continuousOn
  have hc_ne : ∀ p ∈ S, -Complex.exp p.2.1 ≠ 0 := fun _ _ =>
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have harg : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      (1 : ℂ) - 4 * p.1 ^ 3 / (-Complex.exp p.2.1) ^ 2) S :=
    continuousOn_const.sub ((continuousOn_const.mul (continuousOn_fst.pow 3)).div
      (hc.pow 2) fun p hp => pow_ne_zero 2 (hc_ne p hp))
  have hu : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ => cU p.1 (-Complex.exp p.2.1)) S := by
    refine (continuousOn_const.add (harg.cpow_const fun p hp => ?_)).div_const 2
    exact (cardanoU_near_one hp.1 (by simpa using hp.2.1)).2.2.2.2.1
  have hflq : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ => cFlq p.1 p.2.1 0) S := by
    refine (((continuous_fst.comp continuous_snd).continuousOn.add
      (hu.clog fun p hp => (cardanoU_near_one hp.1 (by simpa using hp.2.1)).2.2.1)).div_const
      3).add continuousOn_const
  have hq : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      Complex.exp (cFlq p.1 p.2.1 0)) S :=
    Complex.continuous_exp.comp_continuousOn hflq
  have hroot : ∀ j : ℕ, ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      cRt p.1 (Complex.exp (cFlq p.1 p.2.1 0)) j) S := fun j => by
    refine (continuousOn_const.mul hq).add (continuousOn_fst.div (continuousOn_const.mul hq)
      fun p _ => mul_ne_zero (pow_ne_zero j fun h0 => ?_) (Complex.exp_ne_zero _))
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hzAng : Continuous (fun p : ℂ × ℂ × ℝ × ℝ =>
      (p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hx : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      let q := Complex.exp (cFlq p.1 p.2.1 0)
      (cRt p.1 q 0 + cRt p.1 q 1) / 2 +
        (cRt p.1 q 0 - cRt p.1 q 1) / 2 *
          Complex.cos ((p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ))) S :=
    (((hroot 0).add (hroot 1)).div_const 2).add
      ((((hroot 0).sub (hroot 1)).div_const 2).mul
        (Complex.continuous_cos.comp hzAng).continuousOn)
  have hrat : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      cRat p.1 (Complex.exp (cFlq p.1 p.2.1 0))
        ((p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ))) S := by
    refine (hx.sub (hroot 2)).div (continuousOn_const.mul hq) fun p _ =>
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 fun h0 => ?_)) (Complex.exp_ne_zero _)
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hsq : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      cSqr p.1 p.2.1 0 ((p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ))) S :=
    (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hflq.div_const 2))).mul
      (hrat.cpow_const fun p hp => Complex.mem_slitPlane_iff.mpr
        (Or.inl (by linarith [cardanoRatio_re_pos hp.1 hp.2.1 0 hp.2.2 p.2.2.2])))
  have hy : ContinuousOn (fun p : ℂ × ℂ × ℝ × ℝ =>
      let q := Complex.exp (cFlq p.1 p.2.1 0)
      I * ((cRt p.1 q 0 - cRt p.1 q 1) / 2) *
        Complex.sin ((p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ)) *
        cSqr p.1 p.2.1 0 ((p.2.2.2 : ℂ) - I * (p.2.2.1 : ℂ))) S :=
    ((continuousOn_const.mul (((hroot 0).sub (hroot 1)).div_const 2)).mul
      (Complex.continuous_sin.comp hzAng).continuousOn).mul hsq
  exact hx.prodMk hy

private lemma cardanoFullLq_shift (b lq : ℂ) (shift : ℕ) :
    cFlq b lq shift =
      cFlq b (lq + I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ)) 0 := by
  unfold cFlq
  have hexp : Complex.exp (lq + I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ)) =
      Complex.exp lq := by
    rw [Complex.exp_add,
      show I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ) =
        (shift : ℂ) * (2 * pi * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  rw [hexp]; push_cast; ring

private lemma cardanoFiber_shift (b lq : ℂ) (shift : ℕ) (η θ : ℝ) :
    cFib b lq shift η θ =
      cFib b (lq + I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ)) 0 η θ := by
  simp only [cFib, cSqr, ← cardanoFullLq_shift]

private lemma cardanoFiber_c1 {b : ℂ} (hb : ‖b‖ < bR0) {lqFn : ℝ → ℂ} {ηFn : ℝ → ℝ}
    {s₀ θ₀ : ℝ} (hlq : ContDiffAt ℝ 1 lqFn s₀) (hη : ContDiffAt ℝ 1 ηFn s₀)
    (hc : lRd / 4 ≤ ‖Complex.exp (lqFn s₀)‖) (hηb : |ηFn s₀| ≤ 1 / 10) (shift : ℕ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => cFib b (lqFn p.1) shift (ηFn p.1) p.2) (s₀, θ₀) := by
  have hlq' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => lqFn p.1) (s₀, θ₀) :=
    hlq.comp (s₀, θ₀) contDiffAt_fst
  have hη' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => ηFn p.1) (s₀, θ₀) :=
    hη.comp (s₀, θ₀) contDiffAt_fst
  have hcf : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => -Complex.exp (lqFn p.1)) (s₀, θ₀) :=
    (Complex.contDiff_exp.contDiffAt.comp (s₀, θ₀) hlq').neg
  rcases cardanoU_near_one (c := -Complex.exp (lqFn s₀)) hb (by simpa using hc) with
    ⟨_, _, hu_sl, _, hz_sl, _⟩
  have harg : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      (1 : ℂ) - 4 * b ^ 3 / (-Complex.exp (lqFn p.1)) ^ 2) (s₀, θ₀) := by
    simp_rw [div_eq_mul_inv]
    exact contDiffAt_const.sub (contDiffAt_const.mul
      ((hcf.pow 2).inv (pow_ne_zero 2 (neg_ne_zero.mpr (Complex.exp_ne_zero _)))))
  have hcpow_half : ∀ {f : ℝ × ℝ → ℂ}, ContDiffAt ℝ 1 f (s₀, θ₀) →
      f (s₀, θ₀) ∈ slitPlane →
      ContDiffAt ℝ 1 (fun p => (f p) ^ ((1 : ℂ) / 2)) (s₀, θ₀) := by
    intro f hf hsl
    have heq : (fun p => (f p) ^ ((1 : ℂ) / 2)) =ᶠ[nhds (s₀, θ₀)]
        fun p => Complex.exp (Complex.log (f p) * ((1 : ℂ) / 2)) := by
      filter_upwards [hf.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hsl)] with p hp
      exact Complex.cpow_def_of_ne_zero hp ((1 : ℂ) / 2)
    exact (Complex.contDiff_exp.contDiffAt.comp (s₀, θ₀)
      ((contDiffAt_real_clog hf hsl).mul contDiffAt_const)).congr_of_eventuallyEq heq
  have hu : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => cU b (-Complex.exp (lqFn p.1))) (s₀, θ₀) :=
    (contDiffAt_const.add (hcpow_half harg hz_sl)).div_const 2
  have hflq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => cFlq b (lqFn p.1) shift) (s₀, θ₀) :=
    ((hlq'.add (contDiffAt_real_clog hu hu_sl)).div_const 3).add contDiffAt_const
  have hq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      Complex.exp (cFlq b (lqFn p.1) shift)) (s₀, θ₀) :=
    Complex.contDiff_exp.contDiffAt.comp (s₀, θ₀) hflq
  have hz_ne : zt3 ≠ 0 := fun h0 => by
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hroot : ∀ j : ℕ, ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      cRt b (Complex.exp (cFlq b (lqFn p.1) shift)) j) (s₀, θ₀) := by
    intro j; unfold cRt; simp_rw [div_eq_mul_inv]
    exact (contDiffAt_const.mul hq).add (contDiffAt_const.mul ((contDiffAt_const.mul hq).inv
      (mul_ne_zero (pow_ne_zero j hz_ne) (Complex.exp_ne_zero _))))
  have hzAng : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      (p.2 : ℂ) - I * (ηFn p.1 : ℂ)) (s₀, θ₀) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (s₀, θ₀) contDiffAt_snd).sub
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (s₀, θ₀) hη'))
  have hcos : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      Complex.cos ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) :=
    ((Complex.contDiff_cos (n := 1)).restrict_scalars ℝ).contDiffAt.comp (s₀, θ₀) hzAng
  have hsin : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      Complex.sin ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) :=
    ((Complex.contDiff_sin (n := 1)).restrict_scalars ℝ).contDiffAt.comp (s₀, θ₀) hzAng
  have hx : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      let q := Complex.exp (cFlq b (lqFn p.1) shift)
      (cRt b q 0 + cRt b q 1) / 2 +
        (cRt b q 0 - cRt b q 1) / 2 *
          Complex.cos ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) :=
    (((hroot 0).add (hroot 1)).div_const 2).add
      ((((hroot 0).sub (hroot 1)).div_const 2).mul hcos)
  have hrat : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      cRat b (Complex.exp (cFlq b (lqFn p.1) shift))
        ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) := by
    unfold cRat
    exact (hx.sub (hroot 2)).mul ((contDiffAt_const.mul hq).inv
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz_ne)) (Complex.exp_ne_zero _)))
  have hrat_sl : cRat b (Complex.exp (cFlq b (lqFn s₀) shift))
      ((θ₀ : ℂ) - I * (ηFn s₀ : ℂ)) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [cardanoRatio_re_pos hb hc shift hηb θ₀]))
  have hsq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      cSqr b (lqFn p.1) shift ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) :=
    (contDiffAt_const.mul (Complex.contDiff_exp.contDiffAt.comp (s₀, θ₀)
      (hflq.div_const 2))).mul (hcpow_half hrat hrat_sl)
  have hy : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
      let q := Complex.exp (cFlq b (lqFn p.1) shift)
      I * ((cRt b q 0 - cRt b q 1) / 2) *
        Complex.sin ((p.2 : ℂ) - I * (ηFn p.1 : ℂ)) *
        cSqr b (lqFn p.1) shift ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) (s₀, θ₀) :=
    ((contDiffAt_const.mul (((hroot 0).sub (hroot 1)).div_const 2)).mul hsin).mul hsq
  exact hx.prodMk hy

private lemma cardanoFiber_periodic (b lq : ℂ) (shift : ℕ) (η : ℝ) :
    cFib b lq shift η 0 = cFib b lq shift η (2 * pi) := by
  have hper : ((2 * pi : ℝ) : ℂ) - I * (η : ℂ) =
      ((0 : ℝ) : ℂ) - I * (η : ℂ) + 2 * pi := by push_cast; ring
  simp only [cFib, cSqr, cRat, hper,
    Complex.cos_add_two_pi, Complex.sin_add_two_pi]

private noncomputable def mkCyc (b : ℂ) (m shift : ℕ) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (ηFn : ℝ → ℝ)
    (hη_cont : ContinuousOn ηFn (Icc 0 1))
    (hη_end : ηFn 0 = ηFn 1)
    (hη_bd : ∀ s ∈ Icc (0 : ℝ) 1, |ηFn s| ≤ 1 / 10)
    (hη_c1 : ContDiffOn ℝ 1 ηFn (Ioo 0 1 \ (lPt : Set ℝ))) :
    ClosedFiberedCycle (k3S b) :=
  let b' := clB b
  have hb' : ‖b'‖ < bR0 := norm_clampBase_lt b
  have hsurf : k3S b' = k3S b := by
    have hcb : clB b' = b' := if_pos hb'
    simp only [k3S, k3G2, hcb, b']
  let bl : ℝ → ℂ := fun s => x12 ^ m * hLp τ s
  let fm : ℝ → ℝ → ℂ × ℂ := fun s θ => cFib b' (hLog τ s) shift (ηFn s) θ
  have hpow12 : ∀ s, (bl s) ^ 12 = (hLp τ s) ^ 12 := fun s => by
    simp only [bl, mul_pow]
    rw [← pow_mul, mul_comm m 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  have hbl_cont : ContinuousOn bl (Icc 0 1) :=
    continuousOn_const.mul (homLoop0_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs => ⟨hτ, hs⟩)
  have hlq_cont : ContinuousOn (hLog τ) (Icc 0 1) :=
    homLogNegC0_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hτ, hs⟩
  have hfm_cont : ContinuousOn (Function.uncurry fm)
      (Icc 0 1 ×ˢ Icc 0 (2 * pi)) := by
    have hrew : Function.uncurry fm = fun p : ℝ × ℝ =>
        cFib b'
          (hLog τ p.1 + I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ))
          0 (ηFn p.1) p.2 := by
      funext ⟨s, θ⟩; exact cardanoFiber_shift _ _ _ _ _
    rw [hrew]
    let cSh : ℂ := I * ((2 * pi * (shift : ℝ) : ℝ) : ℂ)
    let D0 : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * pi)
    have hlq2 : ContinuousOn (fun p : ℝ × ℝ => hLog τ p.1 + cSh) D0 :=
      (hlq_cont.comp continuousOn_fst (fun _ hp => hp.1)).add (continuousOn_const (c := cSh))
    have hη2 : ContinuousOn (fun p : ℝ × ℝ => (ηFn p.1, p.2)) D0 :=
      (hη_cont.comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd
    have hg : ContinuousOn (fun p : ℝ × ℝ => (b', hLog τ p.1 + cSh, ηFn p.1, p.2)) D0 :=
      (continuousOn_const (c := b')).prodMk (hlq2.prodMk hη2)
    exact ContinuousOn.comp (f := fun p : ℝ × ℝ => (b', hLog τ p.1 + cSh, ηFn p.1, p.2))
      cardanoFiber_joint_cont hg fun ⟨s, _⟩ ⟨hs, _⟩ => ⟨hb', by
        change lRd / 4 ≤ ‖Complex.exp (hLog τ s + cSh)‖
        rw [Complex.exp_add, show cSh = (shift : ℂ) * (2 * pi * I) by
            dsimp [cSh]; push_cast; ring,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one, homLogNegC0_exp hτ hs]
        exact homLoop0_one_sub_pow12_norm hτ hs, hη_bd s hs⟩
  { baseLoop := bl
    fiberMap := fm
    partition := lPt
    base_cont := hbl_cont
    base_closed := by simp [bl, homLoop0_closed]
    base_smooth_locus := fun s hs => by
      rw [← hsurf]
      exact k3Surface_not_singular_of_norm hb' (by
        rw [hpow12]; exact homLoop0_one_sub_pow12_norm hτ hs)
    base_c1 := fun s hs =>
      ((contDiffAt_const.mul (homLoop0_contDiffAt hτ hs).1)).contDiffWithinAt
    fiber_cont := hfm_cont
    fiber_closed_base := fun θ _ => by simp [fm, homLogNegC0_closed, hη_end]
    fiber_closed_angle := fun s _ => cardanoFiber_periodic _ _ _ _
    on_fiber := fun s hs θ _ => by
      rw [← hsurf]
      exact cardanoFiber_onFiber hb'
        (by rw [hpow12]; exact homLogNegC0_exp hτ hs)
        (by rw [hpow12]; exact homLoop0_one_sub_pow12_norm hτ hs) shift (ηFn s) θ
    fiber_c1 := fun ⟨s, θ⟩ hmem =>
      (cardanoFiber_c1 hb' (homLoop0_contDiffAt hτ hmem.1).2
        (hη_c1.contDiffAt ((isOpen_Ioo.sdiff lPt.finite_toSet.isClosed).mem_nhds hmem.1))
        (by rw [homLogNegC0_exp hτ ⟨hmem.1.1.1.le, hmem.1.1.2.le⟩]
            exact homLoop0_one_sub_pow12_norm hτ ⟨hmem.1.1.1.le, hmem.1.1.2.le⟩)
        (hη_bd s ⟨hmem.1.1.1.le, hmem.1.1.2.le⟩) shift).contDiffWithinAt
    pullback_integrable := by
      let D := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)
      let S0 := Ioo (0 : ℝ) 1 \ (lPt : Set ℝ)
      have hfc_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (I / 2) / cSqr b' (hLog τ p.1) shift
            ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) D := by
        have hflq : ContinuousOn (fun p : ℝ × ℝ =>
            cFlq b' (hLog τ p.1) shift) D := by
          have hc : ContinuousOn (fun p : ℝ × ℝ => -Complex.exp (hLog τ p.1)) D :=
            (Complex.continuous_exp.comp_continuousOn
              (hlq_cont.comp continuousOn_fst fun p hp => hp.1)).neg
          have harg : ContinuousOn (fun p : ℝ × ℝ =>
              (1 : ℂ) - 4 * b' ^ 3 / (-Complex.exp (hLog τ p.1)) ^ 2) D :=
            continuousOn_const.sub (continuousOn_const.div (hc.pow 2) fun _ _ =>
              pow_ne_zero 2 (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
          have hu : ContinuousOn (fun p : ℝ × ℝ =>
              cU b' (-Complex.exp (hLog τ p.1))) D :=
            (continuousOn_const.add (harg.cpow_const fun p hp =>
              (cardanoU_near_one (c := -Complex.exp (hLog τ p.1)) hb' (by
                rw [norm_neg, homLogNegC0_exp hτ hp.1]
                exact homLoop0_one_sub_pow12_norm hτ hp.1)).2.2.2.2.1)).div_const 2
          exact (((hlq_cont.comp continuousOn_fst fun p hp => hp.1).add
            (hu.clog fun p hp => (cardanoU_near_one (c := -Complex.exp (hLog τ p.1)) hb' (by
              rw [norm_neg, homLogNegC0_exp hτ hp.1]
              exact homLoop0_one_sub_pow12_norm hτ hp.1)).2.2.1)).div_const 3).add
                continuousOn_const
        have hq : ContinuousOn (fun p : ℝ × ℝ =>
            Complex.exp (cFlq b' (hLog τ p.1) shift)) D :=
          Complex.continuous_exp.comp_continuousOn hflq
        have hz_ne : zt3 ≠ 0 := fun h0 => by
          have := zeta3_cubed; rw [h0] at this; norm_num at this
        have hrt : ∀ j : ℕ, ContinuousOn (fun p : ℝ × ℝ =>
            cRt b' (Complex.exp (cFlq b' (hLog τ p.1) shift)) j) D :=
          fun j => (continuousOn_const.mul hq).add (continuousOn_const.div
            (continuousOn_const.mul hq) fun _ _ =>
              mul_ne_zero (pow_ne_zero j hz_ne) (Complex.exp_ne_zero _))
        have hzA : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) - I * (ηFn p.1 : ℂ)) D :=
          (Complex.continuous_ofReal.comp_continuousOn continuousOn_snd).sub
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (hη_cont.comp continuousOn_fst fun p hp => hp.1)))
        have hrat : ContinuousOn (fun p : ℝ × ℝ =>
            cRat b' (Complex.exp (cFlq b' (hLog τ p.1) shift))
              ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) D :=
          (((((hrt 0).add (hrt 1)).div_const 2).add
            ((((hrt 0).sub (hrt 1)).div_const 2).mul
              (Complex.continuous_cos.comp_continuousOn hzA))).sub (hrt 2)).div
            (continuousOn_const.mul hq) fun _ _ =>
              mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz_ne))
                (Complex.exp_ne_zero _)
        have hsq : ContinuousOn (fun p : ℝ × ℝ =>
            cSqr b' (hLog τ p.1) shift
              ((p.2 : ℂ) - I * (ηFn p.1 : ℂ))) D :=
          (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hflq.div_const 2))).mul
            (hrat.cpow_const fun p hp => Complex.mem_slitPlane_iff.mpr (Or.inl (by
              linarith [cardanoRatio_re_pos hb' (by
                rw [homLogNegC0_exp hτ hp.1]; exact homLoop0_one_sub_pow12_norm hτ hp.1)
                shift (hη_bd p.1 hp.1) p.2])))
        refine continuousOn_const.div hsq fun p hp => ?_
        simp only [cSqr]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) hz_ne)
          (Complex.exp_ne_zero _)) fun h0 => ?_
        · exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
        · have hre := cardanoRatio_re_pos hb' (by
            rw [homLogNegC0_exp hτ hp.1]; exact homLoop0_one_sub_pow12_norm hτ hp.1)
            shift (hη_bd p.1 hp.1) p.2
          have hne : cRat b' (Complex.exp (cFlq b' (hLog τ p.1) shift))
              ((p.2 : ℂ) - I * (ηFn p.1 : ℂ)) ≠ 0 := fun hr => by
            rw [hr, Complex.zero_re] at hre; norm_num at hre
          rw [Complex.cpow_def_of_ne_zero hne] at h0; exact Complex.exp_ne_zero _ h0
      obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hfc_cont
      have hbl_bd : ∀ s ∈ S0, ‖deriv bl s‖ ≤ 20 := by
        intro s hs
        have hrb := homRad_bounds hτ
        have hnbp : ‖hBp τ‖ ≤ 1 :=
          le_trans (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).1 (by linarith [loopRad_pos, hrb.1])
        have hne0 : ‖hE0 τ‖ ≤ 1 :=
          le_trans (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).2.1 (by linarith [loopRad_pos, hrb.1])
        have hne1 : ‖hE1 τ‖ ≤ 1 :=
          le_trans (norm_homSeg_le hτ ⟨le_rfl, zero_le_one⟩).2.2.1 (by linarith [loopRad_pos,
            hrb.1])
        have hd0 : ‖deriv (hLp τ) s‖ ≤ 20 := by
          rcases mem_open_seg_of_not_mem_part hs with h | h | h | h | h | h
          · have hd : HasDerivAt (hLp τ) (6 * (hE0 τ - hBp τ)) s := by
              have hf : HasDerivAt (fun x : ℝ =>
                  ((1 - 6 * x : ℝ) : ℂ) * hBp τ + ((6 * x : ℝ) : ℂ) * hE0 τ)
                  (6 * (hE0 τ - hBp τ)) s := by
                have h1 := ((hasDerivAt_id' s).const_mul 6).const_sub 1
                have h2 := (hasDerivAt_id' s).const_mul 6
                exact (((hasDerivAt_ofReal_comp h1).mul_const (hBp τ)).add
                  ((hasDerivAt_ofReal_comp h2).mul_const (hE0 τ))).congr_deriv (by push_cast; ring)
              exact hf.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds h.2)
                fun x hx => by simp only [hLp, le_of_lt (show x < 1 / 6 from hx), ↓reduceIte])
            rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
            linarith [norm_sub_le (hE0 τ) (hBp τ)]
          · have hd : HasDerivAt (hLp τ)
                (-(hRd τ : ℂ) * (I * (12 * pi : ℂ)) *
                  Complex.exp (I *
                    ((-(τ * aSh) + 2 * pi * (6 * s - 1) : ℝ) : ℂ))) s := by
              have hph : HasDerivAt (fun x : ℝ =>
                  -(τ * aSh) + 2 * pi * (6 * x - 1)) (12 * pi) s := by
                exact (((((hasDerivAt_id' s).const_mul 6).sub_const 1).const_mul
                  (2 * pi)).const_add (-(τ * aSh))).congr_deriv (by ring)
              have he := (Complex.hasDerivAt_exp _).comp s
                ((hasDerivAt_ofReal_comp hph).const_mul I)
              have hf := (he.const_mul (hRd τ : ℂ)).const_sub (1 : ℂ)
              refine (hf.congr_of_eventuallyEq (eventually_of_mem
                (Ioo_mem_nhds h.1 h.2) fun x hx => by
                  simp only [hLp, not_le.mpr hx.1, hx.2.le, ↓reduceIte]; rfl)).congr_deriv ?_
              push_cast; ring
            rw [hd.deriv, norm_mul, norm_mul, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [loopRad_pos, hrb.1]), norm_mul, Complex.norm_I,
              one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
              show ‖(12 * pi : ℂ)‖ = 12 * pi by
                rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]]
            have hpi : pi < 4 := Real.pi_lt_four
            have hrl : hRd τ ≤ 1 / 100 := le_trans hrb.2 (by unfold lRd; norm_num)
            nlinarith [loopRad_pos, hrb.1]
          · have hd : HasDerivAt (hLp τ) (6 * (hBp τ - hE0 τ)) s := by
              have h1 := (((hasDerivAt_id' s).const_mul 6).sub_const 2).const_sub 1
              have h2 := ((hasDerivAt_id' s).const_mul 6).sub_const 2
              have hf : HasDerivAt (fun x : ℝ =>
                  ((1 - (6 * x - 2) : ℝ) : ℂ) * hE0 τ +
                    ((6 * x - 2 : ℝ) : ℂ) * hBp τ)
                  (6 * (hBp τ - hE0 τ)) s := by
                exact (((hasDerivAt_ofReal_comp h1).mul_const (hE0 τ)).add
                  ((hasDerivAt_ofReal_comp h2).mul_const (hBp τ))).congr_deriv (by push_cast; ring)
              exact hf.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds h.1 h.2)
                fun x hx => by simp only [hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
                  not_le.mpr hx.1, hx.2.le, ↓reduceIte])
            rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
            linarith [norm_sub_le (hBp τ) (hE0 τ)]
          · have hd : HasDerivAt (hLp τ) (6 * (hE1 τ - hBp τ)) s := by
              have h1 := (((hasDerivAt_id' s).const_mul 6).sub_const 3).const_sub 1
              have h2 := ((hasDerivAt_id' s).const_mul 6).sub_const 3
              have hf : HasDerivAt (fun x : ℝ =>
                  ((1 - (6 * x - 3) : ℝ) : ℂ) * hBp τ +
                    ((6 * x - 3 : ℝ) : ℂ) * hE1 τ)
                  (6 * (hE1 τ - hBp τ)) s := by
                exact (((hasDerivAt_ofReal_comp h1).mul_const (hBp τ)).add
                  ((hasDerivAt_ofReal_comp h2).mul_const (hE1 τ))).congr_deriv (by push_cast; ring)
              exact hf.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds h.1 h.2)
                fun x hx => by simp only [hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
                  show ¬(x ≤ 2 / 6) by linarith [hx.1], not_le.mpr hx.1, hx.2.le, ↓reduceIte])
            rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
            linarith [norm_sub_le (hE1 τ) (hBp τ)]
          · have hd : HasDerivAt (hLp τ)
                (x12 * ((hRd τ : ℂ) * (I * (12 * pi : ℂ)) *
                  Complex.exp (I *
                    ((τ * aSh - 2 * pi * (6 * s - 4) : ℝ) : ℂ)))) s := by
              have hph : HasDerivAt (fun x : ℝ =>
                  τ * aSh - 2 * pi * (6 * x - 4)) (-(12 * pi)) s := by
                exact (((((hasDerivAt_id' s).const_mul 6).sub_const 4).const_mul
                  (2 * pi)).const_sub (τ * aSh)).congr_deriv (by ring)
              have he := (Complex.hasDerivAt_exp _).comp s
                ((hasDerivAt_ofReal_comp hph).const_mul I)
              have hf := ((he.const_mul (hRd τ : ℂ)).const_sub (1 : ℂ)).const_mul x12
              refine (hf.congr_of_eventuallyEq (eventually_of_mem
                (Ioo_mem_nhds h.1 h.2) fun x hx => by
                  rw [hLp, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
                    if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1), if_pos hx.2.le];
                      rfl)).congr_deriv ?_
              push_cast; ring
            rw [hd.deriv, norm_mul, norm_xi12, one_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [loopRad_pos, hrb.1]), norm_mul, Complex.norm_I,
              one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
              show ‖(12 * pi : ℂ)‖ = 12 * pi by
                rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]]
            have hpi : pi < 4 := Real.pi_lt_four
            have hrl : hRd τ ≤ 1 / 100 := le_trans hrb.2 (by unfold lRd; norm_num)
            nlinarith [loopRad_pos, hrb.1]
          · have hd : HasDerivAt (hLp τ) (6 * (hBp τ - hE1 τ)) s := by
              have h1 := (((hasDerivAt_id' s).const_mul 6).sub_const 5).const_sub 1
              have h2 := ((hasDerivAt_id' s).const_mul 6).sub_const 5
              have hf : HasDerivAt (fun x : ℝ =>
                  ((1 - (6 * x - 5) : ℝ) : ℂ) * hE1 τ +
                    ((6 * x - 5 : ℝ) : ℂ) * hBp τ)
                  (6 * (hBp τ - hE1 τ)) s := by
                exact (((hasDerivAt_ofReal_comp h1).mul_const (hE1 τ)).add
                  ((hasDerivAt_ofReal_comp h2).mul_const (hBp τ))).congr_deriv (by push_cast; ring)
              exact hf.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds h.1)
                fun x hx => by
                  have hx' : 5 / 6 < x := hx
                  rw [hLp, if_neg (by linarith), if_neg (by linarith),
                    if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hx')])
            rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
            linarith [norm_sub_le (hBp τ) (hE1 τ)]
        simpa [bl, deriv_const_mul_field, norm_mul, norm_pow, norm_xi12] using hd0
      have hopen_sub : IsOpen (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) :=
        (isOpen_Ioo.sdiff lPt.finite_toSet.isClosed).prod isOpen_Ioo
      have hcont_sub : ContinuousOn
          (Function.uncurry (holoFormPullback (k3S b) bl fm))
          (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) := by
        have hsub : S0 ×ˢ Ioo (0 : ℝ) (2 * pi) ⊆ D :=
          Set.prod_mono (fun s hs => ⟨hs.1.1.le, hs.1.2.le⟩) Set.Ioo_subset_Icc_self
        have hdb : ContinuousOn (fun p : ℝ × ℝ => deriv bl p.1)
            (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) := by
          have h1 : ContDiffOn ℝ 1 bl S0 := fun s hs =>
            (contDiffAt_const.mul (homLoop0_contDiffAt hτ hs).1).contDiffWithinAt
          exact (h1.continuousOn_deriv_of_isOpen
            (isOpen_Ioo.sdiff lPt.finite_toSet.isClosed) le_rfl).comp
            continuousOn_fst fun p hp => hp.1
        refine ((hfc_cont.mono hsub).mul hdb).congr fun ⟨s, θ⟩ hp => ?_
        simp only [Function.uncurry, holoFormPullback, ← hsurf]
        rw [cardanoFiber_formCoeff hb' (by rw [hpow12]; exact homLogNegC0_exp hτ (hsub hp).1)
          (by rw [hpow12]; exact homLoop0_one_sub_pow12_norm hτ (hsub hp).1)
          shift (hη_bd s (hsub hp).1) θ]; rfl
      have hnull : volume (D \ (S0 ×ˢ Ioo (0 : ℝ) (2 * pi))) = 0 := by
        have hsub : D \ (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) ⊆
            ((({0, 1} ∪ (lPt : Set ℝ)) ×ˢ univ) ∪
              (univ ×ˢ ({0, 2 * pi} : Set ℝ))) := by
          rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hnot⟩
          by_cases hs0 : s ∈ S0
          · right; refine ⟨trivial, ?_⟩
            have : θ ∉ Ioo 0 (2 * pi) := fun h => hnot ⟨hs0, h⟩
            rcases eq_or_lt_of_le hθ.1 with rfl | h1
            · simp
            · rcases eq_or_lt_of_le hθ.2 with rfl | h2
              · simp
              · exact absurd ⟨h1, h2⟩ this
          · left; refine ⟨?_, trivial⟩
            by_cases hp : s ∈ (lPt : Set ℝ)
            · exact Or.inr hp
            · left
              have : s ∉ Ioo 0 1 := fun h => hs0 ⟨h, hp⟩
              rcases eq_or_lt_of_le hs.1 with rfl | h1
              · simp
              · rcases eq_or_lt_of_le hs.2 with rfl | h2
                · simp
                · exact absurd ⟨h1, h2⟩ this
        refine measure_mono_null hsub (MeasureTheory.measure_union_null ?_ ?_)
        · rw [Measure.volume_eq_prod, Measure.prod_prod]
          have hf : (({0, 1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
            ((Set.finite_singleton (1 : ℝ)).insert 0).union lPt.finite_toSet
          simp [(hf.measure_zero volume)]
        · rw [Measure.volume_eq_prod, Measure.prod_prod]
          have hf : ({0, 2 * pi} : Set ℝ).Finite :=
            (Set.finite_singleton (2 * pi)).insert 0
          simp [(hf.measure_zero volume)]
      have hint_sub : IntegrableOn
          (Function.uncurry (holoFormPullback (k3S b) bl fm))
          (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) volume := by
        have hfin : volume (S0 ×ˢ Ioo (0 : ℝ) (2 * pi)) < ⊤ :=
          lt_of_le_of_lt (MeasureTheory.measure_mono
            (Set.prod_mono (show S0 ⊆ Icc 0 1 from fun s hs => ⟨hs.1.1.le,
              hs.1.2.le⟩) Set.Ioo_subset_Icc_self))
            (isCompact_Icc.prod isCompact_Icc).measure_lt_top
        refine IntegrableOn.of_bound hfin
          (hcont_sub.aestronglyMeasurable hopen_sub.measurableSet) (max M₁ 0 * 20) ?_
        filter_upwards [ae_restrict_mem hopen_sub.measurableSet] with ⟨s, θ⟩ hp
        have hD : (s, θ) ∈ D := ⟨⟨hp.1.1.1.le, hp.1.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
        simp only [Function.uncurry, holoFormPullback, ← hsurf]
        rw [cardanoFiber_formCoeff hb' (by rw [hpow12]; exact homLogNegC0_exp hτ hD.1)
          (by rw [hpow12]; exact homLoop0_one_sub_pow12_norm hτ hD.1)
          shift (hη_bd s hD.1) θ, norm_mul]
        exact mul_le_mul (le_trans (hM₁ (s, θ) hD) (le_max_left _ _))
          (hbl_bd s hp.1) (norm_nonneg _) (le_max_right _ _)
      exact hint_sub.congr_set_ae (ae_eq_set.mpr
        ⟨hnull, measure_mono_null
          (show (S0 ×ˢ Ioo 0 (2 * pi)) \ D ⊆ ∅ from fun p hp =>
            hp.2 ⟨⟨hp.1.1.1.1.le, hp.1.1.1.2.le⟩, ⟨hp.1.2.1.le, hp.1.2.2.le⟩⟩)
            measure_empty⟩) }

private noncomputable def k3C (b : ℂ) (k : Fin 20) : ClosedFiberedCycle (k3S b) :=
  mkCyc b (k.1 / 2) (k.1 % 2) 0 ⟨le_rfl, zero_le_one⟩ (fun _ => 0)
    continuousOn_const rfl (fun _ _ => by norm_num) contDiffOn_const

private noncomputable def pInt (shift : ℕ) (b : ℂ) (s θ : ℝ) : ℂ :=
  ((I / 2) /
      cSqr b (hLog 0 s) shift (θ : ℂ)) *
    deriv (hLp 0) s

private noncomputable def pBase (shift : ℕ) (b : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * pi), pInt shift b s θ

private lemma k3Cycle_period_eq {b : ℂ} (hb : ‖b‖ < bR0) (k : Fin 20) :
    closedCyclePeriod (k3S b) (k3C b k) =
      x12 ^ (k.1 / 2) * pBase (k.1 % 2) b := by
  unfold closedCyclePeriod pBase
  rw [← intervalIntegral.integral_const_mul]
  have hS0_ae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
      s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) := by
    have hfin : (({1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
      (Set.finite_singleton 1).union lPt.finite_toSet
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with s hs hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    refine ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 => hs (Or.inl (by simp [h1]))⟩,
      fun hp => hs (Or.inr hp)⟩
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hS0_ae] with s hs hmem
  have hs0 := hs hmem
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.1.1.le, hs0.1.2.le⟩
  rw [← intervalIntegral.integral_const_mul]
  refine integral_congr fun θ _ => ?_
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbl_d : deriv (fun x => x12 ^ (k.1 / 2) * hLp 0 x) s =
      x12 ^ (k.1 / 2) * deriv (hLp 0) s :=
    deriv_const_mul_field (x12 ^ (k.1 / 2))
  have hpow : (x12 ^ (k.1 / 2) * hLp 0 s) ^ 12 = (hLp 0 s) ^ 12 := by
    rw [mul_pow, ← pow_mul, mul_comm _ 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  simp only [k3C, mkCyc, holoFormPullback, clampBase_eq hb, pInt]
  rw [cardanoFiber_formCoeff hb (by rw [hpow]; exact homLogNegC0_exp hτ0 hsIcc)
    (by rw [hpow]; exact homLoop0_one_sub_pow12_norm hτ0 hsIcc) (k.1 % 2) (by norm_num) θ,
    hbl_d]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]; ring

private lemma homLoop0_zero_circle_deriv {s : ℝ}
    (hs : s ∈ Ioo (1 / 6 : ℝ) (2 / 6) ∨ s ∈ Ioo (4 / 6 : ℝ) (5 / 6)) :
    ‖deriv (hLp 0) s‖ = 12 * pi * lRd := by
  rcases hs with h | h
  · have hph : HasDerivAt (fun x : ℝ => 2 * pi * (6 * x - 1)) (12 * pi) s := by
      have h0 := (((hasDerivAt_id' s).const_mul 6).sub_const 1).const_mul (2 * pi)
      exact h0.congr_deriv (by ring)
    have he := (Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_ofReal_comp hph).const_mul I)
    have hd : HasDerivAt (hLp 0) (-(lRd : ℂ) * (I * (12 * pi : ℂ)) *
        Complex.exp (I * ((2 * pi * (6 * s - 1) : ℝ) : ℂ))) s :=
      (((he.const_mul (lRd : ℂ)).const_sub 1).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          rw [hLp, if_neg (not_le.mpr hx.1), if_pos hx.2.le]; dsimp [hRd, Function.comp]; push_cast;
          ring)).congr_deriv (by push_cast; ring)
    rw [hd.deriv, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg loopRad_pos.le, norm_mul, Complex.norm_I, one_mul,
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
      show ‖(12 * pi : ℂ)‖ = 12 * pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]]
    ring
  · have hph : HasDerivAt (fun x : ℝ => -(2 * pi * (6 * x - 4))) (-(12 * pi)) s := by
      have h0 := ((((hasDerivAt_id' s).const_mul 6).sub_const 4).const_mul (2 * pi)).neg
      exact h0.congr_deriv (by ring)
    have he := (Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_ofReal_comp hph).const_mul I)
    have hd : HasDerivAt (hLp 0) (x12 * ((lRd : ℂ) * (I * (12 * pi : ℂ)) *
        Complex.exp (I * ((-(2 * pi * (6 * s - 4)) : ℝ) : ℂ)))) s :=
      ((((he.const_mul (lRd : ℂ)).const_sub 1).const_mul x12).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          rw [hLp, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
            if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1), if_pos hx.2.le]
          dsimp [hRd, Function.comp]; push_cast; ring)).congr_deriv (by push_cast; ring)
    rw [hd.deriv, norm_mul, norm_xi12, one_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg loopRad_pos.le, norm_mul, Complex.norm_I, one_mul,
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
      show ‖(12 * pi : ℂ)‖ = 12 * pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]]
    ring

private lemma homLoop0_zero_rad {x : ℝ} :
    (x ≤ 1 / 6 → hLp 0 x = ((6 * x : ℝ) : ℂ) * ((1 - lRd : ℝ) : ℂ) ∧
      hE0 0 = ((1 - lRd : ℝ) : ℂ)) ∧
    (2 / 6 < x → x ≤ 3 / 6 → hLp 0 x = ((3 - 6 * x : ℝ) : ℂ) * ((1 - lRd : ℝ) : ℂ)) ∧
    (3 / 6 < x → x ≤ 4 / 6 →
      hLp 0 x = x12 * (((6 * x - 3 : ℝ) : ℂ) * ((1 - lRd : ℝ) : ℂ))) ∧
    (5 / 6 < x →
      hLp 0 x = x12 * (((6 - 6 * x : ℝ) : ℂ) * ((1 - lRd : ℝ) : ℂ))) := by
  have he0 : hE0 0 = ((1 - lRd : ℝ) : ℂ) := by
    simp only [hE0, hRd, zero_div, sub_zero, one_mul, zero_mul, neg_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
  have he1 : hE1 0 = x12 * ((1 - lRd : ℝ) : ℂ) := by simp only [hE1, hRd, zero_div, sub_zero,
    one_mul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
  have hb0 : hBp 0 = 0 := by simp [hBp]
  refine ⟨fun h => ⟨?_, he0⟩, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · simp only [hLp, h, ↓reduceIte, hb0, he0]; push_cast; ring
  · simp only [hLp, show ¬(x ≤ 1 / 6) by linarith, not_le.mpr h1, h2, ↓reduceIte, hb0, he0]
    push_cast; ring
  · simp only [hLp, show ¬(x ≤ 1 / 6) by linarith, show ¬(x ≤ 2 / 6) by linarith,
      not_le.mpr h1, h2, ↓reduceIte, hb0, he1]; push_cast; ring
  · simp only [hLp, show ¬(x ≤ 1 / 6) by linarith, show ¬(x ≤ 2 / 6) by linarith,
      show ¬(x ≤ 3 / 6) by linarith, show ¬(x ≤ 4 / 6) by linarith, not_le.mpr h1, ↓reduceIte,
      hb0, he1]; push_cast; ring

private lemma homLoop0_zero_deriv_le {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ)) :
    ‖deriv (hLp 0) s‖ ≤ 20 := by
  have he0 : ‖hE0 0‖ ≤ 1 := by
    have he : hE0 0 = ((1 - lRd : ℝ) : ℂ) := by
      simp [hE0, hRd]
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by unfold lRd; norm_num)]
    linarith [loopRad_pos]
  have he1 : ‖hE1 0‖ ≤ 1 := by
    simpa [hE1, hE0, norm_mul, norm_xi12] using he0
  rcases mem_open_seg_of_not_mem_part hs with h | h | h | h | h | h
  · have hd : HasDerivAt (hLp 0) (6 * hE0 0) s :=
      (((hasDerivAt_ofReal_comp ((hasDerivAt_id' s).const_mul 6)).mul_const
        (hE0 0)).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds h.2)
          fun x (hx : x < 1 / 6) => by dsimp; rw [(homLoop0_zero_rad.1 (le_of_lt hx)).1,
            (homLoop0_zero_rad.1 (show (0 : ℝ) ≤ 1 / 6 by norm_num)).2])).congr_deriv
        (by push_cast; ring)
    rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith
  · rw [homLoop0_zero_circle_deriv (Or.inl h)]
    have := Real.pi_lt_four; unfold lRd; nlinarith
  · have hd : HasDerivAt (hLp 0) (-6 * hE0 0) s :=
      (((hasDerivAt_ofReal_comp
        ((((hasDerivAt_id' s).const_mul 6).sub_const 2).const_sub 1)).mul_const
        (hE0 0)).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds h.1 h.2)
          fun x (hx : x ∈ Ioo (2 / 6 : ℝ) (3 / 6)) => by
            dsimp
            rw [homLoop0_zero_rad.2.1 hx.1 hx.2.le, (homLoop0_zero_rad.1 (show (0 : ℝ) ≤ 1 / 6 by
            norm_num)).2]; push_cast; ring)).congr_deriv (by push_cast; ring)
    rw [hd.deriv, norm_mul, show ‖(-6 : ℂ)‖ = 6 by norm_num]; linarith
  · have hd : HasDerivAt (hLp 0) (6 * hE1 0) s :=
      (((hasDerivAt_ofReal_comp
        (((hasDerivAt_id' s).const_mul 6).sub_const 3)).mul_const
        (hE1 0)).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds h.1 h.2)
          fun x (hx : x ∈ Ioo (3 / 6 : ℝ) (4 / 6)) => by
            have he1' : hE1 0 = x12 * ((1 - lRd : ℝ) : ℂ) := by
              simp only [hE1, hRd, zero_div, sub_zero, one_mul, zero_mul, Complex.ofReal_zero,
                mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
            dsimp; rw [homLoop0_zero_rad.2.2.1 hx.1 hx.2.le, he1']; push_cast; ring)).congr_deriv
        (by push_cast; ring)
    rw [hd.deriv, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith
  · rw [homLoop0_zero_circle_deriv (Or.inr h)]
    have := Real.pi_lt_four; unfold lRd; nlinarith
  · have hd : HasDerivAt (hLp 0) (-6 * hE1 0) s := by
          have h1 := (((hasDerivAt_id' s).const_mul 6).sub_const 5).const_sub 1
          have hf : HasDerivAt (fun x : ℝ => ((1 - (6 * x - 5) : ℝ) : ℂ) * hE1 0)
              (-6 * hE1 0) s := by
            exact ((hasDerivAt_ofReal_comp h1).mul_const (hE1 0)).congr_deriv (by push_cast; ring)
          exact hf.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds h.1)
            fun x (hx : 5 / 6 < x) => by
              have he1' : hE1 0 = x12 * ((1 - lRd : ℝ) : ℂ) := by
                simp only [hE1, hRd, zero_div, sub_zero, one_mul, zero_mul, Complex.ofReal_zero,
                  mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
              dsimp; rw [homLoop0_zero_rad.2.2.2 hx, he1']; push_cast; ring)
    rw [hd.deriv, norm_mul, show ‖(-6 : ℂ)‖ = 6 by norm_num]; linarith

private lemma norm_cardanoIntegrand_le {b : ℂ} (hb : ‖b‖ < bR0) (shift : ℕ)
    {s : ℝ} (hs0 : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ)) (θ : ℝ) :
    ‖pInt shift b s θ‖ ≤ 20 * (lRd / 8) ^ (-(1 : ℝ) / 6) := by
  unfold pInt
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.1.1.le, hs0.1.2.le⟩
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set lq := hLog 0 s
  have hc : lRd / 4 ≤ ‖Complex.exp lq‖ := by
    rw [homLogNegC0_exp hτ0 hs]; exact homLoop0_one_sub_pow12_norm hτ0 hs
  set flq := cFlq b lq shift
  set q := Complex.exp flq
  set rat := cRat b q (θ : ℂ)
  have hrat_re : (1 : ℝ) / 2 ≤ rat.re := by
    simpa [rat, q, flq] using cardanoRatio_re_pos hb hc shift
      (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) θ
  have hrat_n : (1 : ℝ) / 2 ≤ ‖rat‖ :=
    le_trans hrat_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hrat_sq : (1 : ℝ) / 2 ≤ ‖rat ^ ((1 : ℂ) / 2)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), ← norm_pow, ← Complex.cpow_nat_mul,
      show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring, Complex.cpow_one]
    linarith
  have hq3 : lRd / 8 ≤ ‖q‖ ^ 3 := by
    rcases cardanoU_near_one (c := -Complex.exp lq) hb (by simpa using hc) with
      ⟨_, hu_re, _, hu_ne, _, _⟩
    have hq3e : q ^ 3 = Complex.exp lq * cU b (-Complex.exp lq) := by
      simp only [q, flq, cFlq, ← Complex.exp_nat_mul]
      rw [show (3 : ℕ) * ((lq + Complex.log (cU b (-Complex.exp lq))) / 3 +
            I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ)) =
          lq + Complex.log (cU b (-Complex.exp lq)) +
            (shift : ℂ) * (2 * pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
        Complex.exp_two_pi_mul_I, one_pow, mul_one, Complex.exp_log hu_ne]
    have hun : (1 : ℝ) / 2 ≤ ‖cU b (-Complex.exp lq)‖ :=
      le_trans hu_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    rw [← norm_pow, hq3e, norm_mul]
    calc lRd / 8 = (lRd / 4) * (1 / 2) := by ring
      _ ≤ ‖Complex.exp lq‖ * ‖cU b (-Complex.exp lq)‖ :=
          mul_le_mul hc hun (by norm_num) (by linarith [loopRad_pos])
  have hdt : ‖deriv (hLp 0) s‖ ≤ 20 := homLoop0_zero_deriv_le hs0
  have heq_sq : ‖Complex.exp (flq / 2)‖ = ‖q‖ ^ ((1 : ℝ) / 2) := by
    rw [Complex.norm_exp, Complex.div_ofNat_re,
      Real.rpow_def_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)),
      Complex.norm_exp, Real.log_exp]; congr 1; ring
  have hqh : (lRd / 8) ^ ((1 : ℝ) / 6) ≤ ‖Complex.exp (flq / 2)‖ := by
    rw [heq_sq]
    calc (lRd / 8) ^ ((1 : ℝ) / 6)
        ≤ (‖q‖ ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by linarith [loopRad_pos]) hq3 (by norm_num)
      _ = ‖q‖ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hsq_lb : (1 / 2) * (lRd / 8) ^ ((1 : ℝ) / 6) ≤
      ‖cSqr b lq shift (θ : ℂ)‖ := by
    simp only [cSqr, norm_mul, Complex.norm_I, mul_one,
      show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow],
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs32 : (1 : ℝ) ≤ sqrt (3 / 2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc (1 / 2) * (lRd / 8) ^ ((1 : ℝ) / 6)
        = 1 * (lRd / 8) ^ ((1 : ℝ) / 6) * (1 / 2) := by ring
      _ ≤ sqrt (3 / 2) * ‖Complex.exp (flq / 2)‖ * ‖rat ^ ((1 : ℂ) / 2)‖ :=
          mul_le_mul (mul_le_mul hs32 hqh
            (Real.rpow_nonneg (by linarith [loopRad_pos]) _) (Real.sqrt_nonneg _))
            hrat_sq (by norm_num) (by positivity)
  have hpos_r : 0 < (lRd / 8) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by linarith [loopRad_pos]) _
  simp only [norm_mul, norm_div, Complex.norm_I,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hdiv : (1 / 2 : ℝ) / ‖cSqr b lq shift (θ : ℂ)‖ ≤
      (lRd / 8) ^ (-(1 : ℝ) / 6) := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hsq_lb),
      show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring,
      Real.rpow_neg (by linarith [loopRad_pos])]
    calc (1 : ℝ) / 2 = ((lRd / 8) ^ ((1 : ℝ) / 6))⁻¹ *
          ((1 / 2) * (lRd / 8) ^ ((1 : ℝ) / 6)) := by field_simp
      _ ≤ ((lRd / 8) ^ ((1 : ℝ) / 6))⁻¹ * ‖cSqr b lq shift (θ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hsq_lb (by positivity)
  rw [mul_comm (20 : ℝ)]
  exact mul_le_mul hdiv hdt (norm_nonneg _) (Real.rpow_nonneg (by linarith [loopRad_pos]) _)

private lemma pBase_hasDerivAt (shift : ℕ) {b₀ : ℂ} (hb₀ : ‖b₀‖ < bR0 / 3) :
    HasDerivAt (pBase shift)
      (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * pi),
        deriv (fun z => pInt shift z s θ) b₀) b₀ := by
  let M₀ : ℝ := 20 * (lRd / 8) ^ (-(1 : ℝ) / 6)
  let R₀ : ℝ := bR0 / 4
  let B₁ : ℝ := M₀ / R₀
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [baseRad0_pos]
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity [loopRad_pos]
  have hB₁ : 0 ≤ B₁ := div_nonneg hM₀ hR₀.le
  let S0 : Set ℝ := Ioo 0 1 \ (lPt : Set ℝ)
  have hS0_open : IsOpen S0 := isOpen_Ioo.sdiff lPt.finite_toSet.isClosed
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hS0_ae : ∀ᵐ s ∂volume.restrict (uIoc (0 : ℝ) 1), s ∈ S0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hfin : (({1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
      (Set.finite_singleton 1).union lPt.finite_toSet
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with s hs hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    exact ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 => hs (Or.inl (by simp [h1]))⟩,
      fun hp => hs (Or.inr hp)⟩
  have hdiff_pt : ∀ z : ℂ, ‖z‖ < (7 : ℝ) / 8 * bR0 → ∀ s ∈ S0, ∀ θ : ℝ,
      DifferentiableAt ℂ (fun w => pInt shift w s θ) z := by
    intro z hz s hs θ
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.le, hs.1.2.le⟩
    have hc : lRd / 4 ≤ ‖Complex.exp (hLog 0 s)‖ := by
      rw [homLogNegC0_exp hτ0 hsI]; exact homLoop0_one_sub_pow12_norm hτ0 hsI
    have hz' : ‖z‖ < bR0 := lt_trans hz (by linarith [baseRad0_pos])
    set lq := hLog 0 s
    rcases cardanoU_near_one (c := -Complex.exp lq) hz' (by simpa using hc) with ⟨_, _, hu_sl, _,
      hz_sl, _⟩
    have harg : DifferentiableAt ℂ (fun w => (1 : ℂ) - 4 * w ^ 3 / (-Complex.exp lq) ^ 2) z :=
      (differentiableAt_const 1).sub (((differentiableAt_id.pow 3).const_mul 4).div_const _)
    have hu : DifferentiableAt ℂ (fun w => cU w (-Complex.exp lq)) z :=
      ((differentiableAt_const 1).add (harg.cpow_const hz_sl)).div_const 2
    have hflq : DifferentiableAt ℂ (fun w => cFlq w lq shift) z :=
      (((differentiableAt_const lq).add (hu.clog hu_sl)).div_const 3).add
        (differentiableAt_const _)
    have hq : DifferentiableAt ℂ (fun w => Complex.exp (cFlq w lq shift)) z := hflq.cexp
    have hz3_ne : zt3 ≠ 0 := fun h0 => by
      have := zeta3_cubed; rw [h0] at this; norm_num at this
    have hrt : ∀ j : ℕ, DifferentiableAt ℂ
        (fun w => cRt w (Complex.exp (cFlq w lq shift)) j) z := fun j =>
      (hq.const_mul _).add (differentiableAt_id.div (hq.const_mul _)
        (mul_ne_zero (pow_ne_zero j hz3_ne) (Complex.exp_ne_zero _)))
    have hx : DifferentiableAt ℂ (fun w =>
        let q := Complex.exp (cFlq w lq shift)
        (cRt w q 0 + cRt w q 1) / 2 +
          (cRt w q 0 - cRt w q 1) / 2 * Complex.cos (θ : ℂ)) z :=
      (((hrt 0).add (hrt 1)).div_const 2).add
        ((((hrt 0).sub (hrt 1)).div_const 2).mul_const _)
    have hrat : DifferentiableAt ℂ
        (fun w => cRat w (Complex.exp (cFlq w lq shift)) (θ : ℂ)) z :=
      (hx.sub (hrt 2)).div (hq.const_mul _)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz3_ne)) (Complex.exp_ne_zero _))
    have hrat_sl : cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ) ∈
        slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num)
        (by
          have hrp := cardanoRatio_re_pos hz' hc shift (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) θ
          simpa using hrp)))
    have hsq : DifferentiableAt ℂ (fun w => cSqr w lq shift (θ : ℂ)) z :=
      ((hflq.div_const 2).cexp.const_mul _).mul (hrat.cpow_const hrat_sl)
    have hsq_ne : cSqr z lq shift (θ : ℂ) ≠ 0 := by
      simp only [cSqr]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) hz3_ne)
        (Complex.exp_ne_zero _)) fun h0 => ?_
      · exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
      · rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hrat_sl)] at h0
        exact Complex.exp_ne_zero _ h0
    exact ((differentiableAt_const _).div hsq hsq_ne).mul_const _
  have hcauchy : ∀ z : ℂ, ‖z‖ < bR0 / 2 → ∀ s ∈ S0, ∀ θ : ℝ,
      ‖deriv (fun w => pInt shift w s θ) z‖ ≤ B₁ := by
    intro z hz s hs θ
    have hsub : Metric.closedBall z R₀ ⊆ Metric.ball 0 ((7 : ℝ) / 8 * bR0) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
      dsimp [R₀] at hw; linarith [baseRad0_pos]
    have hdo : DifferentiableOn ℂ (fun w => pInt shift w s θ)
        (Metric.closedBall z R₀) :=
      fun w hw => (hdiff_pt w (by simpa using hsub hw) s hs θ).differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun w => pInt shift w s θ) (Metric.ball z R₀) :=
      hdo.diffContOnCl_ball Set.Subset.rfl
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR₀ hdc fun w hw => ?_
    have hw' : ‖w‖ < bR0 := lt_trans (by simpa using hsub (Metric.sphere_subset_closedBall hw))
      (by linarith [baseRad0_pos])
    exact norm_cardanoIntegrand_le hw' shift hs θ
  have hcont_int : ∀ z : ℂ, ‖z‖ < bR0 / 2 →
      ContinuousOn (fun p : ℝ × ℝ => pInt shift z p.1 p.2) (S0 ×ˢ univ) := by
    intro z hz
    have hz' : ‖z‖ < bR0 := lt_trans hz (by linarith [baseRad0_pos])
    have hlq : ContinuousOn (hLog 0) S0 :=
      homLogNegC0_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hτ0, ⟨hs.1.1.le, hs.1.2.le⟩⟩
    have hdb : ContinuousOn (deriv (hLp 0)) S0 :=
      (show ContDiffOn ℝ 1 (hLp 0) S0 from
        fun s hs => (homLoop0_contDiffAt hτ0 hs).1.contDiffWithinAt).continuousOn_deriv_of_isOpen
        hS0_open le_rfl
    have hc_at : ∀ s ∈ S0, lRd / 4 ≤ ‖Complex.exp (hLog 0 s)‖ := fun s hs => by
      rw [homLogNegC0_exp hτ0 ⟨hs.1.1.le, hs.1.2.le⟩]
      exact homLoop0_one_sub_pow12_norm hτ0 ⟨hs.1.1.le, hs.1.2.le⟩
    have hflq : ContinuousOn (fun s => cFlq z (hLog 0 s) shift) S0 := by
      have hc := (Complex.continuous_exp.comp_continuousOn hlq).neg
      have harg : ContinuousOn
          (fun s : ℝ => 1 - 4 * z ^ 3 / (-Complex.exp (hLog 0 s)) ^ 2) S0 :=
        continuousOn_const.sub (continuousOn_const.div (hc.pow 2)
          fun _ _ => pow_ne_zero 2 (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
      have hu : ContinuousOn (fun s : ℝ => cU z (-Complex.exp (hLog 0 s))) S0 :=
        (continuousOn_const.add (harg.cpow_const fun s hs =>
          (cardanoU_near_one (c := -Complex.exp (hLog 0 s)) hz'
            (by simpa using hc_at s hs)).2.2.2.2.1)).div_const 2
      exact ((hlq.add (hu.clog fun s hs =>
        (cardanoU_near_one (c := -Complex.exp (hLog 0 s)) hz' (by
          simpa using hc_at s hs)).2.2.1)).div_const 3).add
        continuousOn_const
    have hq : ContinuousOn (fun p : ℝ × ℝ =>
      Complex.exp (cFlq z (hLog 0 p.1) shift)) (S0 ×ˢ univ) :=
      Complex.continuous_exp.comp_continuousOn (hflq.comp continuousOn_fst fun _ hp => hp.1)
    have hz3_ne : zt3 ≠ 0 := fun h0 => by
      have := zeta3_cubed; rw [h0] at this; norm_num at this
    have hrt : ∀ j : ℕ, ContinuousOn (fun p : ℝ × ℝ =>
        cRt z (Complex.exp (cFlq z (hLog 0 p.1) shift)) j)
        (S0 ×ˢ univ) := fun j =>
      (continuousOn_const.mul hq).add (continuousOn_const.div (continuousOn_const.mul hq)
        fun _ _ => mul_ne_zero (pow_ne_zero j hz3_ne) (Complex.exp_ne_zero _))
    have hcos : ContinuousOn (fun p : ℝ × ℝ => Complex.cos (p.2 : ℂ)) (S0 ×ˢ univ) :=
      (Complex.continuous_cos.comp (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
    have hrat : ContinuousOn (fun p : ℝ × ℝ =>
        cRat z (Complex.exp (cFlq z (hLog 0 p.1) shift)) (p.2 : ℂ))
        (S0 ×ˢ univ) :=
      (((((hrt 0).add (hrt 1)).div_const 2).add
        ((((hrt 0).sub (hrt 1)).div_const 2).mul hcos)).sub (hrt 2)).div
        (continuousOn_const.mul hq) fun _ _ =>
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz3_ne)) (Complex.exp_ne_zero _)
    have hsq : ContinuousOn (fun p : ℝ × ℝ =>
        cSqr z (hLog 0 p.1) shift (p.2 : ℂ)) (S0 ×ˢ univ) :=
      (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        ((hflq.comp continuousOn_fst fun p hp => hp.1).div_const 2))).mul
        (hrat.cpow_const fun p hp => Complex.mem_slitPlane_iff.mpr (Or.inl
          (lt_of_lt_of_le (show (0 : ℝ) < 1 / 2 by norm_num) (by
            have hrp := cardanoRatio_re_pos hz' (hc_at p.1 hp.1) shift
              (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) p.2
            simpa using hrp))))
    refine (continuousOn_const.div hsq fun p hp => ?_).mul
      (hdb.comp continuousOn_fst fun p hp => hp.1)
    simp only [cSqr]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) hz3_ne)
      (Complex.exp_ne_zero _)) fun h0 => ?_
    · exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
    · have hre : (1 : ℝ) / 2 ≤ (cRat z
          (Complex.exp (cFlq z (hLog 0 p.1) shift)) (p.2 : ℂ)).re := by
        simpa using cardanoRatio_re_pos hz' (hc_at p.1 hp.1) shift
          (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) p.2
      rw [Complex.cpow_def_of_ne_zero (fun hr => by
        rw [hr, Complex.zero_re] at hre; norm_num at hre)] at h0
      exact Complex.exp_ne_zero _ h0
  have hinner : ∀ s ∈ S0, ∀ z : ℂ, ‖z‖ < bR0 / 2 →
      HasDerivAt (fun w => ∫ θ in (0 : ℝ)..(2 * pi), pInt shift w s θ)
        (∫ θ in (0 : ℝ)..(2 * pi), deriv (fun w => pInt shift w s θ) z) z := by
    intro s hs z hz
    have hε : 0 < bR0 / 2 - ‖z‖ := sub_pos.mpr hz
    have hball : ∀ w ∈ Metric.ball z (bR0 / 2 - ‖z‖), ‖w‖ < bR0 / 2 := by
      intro w hw; rw [Metric.mem_ball, dist_eq_norm] at hw
      have := norm_add_le z (w - z); simp only [add_sub_cancel] at this; linarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w θ => pInt shift w s θ)
      (F' := fun w θ => deriv (fun u => pInt shift u s θ) w)
      (bound := fun _ => B₁)
      (Metric.ball_mem_nhds z hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact eventually_of_mem (Metric.ball_mem_nhds z hε) fun w hw =>
        ((hcont_int w (hball w hw)).comp (continuousOn_const.prodMk continuousOn_id)
          fun θ _ => ⟨hs, trivial⟩).aestronglyMeasurable measurableSet_uIoc
    · exact ((hcont_int z hz).comp (continuousOn_const.prodMk continuousOn_id)
        fun θ _ => ⟨hs, trivial⟩).intervalIntegrable
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n : ℕ => fun θ : ℝ =>
          ((bR0 / 4 / ((n : ℝ) + 2) : ℝ) : ℂ)⁻¹ *
            (pInt shift (z + ((bR0 / 4 / ((n : ℝ) + 2) : ℝ) : ℂ)) s θ -
              pInt shift z s θ))
        (fun n => by
          set δ : ℝ := bR0 / 4 / ((n : ℝ) + 2)
          have hδ : 0 < δ ∧ δ < bR0 / 4 := ⟨by positivity [baseRad0_pos], by
            dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [baseRad0_pos]⟩
          by_cases hzb : ‖z + (δ : ℂ)‖ < bR0 / 2
          · exact ((((hcont_int _ hzb).comp (continuousOn_const.prodMk continuousOn_id)
              fun θ _ => ⟨hs, trivial⟩).sub
              ((hcont_int z hz).comp (continuousOn_const.prodMk continuousOn_id)
                fun θ _ => ⟨hs, trivial⟩)).const_mul _).aestronglyMeasurable measurableSet_uIoc
          ·
            exact AEStronglyMeasurable.const_mul
              (((show Continuous fun θ : ℝ => pInt shift (z + (δ : ℂ)) s θ from by
                  have hzd : ‖z + (δ : ℂ)‖ < bR0 := by
                    refine lt_of_le_of_lt (norm_add_le _ _) ?_
                    rw [Complex.norm_real, Real.norm_of_nonneg hδ.1.le]; linarith [hδ.2]
                  set w := z + (δ : ℂ)
                  have hc : lRd / 4 ≤ ‖Complex.exp (hLog 0 s)‖ := by
                    rw [homLogNegC0_exp hτ0 ⟨hs.1.1.le, hs.1.2.le⟩]
                    exact homLoop0_one_sub_pow12_norm hτ0 ⟨hs.1.1.le, hs.1.2.le⟩
                  have hz3_ne : zt3 ≠ 0 := fun h0 => by
                    have := zeta3_cubed; rw [h0] at this; norm_num at this
                  have hrat : Continuous (fun θ : ℝ =>
                      cRat w (Complex.exp (cFlq w (hLog 0 s) shift))
                        (θ : ℂ)) := by
                    have hfn : (fun θ : ℝ =>
                        cRat w (Complex.exp (cFlq w (hLog 0 s) shift))
                          (θ : ℂ)) = fun θ : ℝ =>
                        (1 - (I / (sqrt 3 : ℂ)) * Complex.cos (θ : ℂ)) +
                          (w / (Complex.exp (cFlq w (hLog 0 s) shift)) ^ 2) *
                            (zt3 ^ 2 *
                              (1 + (I / (sqrt 3 : ℂ)) * Complex.cos (θ : ℂ))) := by
                      funext θ; rw [cardanoRatio_eq (Complex.exp_ne_zero _)]; rfl
                    rw [hfn]
                    have hcc := Complex.continuous_cos.comp Complex.continuous_ofReal
                    exact (continuous_const.sub (continuous_const.mul hcc)).add
                      (continuous_const.mul (continuous_const.mul
                        (continuous_const.add (continuous_const.mul hcc))))
                  have hsq : Continuous (fun θ : ℝ =>
                      cSqr w (hLog 0 s) shift (θ : ℂ)) := by
                    have hcp : Continuous (fun θ : ℝ =>
                        (cRat w (Complex.exp (cFlq w (hLog 0 s) shift))
                          (θ : ℂ)) ^ ((1 : ℂ) / 2)) :=
                      continuousOn_univ.mp (hrat.continuousOn.cpow_const fun θ _ =>
                        Complex.mem_slitPlane_iff.mpr (Or.inl (by
                          have hre := cardanoRatio_re_pos hzd hc shift
                            (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) θ
                          simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hre
                          linarith)))
                    exact continuous_const.mul hcp
                  refine (continuous_const.div hsq fun θ => ?_).mul continuous_const
                  simp only [cSqr]
                  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_
                    Complex.I_ne_zero) hz3_ne) (Complex.exp_ne_zero _)) fun h0 => ?_
                  · exact_mod_cast ne_of_gt
                      (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
                  · have hre : (1 : ℝ) / 2 ≤ (cRat w
                        (Complex.exp (cFlq w (hLog 0 s) shift)) (θ : ℂ)).re := by
                      simpa using cardanoRatio_re_pos hzd hc shift
                        (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) θ
                    rw [Complex.cpow_def_of_ne_zero (fun hr => by
                      rw [hr, Complex.zero_re] at hre; norm_num at hre)] at h0
                    exact Complex.exp_ne_zero _ h0).continuousOn.sub
                ((hcont_int z hz).comp (continuousOn_const.prodMk continuousOn_id)
                  fun θ _ => ⟨hs, trivial⟩)).aestronglyMeasurable measurableSet_uIoc) _)
        (Eventually.of_forall fun θ => by
          have hd := (hdiff_pt z (lt_trans hz (by linarith [baseRad0_pos])) s hs θ).hasDerivAt
          have ht : Tendsto
              (fun n : ℕ => ((bR0 / 4 / ((n : ℝ) + 2) : ℝ) : ℂ))
              atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr
                (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity [baseRad0_pos]))))
            have h0 : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1))
                atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            have h1 : Tendsto (fun n : ℕ => bR0 / 4 / ((n : ℝ) + 2))
                atTop (nhds 0) := by
              simpa [div_eq_mul_inv, add_assoc, one_add_one_eq_two] using
                h0.const_mul (bR0 / 4)
            exact ((Complex.continuous_ofReal.tendsto 0).comp h1).congr fun n => by
              simp [Function.comp]
          exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht).congr fun n => by
            simp [Function.comp, smul_eq_mul])
    · exact Eventually.of_forall fun θ _ w hw => hcauchy w (hball w hw) s hs θ
    · exact Eventually.of_forall fun θ _ w hw =>
        (hdiff_pt w (lt_trans (hball w hw) (by linarith [baseRad0_pos])) s hs θ).hasDerivAt
  let F : ℂ → ℝ → ℂ := fun w s => ∫ θ in (0 : ℝ)..(2 * pi), pInt shift w s θ
  let F' : ℂ → ℝ → ℂ := fun w s =>
    ∫ θ in (0 : ℝ)..(2 * pi), deriv (fun u => pInt shift u s θ) w
  have hε : 0 < bR0 / 12 := by positivity [baseRad0_pos]
  have hball : ∀ w ∈ Metric.ball b₀ (bR0 / 12), ‖w‖ < bR0 / 2 := fun w hw => by
    have h1 : ‖w - b₀‖ < bR0 / 12 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    linarith [norm_sub_norm_le w b₀]
  have hF_meas : ∀ w : ℂ, ‖w‖ < bR0 / 2 →
      AEStronglyMeasurable (F w)
        (volume.restrict (uIoc (0 : ℝ) 1)) := by
    intro w hw
    have hcontF : ContinuousOn (F w) S0 := fun s hs => by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hS0_open s hs
      refine ContinuousAt.continuousWithinAt
        (intervalIntegral.continuousAt_of_dominated_interval
          (bound := fun _ => M₀) ?_ ?_ intervalIntegrable_const ?_)
      · exact eventually_of_mem (Metric.ball_mem_nhds s hδ) fun s' hs' =>
          ((hcont_int w hw).comp (continuousOn_const.prodMk continuousOn_id)
            fun θ _ => ⟨hsub hs', trivial⟩).aestronglyMeasurable measurableSet_uIoc
      · exact eventually_of_mem (Metric.ball_mem_nhds s hδ) fun s' hs' =>
          Eventually.of_forall fun θ _ =>
            norm_cardanoIntegrand_le (lt_trans hw (by linarith [baseRad0_pos]))
              shift (hsub hs') θ
      · exact Eventually.of_forall fun θ _ =>
          ContinuousAt.comp (f := fun s' : ℝ => (s', θ))
            ((hcont_int w hw).continuousAt
              ((hS0_open.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩))
            (continuous_id.prodMk continuous_const).continuousAt
    have hsm : AEStronglyMeasurable (F w) (volume.restrict S0) :=
      hcontF.aestronglyMeasurable hS0_open.measurableSet
    have hae_eq : volume.restrict (uIoc (0 : ℝ) 1) =
        volume.restrict S0 := by
      refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
      · have hfin : (({1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
          (Set.finite_singleton 1).union lPt.finite_toSet
        refine measure_mono_null (fun s ⟨hm, hn⟩ => ?_) (hfin.measure_zero volume)
        rw [Set.uIoc_of_le zero_le_one] at hm
        by_cases hp : s ∈ (lPt : Set ℝ)
        · exact Or.inr hp
        · exact Or.inl (by
            rcases eq_or_lt_of_le hm.2 with rfl | hlt
            · simp
            · exact absurd ⟨⟨hm.1, hlt⟩, hp⟩ hn)
      · refine measure_mono_null (fun s ⟨hs, hn⟩ => ?_) measure_empty
        rw [Set.uIoc_of_le zero_le_one] at hn
        exact hn ⟨hs.1.1, hs.1.2.le⟩
    rwa [hae_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun w s => ∫ θ in (0 : ℝ)..(2 * pi), deriv (fun u =>
      pInt shift u s θ) w) (bound := fun _ => 2 * pi * B₁)
    (Metric.ball_mem_nhds b₀ hε) ?_ ?_ ?_ ?_
    (intervalIntegrable_const (c := 2 * pi * B₁)) ?_).2
  · exact eventually_of_mem (Metric.ball_mem_nhds b₀ hε) fun w hw => hF_meas w (hball w hw)
  · refine ⟨IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (by simpa [Set.uIoc_of_le zero_le_one] using hF_meas b₀ (lt_trans hb₀ (by
        linarith [baseRad0_pos])))
      (2 * pi * M₀) ?_,
      by rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩
    filter_upwards [by simpa [Set.uIoc_of_le zero_le_one] using hS0_ae] with s hs
    have h1 := norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * pi) (C := M₀) fun θ _ =>
        norm_cardanoIntegrand_le (lt_trans hb₀ (by linarith [baseRad0_pos])) shift hs θ
    simpa [abs_of_pos Real.two_pi_pos, mul_comm M₀] using h1
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n : ℕ => fun s : ℝ =>
        ((bR0 / 24 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
          (F (b₀ + ((bR0 / 24 / ((n : ℝ) + 1) : ℝ) : ℂ)) s - F b₀ s))
      (fun n => ?_) ?_
    · have hwb : ‖b₀ + ((bR0 / 24 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ < bR0 / 2 := by
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        have hle : bR0 / 24 / ((n : ℝ) + 1) ≤ bR0 / 24 :=
          div_le_self (by positivity [baseRad0_pos]) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity [baseRad0_pos])]
        linarith [baseRad0_pos]
      exact ((hF_meas _ hwb).sub (hF_meas b₀
        (lt_trans hb₀ (by linarith [baseRad0_pos])))).const_mul _
    · filter_upwards [hS0_ae] with s hs
      have hd := hinner s hs b₀ (lt_trans hb₀ (by linarith [baseRad0_pos]))
      have ht : Tendsto (fun n : ℕ => ((bR0 / 24 / ((n : ℝ) + 1) : ℝ) : ℂ))
          atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr
            (Complex.ofReal_ne_zero.mpr (ne_of_gt
              (div_pos (div_pos baseRad0_pos (by norm_num)) (by positivity)))))
        have h1 : Tendsto (fun n : ℕ => bR0 / 24 / ((n : ℝ) + 1))
            atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (bR0 / 24)
        exact ((Complex.continuous_ofReal.tendsto 0).comp h1).congr fun n => by
          simp [Function.comp]
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht).congr fun n => rfl
  · filter_upwards [ae_imp_of_ae_restrict hS0_ae] with s hs hm w hw
    have h1 := norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * pi) (C := B₁) fun θ _ => hcauchy w (hball w hw) s (hs hm) θ
    simpa [abs_of_pos Real.two_pi_pos, mul_comm B₁] using h1
  · filter_upwards [ae_imp_of_ae_restrict hS0_ae] with s hs hm w hw
    exact hinner s (hs hm) w (hball w hw)

private lemma integral_split_six {f : ℝ → ℂ}
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b) :
    (∫ s in (0 : ℝ)..1, f s) =
      (∫ s in (0 : ℝ)..(1 / 6), f s) + (∫ s in (1 / 6 : ℝ)..(2 / 6), f s) +
      (∫ s in (2 / 6 : ℝ)..(3 / 6), f s) + (∫ s in (3 / 6 : ℝ)..(4 / 6), f s) +
      (∫ s in (4 / 6 : ℝ)..(5 / 6), f s) + (∫ s in (5 / 6 : ℝ)..1, f s) := by
  have i1 := (integral_add_adjacent_intervals
    (hf 0 (1 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hf (1 / 6) (2 / 6) (by norm_num) (by norm_num) (by norm_num))).symm
  have i2 := (integral_add_adjacent_intervals
    (hf 0 (2 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hf (2 / 6) (3 / 6) (by norm_num) (by norm_num) (by norm_num))).symm
  have i3 := (integral_add_adjacent_intervals
    (hf 0 (3 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hf (3 / 6) (4 / 6) (by norm_num) (by norm_num) (by norm_num))).symm
  have i4 := (integral_add_adjacent_intervals
    (hf 0 (4 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hf (4 / 6) (5 / 6) (by norm_num) (by norm_num) (by norm_num))).symm
  have i5 := (integral_add_adjacent_intervals
    (hf 0 (5 / 6) (by norm_num) (by norm_num) (by norm_num))
    (hf (5 / 6) 1 (by norm_num) (by norm_num) (by norm_num))).symm
  rw [i5, i4, i3, i2, i1]

private lemma tau_radial_segments {α : ℝ} (hα_pos : 0 < α ∧ α < 1) :
    let f : ℝ → ℂ := fun s => Complex.exp (-((α : ℂ) * hLog 0 s)) * deriv (hLp 0) s
    let ω : ℂ := Complex.exp (-(I * ((2 * pi * α : ℝ) : ℂ)))
    let gRad : ℝ → ℝ := fun u => (1 - ((1 - lRd) * u) ^ 12) ^ (-α)
    let J : ℝ := (1 - lRd) * ∫ u in (0 : ℝ)..1, gRad u
    (99 : ℝ) / 100 ≤ J ∧
    (∫ s in (0 : ℝ)..(1 / 6), f s) = (J : ℂ) ∧
    (∫ s in (2 / 6 : ℝ)..(3 / 6), f s) = -ω * (J : ℂ) ∧
    (∫ s in (3 / 6 : ℝ)..(4 / 6), f s) = x12 * ω * (J : ℂ) ∧
    (∫ s in (5 / 6 : ℝ)..1, f s) = -x12 * (J : ℂ) := by
  intro f ω gRad J
  have hτ0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hgRad_pos : ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ gRad u := fun u hu => by
    dsimp [gRad]
    have h0 : 0 ≤ (1 - lRd) * u := mul_nonneg (by unfold lRd; norm_num) hu.1
    have h1 : (1 - lRd) * u ≤ 1 - lRd :=
      mul_le_of_le_one_right (by unfold lRd; norm_num) hu.2
    have h12 : ((1 - lRd) * u) ^ 12 ≤ 1 - lRd :=
      le_trans (pow_le_of_le_one h0 (by linarith [loopRad_pos]) (by norm_num)) h1
    have hsub : 0 < 1 - ((1 - lRd) * u) ^ 12 ∧ 1 - ((1 - lRd) * u) ^ 12 ≤ 1 :=
      ⟨by linarith [loopRad_pos], by nlinarith [pow_nonneg h0 12]⟩
    calc (1 : ℝ) = (1 : ℝ) ^ (-α) := (Real.one_rpow _).symm
      _ ≤ (1 - ((1 - lRd) * u) ^ 12) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hsub.1 hsub.2 (by linarith [hα_pos.1])
  have hgRad_cont : ContinuousOn gRad (Icc 0 1) := by
    refine ContinuousOn.rpow_const (continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).pow 12)) fun u hu => Or.inl (ne_of_gt ?_)
    have h0 : 0 ≤ (1 - lRd) * u := mul_nonneg (by unfold lRd; norm_num) hu.1
    have h1 : (1 - lRd) * u ≤ 1 - lRd :=
      mul_le_of_le_one_right (by unfold lRd; norm_num) hu.2
    linarith [loopRad_pos,
      pow_le_of_le_one h0 (show (1 - lRd) * u ≤ 1 by linarith [loopRad_pos])
        (show 12 ≠ 0 by norm_num)]
  have hJ_lb : (99 : ℝ) / 100 ≤ J := by
    have hint : (1 : ℝ) ≤ ∫ u in (0 : ℝ)..1, gRad u := by
      calc (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
        _ ≤ ∫ u in (0 : ℝ)..1, gRad u :=
            integral_mono_on zero_le_one intervalIntegrable_const
              (hgRad_cont.intervalIntegrable_of_Icc zero_le_one) hgRad_pos
    dsimp [J]
    have hlr : (99 : ℝ) / 100 ≤ 1 - lRd := by unfold lRd; norm_num
    nlinarith
  have hrad_val : ∀ u ∈ Ioo (0 : ℝ) 1,
      Complex.exp (-((α : ℂ) * Complex.log (1 - (((1 - lRd) * u : ℝ) : ℂ) ^ 12))) =
        (gRad u : ℂ) := fun u hu => by
    have hpos : 0 < 1 - ((1 - lRd) * u) ^ 12 := by
      have h0 : 0 ≤ (1 - lRd) * u := mul_nonneg (by unfold lRd; norm_num) hu.1.le
      have h1 : (1 - lRd) * u ≤ 1 - lRd :=
        mul_le_of_le_one_right (by unfold lRd; norm_num) hu.2.le
      linarith [loopRad_pos,
        pow_le_of_le_one h0 (show (1 - lRd) * u ≤ 1 by linarith [loopRad_pos])
          (show 12 ≠ 0 by norm_num)]
    rw [show (1 : ℂ) - (((1 - lRd) * u : ℝ) : ℂ) ^ 12 =
        ((1 - ((1 - lRd) * u) ^ 12 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log hpos.le,
      show -((α : ℂ) * (Real.log (1 - ((1 - lRd) * u) ^ 12) : ℂ)) =
        ((-α * Real.log (1 - ((1 - lRd) * u) ^ 12) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    dsimp [gRad]; rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hseg0 : (∫ s in (0 : ℝ)..(1 / 6), f s) = (J : ℂ) := by
    have hcv := integral_comp_mul_left
      (fun u => (gRad u : ℂ)) (a := (0 : ℝ)) (b := 1 / 6)
      (show (6 : ℝ) ≠ 0 by norm_num)
    simp only [mul_zero, show (6 : ℝ) * (1 / 6) = 1 by norm_num, Complex.real_smul] at hcv
    have hcongr : (∫ s in (0 : ℝ)..(1 / 6), f s) =
        ∫ s in (0 : ℝ)..(1 / 6), ((6 : ℝ) : ℂ) * (((1 - lRd : ℝ) : ℂ) * (gRad (6 * s) : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr
        ((Set.finite_singleton (1 / 6 : ℝ)).measure_zero volume)] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hlt : s < 1 / 6 := lt_of_le_of_ne hmem.2 hs
      have hu : 6 * s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith⟩
      have hd : deriv (hLp 0) s = ((6 * (1 - lRd) : ℝ) : ℂ) := by
        have hf : HasDerivAt (fun x : ℝ => (((1 - lRd) * (6 * x) : ℝ) : ℂ))
            ((6 * (1 - lRd) : ℝ) : ℂ) s := by
          exact (hasDerivAt_ofReal_comp
            (((hasDerivAt_id' s).const_mul 6).const_mul (1 - lRd))).congr_deriv (by push_cast; ring)
        refine (hf.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt)
          fun x hx => ?_)).deriv
        rw [(homLoop0_zero_rad.1 (le_of_lt hx)).1]; push_cast; ring
      have hl : hLog 0 s =
          Complex.log (1 - (((1 - lRd) * (6 * s) : ℝ) : ℂ) ^ 12) := by
        simp only [hLog, hlt.le, ↓reduceIte, (homLoop0_zero_rad.1 hlt.le).1]
        congr 2; push_cast; ring
      dsimp [f]; rw [hl, hrad_val _ hu, hd]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcv, integral_ofReal]; dsimp [J]; push_cast; ring
  have hseg2 : (∫ s in (2 / 6 : ℝ)..(3 / 6), f s) = -ω * (J : ℂ) := by
    have hcongr : (∫ s in (2 / 6 : ℝ)..(3 / 6), f s) =
        ∫ s in (2 / 6 : ℝ)..(3 / 6),
          (-ω * ((6 * (1 - lRd) : ℝ) : ℂ)) * (gRad (3 - 6 * s) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr
        ((Set.finite_singleton (3 / 6 : ℝ)).measure_zero volume)] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hlt : s < 3 / 6 := lt_of_le_of_ne hmem.2 hs
      have hu : 3 - 6 * s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hmem.1]⟩
      have hd : deriv (hLp 0) s = ((-6 * (1 - lRd) : ℝ) : ℂ) := by
        have hf : HasDerivAt (fun x : ℝ => (((1 - lRd) * (3 - 6 * x) : ℝ) : ℂ))
            ((-6 * (1 - lRd) : ℝ) : ℂ) s := by
          exact (hasDerivAt_ofReal_comp
            ((((hasDerivAt_id' s).const_mul 6).const_sub 3).const_mul (1 - lRd))).congr_deriv (by
              push_cast; ring)
        refine (hf.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hmem.1 hlt)
          fun x hx => ?_)).deriv
        rw [homLoop0_zero_rad.2.1 hx.1 hx.2.le]; push_cast; ring
      have hl : hLog 0 s =
          Complex.log (1 - (((1 - lRd) * (3 - 6 * s) : ℝ) : ℂ) ^ 12) +
            I * ((2 * pi : ℝ) : ℂ) := by
        rw [hLog, if_neg (show ¬(s ≤ 1 / 6) by linarith [hmem.1]),
          if_neg (not_le.mpr hmem.1), if_pos hlt.le, homLoop0_zero_rad.2.1 hmem.1 hlt.le,
          ← Complex.ofReal_mul, mul_comm (3 - 6 * s) (1 - lRd)]
      dsimp [f]; rw [hl, mul_add, neg_add, Complex.exp_add, hrad_val _ hu, hd]
      have hω : Complex.exp (-((α : ℂ) * (I * ((2 * pi : ℝ) : ℂ)))) = ω := by
        dsimp [ω]; congr 1; push_cast; ring
      rw [hω]; push_cast; ring
    have hcv := integral_comp_sub_mul (fun u => (gRad u : ℂ))
      (show (6 : ℝ) ≠ 0 by norm_num) (a := (2 / 6 : ℝ)) (b := 3 / 6) (d := 3)
    rw [show (3 : ℝ) - 6 * (2 / 6) = 1 by norm_num,
      show (3 : ℝ) - 6 * (3 / 6) = 0 by norm_num,
      Complex.real_smul] at hcv
    rw [hcongr, intervalIntegral.integral_const_mul, hcv, integral_ofReal]
    dsimp [J]; push_cast; ring
  have hseg3 : (∫ s in (3 / 6 : ℝ)..(4 / 6), f s) = x12 * ω * (J : ℂ) := by
    have hcongr : (∫ s in (3 / 6 : ℝ)..(4 / 6), f s) =
        ∫ s in (3 / 6 : ℝ)..(4 / 6),
          (x12 * ω * ((6 * (1 - lRd) : ℝ) : ℂ)) * (gRad (6 * s - 3) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr
        ((Set.finite_singleton (4 / 6 : ℝ)).measure_zero volume)] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hlt : s < 4 / 6 := lt_of_le_of_ne hmem.2 hs
      have hu : 6 * s - 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith⟩
      have hd : deriv (hLp 0) s = x12 * ((6 * (1 - lRd) : ℝ) : ℂ) := by
        have hf : HasDerivAt (fun x : ℝ => x12 * (((1 - lRd) * (6 * x - 3) : ℝ) : ℂ))
            (x12 * ((6 * (1 - lRd) : ℝ) : ℂ)) s := by
          exact ((hasDerivAt_ofReal_comp
            ((((hasDerivAt_id' s).const_mul 6).sub_const 3).const_mul (1 - lRd))).const_mul
            x12).congr_deriv (by push_cast; ring)
        refine (hf.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hmem.1 hlt)
          fun x hx => ?_)).deriv
        rw [homLoop0_zero_rad.2.2.1 hx.1 hx.2.le]; push_cast; ring
      have hl : hLog 0 s =
          Complex.log (1 - (((1 - lRd) * (6 * s - 3) : ℝ) : ℂ) ^ 12) +
            I * ((2 * pi : ℝ) : ℂ) := by
        rw [hLog, if_neg (show ¬(s ≤ 1 / 6) by linarith [hmem.1]),
          if_neg (show ¬(s ≤ 2 / 6) by linarith [hmem.1]), if_neg (not_le.mpr hmem.1),
          if_pos hlt.le, homLoop0_zero_rad.2.2.1 hmem.1 hlt.le, mul_pow, xi12_pow_twelve, one_mul,
          ← Complex.ofReal_mul, mul_comm (6 * s - 3) (1 - lRd)]
      dsimp [f]; rw [hl, mul_add, neg_add, Complex.exp_add, hrad_val _ hu, hd]
      have hω : Complex.exp (-((α : ℂ) * (I * ((2 * pi : ℝ) : ℂ)))) = ω := by
        dsimp [ω]; congr 1; push_cast; ring
      rw [hω]; push_cast; ring
    have hcv' : (∫ x in (3 / 6 : ℝ)..(4 / 6), (gRad (6 * x - 3) : ℂ)) =
        ((6 : ℝ)⁻¹) • (∫ x in (6 : ℝ) * (3 / 6) - 3..6 * (4 / 6) - 3, (gRad x : ℂ)) :=
      integral_comp_mul_sub (fun u : ℝ => (gRad u : ℂ))
        (by norm_num : (6 : ℝ) ≠ 0) (3 : ℝ)
    rw [show (6 : ℝ) * (3 / 6) - 3 = 0 by norm_num,
      show (6 : ℝ) * (4 / 6) - 3 = 1 by norm_num, Complex.real_smul] at hcv'
    rw [hcongr, intervalIntegral.integral_const_mul, hcv', integral_ofReal]
    dsimp [J]; push_cast; ring
  have hseg5 : (∫ s in (5 / 6 : ℝ)..1, f s) = -x12 * (J : ℂ) := by
    have hcongr : (∫ s in (5 / 6 : ℝ)..1, f s) =
        ∫ s in (5 / 6 : ℝ)..1,
          (-x12 * ((6 * (1 - lRd) : ℝ) : ℂ)) * (gRad (6 - 6 * s) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr
        ((Set.finite_singleton (1 : ℝ)).measure_zero volume)] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      have hlt : s < 1 := lt_of_le_of_ne hmem.2 hs
      have hu : 6 - 6 * s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hmem.1]⟩
      have hd : deriv (hLp 0) s = -x12 * ((6 * (1 - lRd) : ℝ) : ℂ) := by
        have hr1 : HasDerivAt (fun x : ℝ => (1 - lRd) * (6 - 6 * x))
            (-(6 * (1 - lRd))) s :=
          ((((hasDerivAt_id' s).const_mul 6).const_sub 6).const_mul
            (1 - lRd)).congr_deriv (by ring)
        have hf : HasDerivAt (fun x : ℝ => x12 * (((1 - lRd) * (6 - 6 * x) : ℝ) : ℂ))
            (-x12 * ((6 * (1 - lRd) : ℝ) : ℂ)) s :=
          ((hasDerivAt_ofReal_comp hr1).const_mul x12).congr_deriv (by push_cast; ring)
        refine (hf.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hmem.1)
          fun x hx => ?_)).deriv
        have hx' : 5 / 6 < x := hx
        rw [homLoop0_zero_rad.2.2.2 hx]; push_cast; ring
      have hl : hLog 0 s =
          Complex.log (1 - (((1 - lRd) * (6 - 6 * s) : ℝ) : ℂ) ^ 12) := by
        have hlp : (hLp 0 s) ^ 12 = (((1 - lRd) * (6 - 6 * s) : ℝ) : ℂ) ^ 12 := by
          rw [homLoop0_zero_rad.2.2.2 hmem.1, mul_pow, xi12_pow_twelve, one_mul]
          congr 1; push_cast; ring
        have h5 : (5 : ℝ) / 6 < s := hmem.1
        have hn1 : ¬(s ≤ 1 / 6) := not_le.mpr (lt_trans (by norm_num) h5)
        have hn2 : ¬(s ≤ 2 / 6) := not_le.mpr (lt_trans (by norm_num) h5)
        have hn3 : ¬(s ≤ 3 / 6) := not_le.mpr (lt_trans (by norm_num) h5)
        have hn4 : ¬(s ≤ 4 / 6) := not_le.mpr (lt_trans (by norm_num) h5)
        unfold hLog
        rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_neg (not_le.mpr h5), hlp]
      dsimp [f]; rw [hl, hrad_val _ hu, hd]; push_cast; ring
    have hcv := integral_comp_sub_mul (fun u => (gRad u : ℂ))
      (show (6 : ℝ) ≠ 0 by norm_num) (a := (5 / 6 : ℝ)) (b := 1) (d := 6)
    rw [show (6 : ℝ) - 6 * (5 / 6) = 1 by norm_num,
      show (6 : ℝ) - 6 * 1 = 0 by norm_num,
      Complex.real_smul] at hcv
    rw [hcongr, intervalIntegral.integral_const_mul, hcv, integral_ofReal]
    dsimp [J]; push_cast; ring
  exact ⟨hJ_lb, hseg0, hseg2, hseg3, hseg5⟩

private lemma tau_integral_ne_zero {α : ℝ} (hα : α = 1 / 6 ∨ α = 5 / 6) :
    (∫ s in (0 : ℝ)..1,
      Complex.exp (-((α : ℂ) * hLog 0 s)) * deriv (hLp 0) s) ≠ 0 := by
  let f : ℝ → ℂ := fun s =>
    Complex.exp (-((α : ℂ) * hLog 0 s)) * deriv (hLp 0) s
  have hα_pos : 0 < α ∧ α < 1 := by rcases hα with rfl | rfl <;> constructor <;> norm_num
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable f volume a b := by
    intro a b ha hab hb
    let S0 : Set ℝ := Ioo 0 1 \ (lPt : Set ℝ)
    have hcont : ContinuousOn f S0 := by
      have hlq : ContinuousOn (hLog 0) S0 :=
        homLogNegC0_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hτ0, ⟨hs.1.1.le, hs.1.2.le⟩⟩
      have hdb : ContinuousOn (deriv (hLp 0)) S0 :=
        (show ContDiffOn ℝ 1 (hLp 0) S0 from
          fun s hs => (homLoop0_contDiffAt hτ0 hs).1.contDiffWithinAt).continuousOn_deriv_of_isOpen
          (isOpen_Ioo.sdiff lPt.finite_toSet.isClosed) le_rfl
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hlq).neg)).mul hdb
    have hmeas : AEStronglyMeasurable f
        (volume.restrict (Ioc a b)) := by
      have hsub : volume ((Ioc a b) \ S0) = 0 := by
        have hfin : (({0, 1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
          ((Set.finite_singleton (1 : ℝ)).insert 0).union lPt.finite_toSet
        refine measure_mono_null (fun s ⟨hm, hn⟩ => ?_) (hfin.measure_zero volume)
        by_cases hp : s ∈ (lPt : Set ℝ)
        · exact Or.inr hp
        · left
          rcases eq_or_lt_of_le (le_trans hm.2 hb) with rfl | h1
          · simp
          · exact absurd ⟨⟨lt_of_le_of_lt ha hm.1, h1⟩, hp⟩ hn
      have heq : volume.restrict (Ioc a b) =
          volume.restrict (Ioc a b ∩ S0) :=
        Measure.restrict_congr_set (ae_eq_set.mpr
          ⟨measure_mono_null (show Ioc a b \ (Ioc a b ∩ S0) ⊆ Ioc a b \ S0 from fun x hx => ⟨hx.1,
            fun h => hx.2 ⟨hx.1, h⟩⟩) hsub,
           measure_mono_null (fun _ ⟨h1, h2⟩ => h2 h1.1)
             measure_empty⟩)
      rw [heq]
      exact (hcont.mono Set.inter_subset_right).aestronglyMeasurable
        (measurableSet_Ioc.inter (isOpen_Ioo.sdiff lPt.finite_toSet.isClosed).measurableSet)
    refine ⟨IntegrableOn.of_bound
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hmeas
      (20 * (lRd / 4) ^ (-α)) ?_,
      by rw [Set.Ioc_eq_empty (not_lt.mpr hab)]; exact MeasureTheory.integrableOn_empty⟩
    have hfin : (({0, 1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
      ((Set.finite_singleton (1 : ℝ)).insert 0).union lPt.finite_toSet
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with s hs hmem
    have hs0 : s ∈ S0 := ⟨⟨lt_of_le_of_lt ha hmem.1,
      lt_of_le_of_ne (le_trans hmem.2 hb) fun h1 => hs (Or.inl (by simp [h1]))⟩,
      fun hp => hs (Or.inr hp)⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.1.1.le, hs0.1.2.le⟩
    have hexp_n : ‖Complex.exp (-((α : ℂ) * hLog 0 s))‖ =
        ‖1 - (hLp 0 s) ^ 12‖ ^ (-α) := by
      rw [Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hre : (hLog 0 s).re = Real.log ‖1 - (hLp 0 s) ^ 12‖ := by
        rw [← homLogNegC0_exp hτ0 hsI, Complex.norm_exp, Real.log_exp]
      rw [hre, ← neg_mul, Real.rpow_def_of_pos (lt_of_lt_of_le (by linarith [loopRad_pos])
        (homLoop0_one_sub_pow12_norm hτ0 hsI)), mul_comm]
    have hbd1 : ‖1 - (hLp 0 s) ^ 12‖ ^ (-α) ≤ (lRd / 4) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [loopRad_pos])
        (homLoop0_one_sub_pow12_norm hτ0 hsI) (by linarith [hα_pos.1])
    have hbd2 : ‖deriv (hLp 0) s‖ ≤ 20 := by
      have := norm_cardanoIntegrand_le (b := 0) (by simpa using baseRad0_pos) 0 hs0 0
      exact homLoop0_zero_deriv_le hs0
    dsimp [f]; rw [norm_mul, hexp_n]
    nlinarith [norm_nonneg (deriv (hLp 0) s),
      Real.rpow_pos_of_pos (show 0 < lRd / 4 by linarith [loopRad_pos]) (-α)]
  have hsplit := integral_split_six hf_int
  let ω : ℂ := Complex.exp (-(I * ((2 * pi * α : ℝ) : ℂ)))
  obtain ⟨J, hJ_lb, hseg0, hseg2, hseg3, hseg5⟩ :
      ∃ J : ℝ, (99 : ℝ) / 100 ≤ J ∧
        (∫ s in (0 : ℝ)..(1 / 6), f s) = (J : ℂ) ∧
        (∫ s in (2 / 6 : ℝ)..(3 / 6), f s) = -ω * (J : ℂ) ∧
        (∫ s in (3 / 6 : ℝ)..(4 / 6), f s) = x12 * ω * (J : ℂ) ∧
        (∫ s in (5 / 6 : ℝ)..1, f s) = -x12 * (J : ℂ) := by
    rcases tau_radial_segments hα_pos with ⟨hJ, h0, h2, h3, h5⟩
    exact ⟨_, hJ, h0, h2, h3, h5⟩
  have hcirc_ub : ‖(∫ s in (1 / 6 : ℝ)..(2 / 6), f s) + (∫ s in (4 / 6 : ℝ)..(5 / 6), f s)‖ ≤
      (1 : ℝ) / 5 := by
    have hbd_each : ∀ a b : ℝ,
        (a = 1 / 6 ∧ b = 2 / 6) ∨ (a = 4 / 6 ∧ b = 5 / 6) →
        ‖∫ s in a..b, f s‖ ≤ 2 * pi * lRd ^ (1 - α) := by
      intro a b hab
      have hab_le : a ≤ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have hlen : |b - a| = 1 / 6 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have h1 : ‖∫ s in a..b, f s‖ ≤ (12 * pi * lRd ^ (1 - α)) * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr
          ((Set.finite_singleton b).measure_zero volume)] with s hs hmem
        rw [Set.uIoc_of_le hab_le] at hmem
        have hlt : s < b := lt_of_le_of_ne hmem.2 hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith [hmem.1]
        have hn12 : lRd ≤ ‖1 - (hLp 0 s) ^ 12‖ := by
          have hc : ∀ φ : ℝ,
              lRd ≤ ‖1 - (1 - (lRd : ℂ) * Complex.exp (I * (φ : ℂ))) ^ 12‖ := by
            intro φ
            set w : ℂ := (lRd : ℂ) * Complex.exp (I * (φ : ℂ))
            have hwn : ‖w‖ = lRd := by
              simp [w, Complex.norm_real, Real.norm_of_nonneg loopRad_pos.le,
                mul_comm I, Complex.norm_exp_ofReal_mul_I]
            have hgw : (99 : ℝ) / 100 ≤ ‖gPoly w‖ :=
              le_trans (gPoly_re_pos (hwn ▸ le_rfl))
                (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
            rw [one_sub_pow12_eq, norm_mul, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num, hwn]
            nlinarith [loopRad_pos]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hLp, if_neg (not_le.mpr hmem.1), if_pos hlt.le]
            simpa [hRd] using hc (2 * pi * (6 * s - 1))
          · rw [hLp, if_neg (by linarith [hmem.1]), if_neg (by linarith [hmem.1]),
              if_neg (by linarith [hmem.1]), if_neg (not_le.mpr hmem.1), if_pos hlt.le,
              mul_pow, xi12_pow_twelve, one_mul]
            simpa [hRd] using hc (-(2 * pi * (6 * s - 4)))
        have hexp_n : ‖Complex.exp (-((α : ℂ) * hLog 0 s))‖ ≤ lRd ^ (-α) := by
          rw [Complex.norm_exp]
          simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero,
            show (hLog 0 s).re = Real.log ‖1 - (hLp 0 s) ^ 12‖ by
              rw [← homLogNegC0_exp hτ0 hsI, Complex.norm_exp, Real.log_exp]]
          rw [← neg_mul, mul_comm, ← Real.rpow_def_of_pos (lt_of_lt_of_le loopRad_pos hn12)]
          exact Real.rpow_le_rpow_of_nonpos loopRad_pos hn12 (by linarith [hα_pos.1])
        have hdt_n : ‖deriv (hLp 0) s‖ = 12 * pi * lRd :=
          homLoop0_zero_circle_deriv (by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hmem.1, hlt⟩
            · exact Or.inr ⟨hmem.1, hlt⟩)
        dsimp [f]; rw [norm_mul, hdt_n]
        calc ‖Complex.exp (-((α : ℂ) * hLog 0 s))‖ * (12 * pi * lRd)
            ≤ lRd ^ (-α) * (12 * pi * lRd) :=
              mul_le_mul_of_nonneg_right hexp_n (by positivity [loopRad_pos])
          _ = 12 * pi * (lRd ^ (-α) * lRd ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 12 * pi * lRd ^ (1 - α) := by
              rw [← Real.rpow_add loopRad_pos]; ring_nf
      rw [hlen] at h1; linarith
    have hsum := le_trans (norm_add_le _ _)
      (add_le_add (hbd_each _ _ (Or.inl ⟨rfl, rfl⟩)) (hbd_each _ _ (Or.inr ⟨rfl, rfl⟩)))
    have hrp : lRd ^ (1 - α) ≤ (1 : ℝ) / 100 := by
      rcases hα with rfl | rfl
      · have : ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) ^ ((5 : ℝ) / 6) = (1 : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by
          rw [one_div, one_div, Real.inv_rpow (by positivity),
            show ((10 : ℝ) ^ (12 : ℕ)) ^ ((5 : ℝ) / 6) =
              ((10 : ℝ) ^ ((12 : ℕ) : ℝ)) ^ ((5 : ℝ) / 6) by
              rw [Real.rpow_natCast],
            ← Real.rpow_mul (by norm_num), show ((12 : ℕ) : ℝ) * (5 / 6) = ((10 : ℕ) : ℝ) by
              norm_num,
            Real.rpow_natCast]
        unfold lRd; rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, this]; norm_num
      · have : ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) ^ ((1 : ℝ) / 6) = (1 : ℝ) / 100 := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), show ((12 : ℕ) : ℝ) * (1 / 6) = 2 by norm_num]
          norm_num
        unfold lRd; rw [show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num, this]
    have hpi : pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos, Real.rpow_nonneg loopRad_pos.le (1 - α)]
  have hrad_lb : (2 : ℝ) / 5 ≤ ‖(1 - ω) * (1 - x12) * (J : ℂ)‖ := by
    have hω_n : ‖1 - ω‖ = 1 := by
      have hω_eq : 1 - ω = if α = 1 / 6 then zt6 else starRingEnd ℂ zt6 := by
        rcases hα with rfl | rfl
        · simp only [↓reduceIte, ω,
            show -(I * ((2 * pi * (1 / 6) : ℝ) : ℂ)) =
              ((-(pi / 3) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three, zeta6_val]
          push_cast; ring
        · rw [if_neg (by norm_num : (5 : ℝ) / 6 ≠ 1 / 6)]
          have he : ω = Complex.exp (((pi / 3 : ℝ) : ℂ) * I) := by
            dsimp [ω]
            rw [show -(I * ((2 * pi * (5 / 6) : ℝ) : ℂ)) =
                ((pi / 3 : ℝ) : ℂ) * I - (2 * pi * I) by push_cast; ring,
              Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
          rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_pi_div_three, Real.sin_pi_div_three, conj_zeta6, zeta6_val]
      rw [hω_eq]; split_ifs
      · rw [zt6, norm_pow, norm_xi12, one_pow]
      · rw [RingHomIsometric.norm_map, zt6, norm_pow, norm_xi12, one_pow]
    have hxi_n : (1 : ℝ) / 2 ≤ ‖1 - x12‖ := by
      rw [Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _),
        xi12_val, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im]
      have hs3_sq : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3_ub : sqrt 3 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    rw [norm_mul, norm_mul, hω_n, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hsum_eq : (∫ s in (0 : ℝ)..1, f s) = (1 - ω) * (1 - x12) * (J : ℂ) +
      ((∫ s in (1 / 6 : ℝ)..(2 / 6), f s) + (∫ s in (4 / 6 : ℝ)..(5 / 6), f s)) := by
    rw [hsplit, hseg0, hseg2, hseg3, hseg5]; ring
  intro h0; rw [hsum_eq] at h0
  have heq : (1 - ω) * (1 - x12) * (J : ℂ) =
      -((∫ s in (1 / 6 : ℝ)..(2 / 6), f s) + (∫ s in (4 / 6 : ℝ)..(5 / 6), f s)) :=
    eq_neg_of_add_eq_zero_left h0
  have := congrArg norm heq
  rw [norm_neg] at this
  linarith

private lemma theta_integrals_ne_zero :
    (∫ θ in (0 : ℝ)..(2 * pi), (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2)) ≠ 0 ∧
    (∫ θ in (0 : ℝ)..(2 * pi),
      starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2)) ≠ 0 := by
  have ha0_eq : ∀ θ : ℝ, a0A (θ : ℂ) =
      (1 : ℂ) + ((-(Real.cos θ / sqrt 3) : ℝ) : ℂ) * I := fun θ => by
    simp only [a0A, ← Complex.ofReal_cos]; push_cast; ring
  have ha0_re : ∀ θ : ℝ, (a0A (θ : ℂ)).re = 1 := fun θ => by
    rw [ha0_eq]; simp
  have ha0_sl : ∀ θ : ℝ, a0A (θ : ℂ) ∈ slitPlane := fun θ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [ha0_re]; norm_num))
  have ha0_ne : ∀ θ : ℝ, a0A (θ : ℂ) ≠ 0 := fun θ => Complex.slitPlane_ne_zero (ha0_sl θ)
  have ha0_arg : ∀ θ : ℝ, |Complex.arg (a0A (θ : ℂ))| ≤ pi / 6 := fun θ => by
    have hre1 : (a0A (θ : ℂ)).re = 1 := ha0_re θ
    have him_bd : |(a0A (θ : ℂ)).im| ≤ 1 / sqrt 3 := by
      rw [ha0_eq]; simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero]
      rw [abs_neg, abs_div, abs_of_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num))]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) (Real.sqrt_nonneg 3)
    have harg_in : Complex.arg (a0A (θ : ℂ)) ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith)),
       Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))⟩
    have htan : |Real.tan (Complex.arg (a0A (θ : ℂ)))| ≤ Real.tan (pi / 6) := by
      have ht6 : Real.tan (pi / 6) = 1 / sqrt 3 := Real.tan_pi_div_six
      rw [Complex.tan_arg, hre1, div_one, ht6]
      exact him_bd
    rw [abs_le] at htan ⊢
    have hpi6 : pi / 6 ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hnpi6 : -(pi / 6) ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have := Real.strictMonoOn_tan harg_in hnpi6 (lt_of_not_ge hlt)
      rw [Real.tan_neg] at this; linarith
    · by_contra hgt
      have := Real.strictMonoOn_tan hpi6 harg_in (lt_of_not_ge hgt)
      linarith
  have hre_cpow : ∀ (p : ℝ) (hp : |p| * (pi / 6) < pi / 2) (θ : ℝ),
      0 < ((a0A (θ : ℂ)) ^ (p : ℂ)).re := by
    intro p hp θ
    rw [Complex.cpow_def_of_ne_zero (ha0_ne θ)]
    have hex : Complex.log (a0A (θ : ℂ)) * (p : ℂ) =
        ((p * Real.log ‖a0A (θ : ℂ)‖ : ℝ) : ℂ) +
          ((p * Complex.arg (a0A (θ : ℂ)) : ℝ) : ℂ) * I := by
      rw [← Complex.re_add_im (Complex.log _), Complex.log_re, Complex.log_im]; push_cast; ring
    rw [hex, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre_eq : (↑(Real.exp (p * Real.log ‖a0A ↑θ‖)) *
        (↑(Real.cos (p * (a0A ↑θ).arg)) +
          ↑(Real.sin (p * (a0A ↑θ).arg)) * I)).re =
        Real.exp (p * Real.log ‖a0A ↑θ‖) * Real.cos (p * (a0A ↑θ).arg) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [hre_eq]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have hab : |p * Complex.arg (a0A (θ : ℂ))| < pi / 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ha0_arg θ) (abs_nonneg p)) hp
    exact ⟨(abs_lt.mp hab).1, (abs_lt.mp hab).2⟩
  have ha0_cont : Continuous (fun θ : ℝ => a0A (θ : ℂ)) :=
    continuous_const.sub (continuous_const.mul
      (Complex.continuous_cos.comp Complex.continuous_ofReal))
  have pos_int_ne : ∀ g : ℝ → ℂ, Continuous g → (∀ θ : ℝ, 0 < (g θ).re) →
      (∫ θ in (0 : ℝ)..(2 * pi), g θ) ≠ 0 := by
    intro g hg hpos h0
    have hre0 : (∫ θ in (0 : ℝ)..(2 * pi), (g θ).re) = 0 := by
      have := congrArg Complex.re h0
      have hcomm :=
        ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hg.intervalIntegrable (μ :=
          volume) 0 (2 * pi))
      change (∫ x in (0 : ℝ)..(2 * pi), (g x).re) = (∫ x in (0 : ℝ)..(2 * pi), g x).re at hcomm
      rw [h0, Complex.zero_re] at hcomm; exact hcomm
    have hgt : 0 < ∫ θ in (0 : ℝ)..(2 * pi), (g θ).re :=
      intervalIntegral.integral_pos Real.two_pi_pos
        ((Complex.continuous_re.comp hg).continuousOn)
        (fun θ _ => (hpos θ).le) ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, hpos 0⟩
    linarith
  refine ⟨?_, ?_⟩
  · refine pos_int_ne _ (continuousOn_univ.mp (ha0_cont.continuousOn.cpow_const fun θ _ =>
      ha0_sl θ)) fun θ => ?_
    simpa [show (-(1 : ℂ) / 2) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring] using
      hre_cpow (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)]; linarith [Real.pi_pos]) θ
  · have hrew : ∀ θ : ℝ,
        starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2) =
          ((Complex.normSq (a0A (θ : ℂ)) : ℝ) : ℂ) *
            (a0A (θ : ℂ)) ^ ((-(5 / 2) : ℝ) : ℂ) := fun θ => by
      have hconj : starRingEnd ℂ (a0A (θ : ℂ)) =
          ((Complex.normSq (a0A (θ : ℂ)) : ℝ) : ℂ) * (a0A (θ : ℂ)) ^ (-1 : ℂ) := by
        rw [Complex.cpow_neg_one, eq_mul_inv_iff_mul_eq₀ (ha0_ne θ), mul_comm, Complex.mul_conj]
      rw [hconj, mul_assoc, ← Complex.cpow_add _ _ (ha0_ne θ)]
      congr 2; push_cast; ring
    refine pos_int_ne _ ((Complex.continuous_conj.comp ha0_cont).mul
      (continuousOn_univ.mp (ha0_cont.continuousOn.cpow_const fun θ _ => ha0_sl θ))) fun θ => ?_
    rw [hrew θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Complex.normSq_pos.mpr (ha0_ne θ))
      (hre_cpow (-(5 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)]; linarith [Real.pi_pos]) θ)

private lemma pBase_at_zero_and_wronskian :
    pBase 0 0 ≠ 0 ∧
    pBase 1 0 = starRingEnd ℂ zt6 * pBase 0 0 ∧
    pBase 0 0 * deriv (pBase 1) 0 - pBase 1 0 * deriv (pBase 0) 0 ≠ 0 := by
  have hz3_ne : zt3 ≠ 0 := fun h0 => by
    have := zeta3_cubed; rw [h0] at this; norm_num at this
  have hs32_ne : (sqrt (3 / 2) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
  have hc0 : (1 : ℂ) / (2 * (sqrt (3 / 2) : ℂ) * zt3) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs32_ne) hz3_ne)
  have hu0 : ∀ c : ℂ, cU 0 c = 1 := fun c => by simp [cU]
  have hflq0 : ∀ lq : ℂ, ∀ shift : ℕ,
      cFlq 0 lq shift =
        lq / 3 + I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ) := fun lq shift => by
    simp [cFlq, hu0]
  have hshift_exp : ∀ lq : ℂ, ∀ shift : ℕ,
      (Complex.exp (cFlq 0 lq shift / 2))⁻¹ =
        (starRingEnd ℂ zt6) ^ shift * Complex.exp (-(((1 / 6 : ℝ) : ℂ) * lq)) := by
    intro lq shift
    rw [hflq0, add_div, Complex.exp_add, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg, mul_comm]
    congr 1
    · rw [show -(I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ) / 2) =
          (shift : ℂ) * (-(I * ((pi / 3 : ℝ) : ℂ))) by push_cast; ring,
        Complex.exp_nat_mul]
      congr 1
      rw [show -(I * ((pi / 3 : ℝ) : ℂ)) =
          ((-(pi / 3) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three,
        conj_zeta6, zeta6_val]
      push_cast; ring
    · congr 1; push_cast; ring
  have hint0 : ∀ shift : ℕ, ∀ s θ : ℝ,
      pInt shift 0 s θ =
        ((starRingEnd ℂ zt6) ^ shift * (1 / (2 * (sqrt (3 / 2) : ℂ) * zt3))) *
          (Complex.exp (-(((1 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s) *
          (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2) := by
    intro shift s θ
    simp only [pInt, cSqr,
      cardanoRatio_eq (Complex.exp_ne_zero (cFlq 0 (hLog 0 s) shift)),
      zero_div, zero_mul, add_zero]
    have hcp : ((a0A (θ : ℂ)) ^ ((1 : ℂ) / 2))⁻¹ = (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2) := by
      rw [show (-(1 : ℂ) / 2) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]
    have hse := hshift_exp (hLog 0 s) shift
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, hse, hcp, Complex.inv_I]
    simp only [div_eq_mul_inv, mul_inv]
    have hi2 := Complex.I_sq
    ring_nf; rw [hi2]; ring
  have hp0_val : ∀ shift : ℕ, pBase shift 0 =
      ((starRingEnd ℂ zt6) ^ shift * (1 / (2 * (sqrt (3 / 2) : ℂ) * zt3))) *
        (∫ θ in (0 : ℝ)..(2 * pi), (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2)) *
        (∫ s in (0 : ℝ)..1,
          Complex.exp (-(((1 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s) := by
    intro shift; unfold pBase
    have h1 : ∀ s : ℝ, (∫ θ in (0 : ℝ)..(2 * pi), pInt shift 0 s θ) =
        ((starRingEnd ℂ zt6) ^ shift * (1 / (2 * (sqrt (3 / 2) : ℂ) * zt3))) *
          (∫ θ in (0 : ℝ)..(2 * pi), (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2)) *
          (Complex.exp (-(((1 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s) := by
      intro s
      have hmul : ∀ θ : ℝ, pInt shift 0 s θ =
          ((starRingEnd ℂ zt6) ^ shift * (1 / (2 * (sqrt (3 / 2) : ℂ) * zt3)) *
            (Complex.exp (-(((1 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s)) *
            (a0A (θ : ℂ)) ^ (-(1 : ℂ) / 2) := fun θ => by rw [hint0 shift]
      simp_rw [hmul, intervalIntegral.integral_const_mul]; ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
  have hp0_ne : pBase 0 0 ≠ 0 := by
    rw [hp0_val 0, pow_zero, one_mul]
    exact mul_ne_zero (mul_ne_zero hc0 theta_integrals_ne_zero.1)
      (tau_integral_ne_zero (Or.inl rfl))
  have hp1_eq : pBase 1 0 = starRingEnd ℂ zt6 * pBase 0 0 := by
    rw [hp0_val 1, hp0_val 0, pow_one, pow_zero, one_mul]; ring
  have hderiv_int : ∀ shift : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ), ∀ θ : ℝ,
      deriv (fun z => pInt shift z s θ) 0 =
        (zt6 ^ shift * (-(zt3 / (4 * (sqrt (3 / 2) : ℂ))))) *
          (Complex.exp (-(((5 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s) *
          (starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2)) := by
    intro shift s hs θ
    set lq := hLog 0 s
    set c := -Complex.exp lq
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have harg : HasDerivAt (fun z : ℂ => (1 : ℂ) - 4 * z ^ 3 / c ^ 2) 0 0 := by
      have h1 := (((hasDerivAt_pow 3 (0 : ℂ)).const_mul 4).div_const (c ^ 2)).const_sub 1
      simpa using h1
    have hu : HasDerivAt (fun z : ℂ => cU z c) 0 0 := by
      have h1 := ((harg.cpow_const (c := (1 : ℂ) / 2) (by
        simp [Complex.one_mem_slitPlane])).const_add 1).div_const 2
      simpa [cU] using h1
    have hflq : HasDerivAt (fun z : ℂ => cFlq z lq shift) 0 0 := by
      have h1 := (((hu.clog (by simp [hu0, Complex.one_mem_slitPlane])).const_add lq).div_const
        3).add_const (I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ))
      simpa [cFlq, c] using h1
    set flq0 := cFlq 0 lq shift
    set q0 := Complex.exp flq0
    have hexp_h : HasDerivAt (fun z : ℂ => (Complex.exp (cFlq z lq shift / 2))⁻¹)
        0 0 := by
      have h1 := ((hflq.div_const 2).cexp).inv (Complex.exp_ne_zero _)
      exact h1.congr_deriv (by rw [zero_div, mul_zero, neg_zero, zero_div])
    have hq : HasDerivAt (fun z : ℂ => Complex.exp (cFlq z lq shift)) 0 0 := by
      exact hflq.cexp.congr_deriv (mul_zero _)
    have hbq2 : HasDerivAt (fun z : ℂ =>
        z / (Complex.exp (cFlq z lq shift)) ^ 2) ((q0 ^ 2)⁻¹) 0 := by
      have hq2_0 : HasDerivAt (fun z : ℂ => (Complex.exp (cFlq z lq shift)) ^ 2) 0 0 :=
        (hq.pow 2).congr_deriv (by ring)
      have h2 := (hasDerivAt_id' (0 : ℂ)).div hq2_0 (pow_ne_zero 2 (Complex.exp_ne_zero _))
      refine h2.congr_deriv ?_
      have hqne : q0 ≠ 0 := Complex.exp_ne_zero _
      simp only [one_mul, zero_mul, sub_zero, show Complex.exp (cFlq 0 lq shift) = q0 from rfl]
      field_simp [hqne]
    have ha0_conj : 1 + (I / (sqrt 3 : ℂ)) * Complex.cos (θ : ℂ) =
        starRingEnd ℂ (a0A (θ : ℂ)) := by
      simp only [a0A, ← Complex.ofReal_cos, map_sub, map_one, map_mul, map_div₀,
        Complex.conj_I, Complex.conj_ofReal]; ring
    have hrat : HasDerivAt (fun z : ℂ =>
        cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ))
        ((q0 ^ 2)⁻¹ * (zt3 ^ 2 * starRingEnd ℂ (a0A (θ : ℂ)))) 0 := by
      have h1 := (hbq2.mul_const (zt3 ^ 2 * starRingEnd ℂ (a0A (θ : ℂ)))).const_add
        (a0A (θ : ℂ))
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_deriv
        (by ring)
      simp only [cardanoRatio_eq (Complex.exp_ne_zero _), ha0_conj]
    have ha0_sl : a0A (θ : ℂ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simp [a0A, ← Complex.ofReal_cos, div_eq_mul_inv, ← Complex.ofReal_inv]))
    have hrat_pow : HasDerivAt (fun z : ℂ =>
        (cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ)) ^ (-(1 : ℂ) / 2))
        ((-(1 : ℂ) / 2) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2) *
          ((q0 ^ 2)⁻¹ * (zt3 ^ 2 * starRingEnd ℂ (a0A (θ : ℂ))))) 0 := by
      have hrat0 : cRat 0 q0 (θ : ℂ) = a0A (θ : ℂ) := by
        rw [cardanoRatio_eq (Complex.exp_ne_zero _), zero_div, zero_mul, add_zero]
      convert hrat.cpow_const (by rwa [hrat0]) using 1
      rw [hrat0, show (-(1 : ℂ) / 2) - 1 = -(3 : ℂ) / 2 by ring]
    have hprod := ((hexp_h.mul hrat_pow).const_mul
      ((1 : ℂ) / (2 * (sqrt (3 / 2) : ℂ) * zt3))).mul_const (deriv (hLp 0) s)
    have hfun_eq : (fun z => pInt shift z s θ) = fun z =>
        ((1 : ℂ) / (2 * (sqrt (3 / 2) : ℂ) * zt3)) *
          ((Complex.exp (cFlq z lq shift / 2))⁻¹ *
            (cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ)) ^ (-(1 : ℂ) / 2)) *
          deriv (hLp 0) s := by
      ext z
      have hcn : (cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ)) ^ (-(1 : ℂ) / 2) =
          ((cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ)) ^ ((1 : ℂ) / 2))⁻¹ := by
        rw [show (-(1 : ℂ) / 2) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]
      rw [hcn]
      simp only [pInt, cSqr, div_eq_mul_inv, mul_inv, Complex.inv_I, lq]
      have hi2 := Complex.I_sq
      ring_nf; rw [hi2]; ring
    rw [hfun_eq, (show HasDerivAt (fun z => ((1 : ℂ) / (2 * (sqrt (3 / 2) : ℂ) * zt3)) *
        ((Complex.exp (cFlq z lq shift / 2))⁻¹ *
          (cRat z (Complex.exp (cFlq z lq shift)) (θ : ℂ)) ^ (-(1 : ℂ) / 2)) *
        deriv (hLp 0) s) _ 0 from hprod).deriv, zero_mul, zero_add]
    have hq5 : (Complex.exp (flq0 / 2))⁻¹ * (q0 ^ 2)⁻¹ =
        zt6 ^ shift * Complex.exp (-(((5 / 6 : ℝ) : ℂ) * lq)) := by
      simp only [q0, flq0, hflq0, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      rw [show -((lq / 3 + I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ)) / 2) +
            -((2 : ℕ) * (lq / 3 + I * ((2 * pi * (shift : ℝ) / 3 : ℝ) : ℂ))) =
          (shift : ℂ) * (I * ((pi / 3 : ℝ) : ℂ) - 2 * pi * I) +
            (-(((5 / 6 : ℝ) : ℂ) * lq)) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      congr 2
      rw [zt6, x12, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hz2 : zt3⁻¹ * zt3 ^ 2 = zt3 :=
      by rw [sq, ← mul_assoc, inv_mul_cancel₀ hz3_ne, one_mul]
    calc ((1 : ℂ) / (2 * (sqrt (3 / 2) : ℂ) * zt3)) *
          ((Complex.exp (flq0 / 2))⁻¹ *
            ((-(1 : ℂ) / 2) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2) *
              ((q0 ^ 2)⁻¹ * (zt3 ^ 2 * starRingEnd ℂ (a0A (θ : ℂ)))))) *
          deriv (hLp 0) s
        = (-(1 / (4 * (sqrt (3 / 2) : ℂ))) * (zt3⁻¹ * zt3 ^ 2)) *
            ((Complex.exp (flq0 / 2))⁻¹ * (q0 ^ 2)⁻¹) * deriv (hLp 0) s *
            (starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [hz2, hq5]; ring
  have hdp_val : ∀ shift : ℕ, deriv (pBase shift) 0 =
      (zt6 ^ shift * (-(zt3 / (4 * (sqrt (3 / 2) : ℂ))))) *
        (∫ θ in (0 : ℝ)..(2 * pi),
          starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2)) *
        (∫ s in (0 : ℝ)..1,
          Complex.exp (-(((5 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s) := by
    intro shift
    rw [(pBase_hasDerivAt shift (by simpa using div_pos baseRad0_pos (show (0 : ℝ) < 3 by
      norm_num))).deriv]
    have hfin : (({1} : Set ℝ) ∪ (lPt : Set ℝ)).Finite :=
      (Set.finite_singleton 1).union lPt.finite_toSet
    have hcongr : (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * pi),
        deriv (fun z => pInt shift z s θ) 0) =
        ∫ s in (0 : ℝ)..1,
          ((zt6 ^ shift * (-(zt3 / (4 * (sqrt (3 / 2) : ℂ))))) *
            (Complex.exp (-(((5 / 6 : ℝ) : ℂ) * hLog 0 s)) * deriv (hLp 0) s)) *
            (∫ θ in (0 : ℝ)..(2 * pi),
              starRingEnd ℂ (a0A (θ : ℂ)) * (a0A (θ : ℂ)) ^ (-(3 : ℂ) / 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero volume)] with s hs hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      have hs0 : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) :=
        ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 => hs (Or.inl (by simp [h1]))⟩,
         fun hp => hs (Or.inr hp)⟩
      simp_rw [hderiv_int shift s hs0, intervalIntegral.integral_const_mul]
    rw [hcongr, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  have hdp0_ne : deriv (pBase 0) 0 ≠ 0 := by
    rw [hdp_val 0, pow_zero, one_mul]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (div_ne_zero hz3_ne (mul_ne_zero (by norm_num) hs32_ne))) theta_integrals_ne_zero.2)
      (tau_integral_ne_zero (Or.inr rfl))
  have hdp1_eq : deriv (pBase 1) 0 = zt6 * deriv (pBase 0) 0 := by
    rw [hdp_val 1, hdp_val 0, pow_one, pow_zero, one_mul]; ring
  refine ⟨hp0_ne, hp1_eq, ?_⟩
  rw [hp1_eq, hdp1_eq,
    show pBase 0 0 * (zt6 * deriv (pBase 0) 0) -
        starRingEnd ℂ zt6 * pBase 0 0 * deriv (pBase 0) 0 =
      (zt6 - starRingEnd ℂ zt6) * pBase 0 0 * deriv (pBase 0) 0 by ring]
  refine mul_ne_zero (mul_ne_zero ?_ hp0_ne) hdp0_ne
  intro h0
  have him := congrArg Complex.im (sub_eq_zero.mp h0)
  rw [conj_zeta6, zeta6_val] at him; simp at him
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

private lemma exists_baseRad1 :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ bR0 / 4 ∧
      (∀ b ∈ Metric.ball (0 : ℂ) r₁,
        lPer (pBase 0 b) (pBase 1 b) ∈ periodDomain k3Q fVec) ∧
      (∀ b₁ ∈ Metric.ball (0 : ℂ) r₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) r₁, ∀ c : ℂ,
        (lPer (pBase 0 b₁) (pBase 1 b₁)).1 =
          c • (lPer (pBase 0 b₂) (pBase 1 b₂)).1 → b₁ = b₂) := by
  rcases pBase_at_zero_and_wronskian with ⟨hp0_ne, hp1_eq, hW_ne⟩
  have hholo : ∀ a : ℕ, DifferentiableOn ℂ (pBase a) (Metric.ball 0 (bR0 / 3)) :=
    fun a z hz => (pBase_hasDerivAt a (by simpa using hz)).differentiableAt.differentiableWithinAt
  have hre0 : 0 < (innerC k3Q (lPer (pBase 0 0) (pBase 1 0)).1
      (conjVec (lPer (pBase 0 0) (pBase 1 0)).1)).re := by
    rw [hp1_eq]; exact liftPeriod_herm_zero_pos (pBase 0 0) hp0_ne
  have hcont_re : ContinuousAt (fun b : ℂ =>
      (innerC k3Q (lPer (pBase 0 b) (pBase 1 b)).1
        (conjVec (lPer (pBase 0 b) (pBase 1 b)).1)).re) 0 := by
    have hb0_lt : ‖(0 : ℂ)‖ < bR0 / 3 := by
      rw [norm_zero]; exact div_pos baseRad0_pos (by norm_num)
    have hp_cont : ContinuousAt (fun b : ℂ => (pBase 0 b, pBase 1 b)) 0 :=
      (pBase_hasDerivAt 0 hb0_lt).continuousAt.prodMk (pBase_hasDerivAt 1 hb0_lt).continuousAt
    have hL : ContinuousAt (fun b : ℂ => (lPer (pBase 0 b) (pBase 1 b)).1) 0 :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => (lPer p.1 p.2).1)
        (f := fun b : ℂ => (pBase 0 b, pBase 1 b))
        liftPeriod_continuous.continuousAt hp_cont
    have hC : ContinuousAt (fun b : ℂ => conjVec (lPer (pBase 0 b) (pBase 1 b)).1) 0 :=
      (continuous_pi fun i =>
        Complex.continuous_conj.comp (continuous_apply i)).continuousAt.comp hL
    have hinn : Continuous (fun p : (Fin 22 → ℂ) × (Fin 22 → ℂ) => innerC k3Q p.1 p.2) := by
      simp only [innerC, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_snd))
    have hLC : ContinuousAt (fun b : ℂ =>
        ((lPer (pBase 0 b) (pBase 1 b)).1,
          conjVec (lPer (pBase 0 b) (pBase 1 b)).1)) 0 := hL.prodMk hC
    have hIC : ContinuousAt (fun b : ℂ =>
        innerC k3Q (lPer (pBase 0 b) (pBase 1 b)).1
          (conjVec (lPer (pBase 0 b) (pBase 1 b)).1)) 0 :=
      ContinuousAt.comp (g := fun p : (Fin 22 → ℂ) × (Fin 22 → ℂ) => innerC k3Q p.1 p.2)
        (f := fun b : ℂ => ((lPer (pBase 0 b) (pBase 1 b)).1,
          conjVec (lPer (pBase 0 b) (pBase 1 b)).1))
        hinn.continuousAt hLC
    exact ContinuousAt.comp (g := Complex.re)
      (f := fun b : ℂ => innerC k3Q (lPer (pBase 0 b) (pBase 1 b)).1
        (conjVec (lPer (pBase 0 b) (pBase 1 b)).1))
      Complex.continuous_re.continuousAt hIC
  obtain ⟨δ₁, hδ₁, hpos_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_re.eventually (lt_mem_nhds hre0))
  have hstrict0 : HasStrictDerivAt (pBase 0) (deriv (pBase 0) 0) 0 :=
    ((hholo 0).analyticAt (Metric.ball_mem_nhds 0 (div_pos baseRad0_pos (by
      norm_num)))).hasStrictDerivAt
  have hstrict1 : HasStrictDerivAt (pBase 1) (deriv (pBase 1) 0) 0 :=
    ((hholo 1).analyticAt (Metric.ball_mem_nhds 0 (div_pos baseRad0_pos (by
      norm_num)))).hasStrictDerivAt
  let W0 : ℂ := pBase 0 0 * deriv (pBase 1) 0 - pBase 1 0 * deriv (pBase 0) 0
  have hW_pos : 0 < ‖W0‖ := norm_pos_iff.mpr hW_ne
  let M : ℝ := 1 + ‖pBase 0 0‖ + ‖pBase 1 0‖ + ‖deriv (pBase 0) 0‖ + ‖deriv (pBase 1) 0‖
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let ε : ℝ := ‖W0‖ / (8 * M)
  have hε_pos : 0 < ε := div_pos hW_pos (by positivity)
  have hs0 := (hstrict0.hasStrictFDerivAt.isLittleO).bound hε_pos
  have hs1 := (hstrict1.hasStrictFDerivAt.isLittleO).bound hε_pos
  have hc0 := (hstrict0.hasDerivAt.continuousAt).eventually
    (Metric.ball_mem_nhds (pBase 0 0) (lt_min hε_pos zero_lt_one))
  have hc1 := (hstrict1.hasDerivAt.continuousAt).eventually
    (Metric.ball_mem_nhds (pBase 1 0) (lt_min hε_pos zero_lt_one))
  obtain ⟨u0, hu0_n, v0, hv0_n, huv0⟩ := mem_nhds_prod_iff.mp hs0
  obtain ⟨u1, hu1_n, v1, hv1_n, huv1⟩ := mem_nhds_prod_iff.mp hs1
  obtain ⟨η, hη, hη_all⟩ := Metric.eventually_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem hu0_n hv0_n)
      (inter_mem hu1_n hv1_n)) (inter_mem hc0 hc1))
  let r₁ : ℝ := min (bR0 / 4) (min δ₁ η)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith [baseRad0_pos]) (lt_min hδ₁ hη)
  refine ⟨r₁, hr₁_pos, min_le_left _ _, ?_, ?_⟩
  · intro b hb
    have hd1 : dist b 0 < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hb)
      (le_trans (min_le_right _ _) (min_le_left _ _))
    exact ⟨liftPeriod_isotropic _ _, hpos_ball hd1, innerC_k3Q_conj_im _⟩
  · intro b₁ hb₁ b₂ hb₂ c hceq
    by_contra hne
    have hsub_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsm : ∀ (v w : Fin 22 → ℂ), innerC k3Q (c • v) w = c * innerC k3Q v w :=
      fun v w => by simp [innerC, smul_dotProduct]
    have he0 : pBase 0 b₁ = c * pBase 0 b₂ := by
      have h := congrArg (fun v => innerC k3Q v (intVecToC (tVec 0))) hceq
      rw [hsm, liftPeriod_inner_t, liftPeriod_inner_t] at h
      simpa using h
    have he1 : pBase 1 b₁ = c * pBase 1 b₂ := by
      have h := congrArg (fun v => innerC k3Q v (intVecToC (tVec 1))) hceq
      rw [hsm, liftPeriod_inner_t, liftPeriod_inner_t] at h
      simpa using h
    have hdet0 : pBase 0 b₂ * ((pBase 1 b₁ - pBase 1 b₂) / (b₁ - b₂)) -
        pBase 1 b₂ * ((pBase 0 b₁ - pBase 0 b₂) / (b₁ - b₂)) = 0 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_zero_iff]
      left; rw [he0, he1]; ring
    have hm1 := hη_all (lt_of_lt_of_le (Metric.mem_ball.mp hb₁)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hm2 := hη_all (lt_of_lt_of_le (Metric.mem_ball.mp hb₂)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    let q0 : ℂ := (pBase 0 b₁ - pBase 0 b₂) / (b₁ - b₂)
    let q1 : ℂ := (pBase 1 b₁ - pBase 1 b₂) / (b₁ - b₂)
    have hq0_bd : ‖q0 - deriv (pBase 0) 0‖ ≤ ε := by
      have h : ‖pBase 0 b₁ - pBase 0 b₂ - (b₁ - b₂) • deriv (pBase 0) 0‖ ≤
          ε * ‖b₁ - b₂‖ :=
        @huv0 (b₁, b₂) ⟨hm1.1.1.1, hm2.1.1.2⟩
      rw [smul_eq_mul] at h
      dsimp [q0]; rw [div_sub' hsub_ne, norm_div, div_le_iff₀ (norm_pos_iff.mpr hsub_ne)]
      simpa [mul_comm] using h
    have hq1_bd : ‖q1 - deriv (pBase 1) 0‖ ≤ ε := by
      have h : ‖pBase 1 b₁ - pBase 1 b₂ - (b₁ - b₂) • deriv (pBase 1) 0‖ ≤
          ε * ‖b₁ - b₂‖ :=
        @huv1 (b₁, b₂) ⟨hm1.1.2.1, hm2.1.2.2⟩
      rw [smul_eq_mul] at h
      dsimp [q1]; rw [div_sub' hsub_ne, norm_div, div_le_iff₀ (norm_pos_iff.mpr hsub_ne)]
      simpa [mul_comm] using h
    have hp0_bd : ‖pBase 0 b₂ - pBase 0 0‖ ≤ min ε 1 :=
      le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hm2.2.1)
    have hp1_bd : ‖pBase 1 b₂ - pBase 1 0‖ ≤ min ε 1 :=
      le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hm2.2.2)
    have hp0_n : ‖pBase 0 b₂‖ ≤ M := by
      have := norm_add_le (pBase 0 0) (pBase 0 b₂ - pBase 0 0)
      simp only [add_sub_cancel] at this
      have h1 : ‖pBase 0 b₂ - pBase 0 0‖ ≤ 1 := le_trans hp0_bd (min_le_right _ _)
      dsimp [M]; linarith [norm_nonneg (pBase 1 0), norm_nonneg (deriv (pBase 0) 0),
        norm_nonneg (deriv (pBase 1) 0)]
    have hp1_n : ‖pBase 1 b₂‖ ≤ M := by
      have := norm_add_le (pBase 1 0) (pBase 1 b₂ - pBase 1 0)
      simp only [add_sub_cancel] at this
      have h1 : ‖pBase 1 b₂ - pBase 1 0‖ ≤ 1 := le_trans hp1_bd (min_le_right _ _)
      dsimp [M]; linarith [norm_nonneg (pBase 0 0), norm_nonneg (deriv (pBase 0) 0),
        norm_nonneg (deriv (pBase 1) 0)]
    have hdecomp : -W0 = pBase 0 b₂ * (q1 - deriv (pBase 1) 0) +
        (pBase 0 b₂ - pBase 0 0) * deriv (pBase 1) 0 -
        pBase 1 b₂ * (q0 - deriv (pBase 0) 0) -
        (pBase 1 b₂ - pBase 1 0) * deriv (pBase 0) 0 := by
      dsimp [W0, q0, q1]; linear_combination -hdet0
    have hlt : ‖W0‖ ≤ 4 * (M * ε) := by
      rw [← norm_neg W0, hdecomp]
      have t1 : ‖pBase 0 b₂ * (q1 - deriv (pBase 1) 0)‖ ≤ M * ε := by
        rw [norm_mul]; exact mul_le_mul hp0_n hq1_bd (norm_nonneg _) hM_pos.le
      have t2 : ‖(pBase 0 b₂ - pBase 0 0) * deriv (pBase 1) 0‖ ≤ M * ε := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul ?_ (le_trans hp0_bd (min_le_left _ _)) (norm_nonneg _) hM_pos.le
        dsimp [M]
        linarith [norm_nonneg (pBase 0 0), norm_nonneg (pBase 1 0), norm_nonneg (deriv (pBase 0) 0)]
      have t3 : ‖pBase 1 b₂ * (q0 - deriv (pBase 0) 0)‖ ≤ M * ε := by
        rw [norm_mul]; exact mul_le_mul hp1_n hq0_bd (norm_nonneg _) hM_pos.le
      have t4 : ‖(pBase 1 b₂ - pBase 1 0) * deriv (pBase 0) 0‖ ≤ M * ε := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul ?_ (le_trans hp1_bd (min_le_left _ _)) (norm_nonneg _) hM_pos.le
        dsimp [M]
        linarith [norm_nonneg (pBase 0 0), norm_nonneg (pBase 1 0), norm_nonneg (deriv (pBase 1) 0)]
      have s1 := norm_sub_le (pBase 0 b₂ * (q1 - deriv (pBase 1) 0) +
        (pBase 0 b₂ - pBase 0 0) * deriv (pBase 1) 0 -
        pBase 1 b₂ * (q0 - deriv (pBase 0) 0))
        ((pBase 1 b₂ - pBase 1 0) * deriv (pBase 0) 0)
      have s2 := norm_sub_le (pBase 0 b₂ * (q1 - deriv (pBase 1) 0) +
        (pBase 0 b₂ - pBase 0 0) * deriv (pBase 1) 0)
        (pBase 1 b₂ * (q0 - deriv (pBase 0) 0))
      have s3 := norm_add_le (pBase 0 b₂ * (q1 - deriv (pBase 1) 0))
        ((pBase 0 b₂ - pBase 0 0) * deriv (pBase 1) 0)
      linarith
    have heq4 : 4 * (M * ε) = ‖W0‖ / 2 := by
      dsimp [ε]; field_simp; ring
    linarith

private noncomputable def eBmp (aj ak : ℕ) (τ s : ℝ) : ℝ :=
  let amp : ℝ := τ / 10
  if s ≤ 1 / 6 then
    if aj + 1 = ak then amp * Real.sin (pi * (6 * s)) else 0
  else if s ≤ 2 / 6 then 0
  else if s ≤ 3 / 6 then
    if aj = ak then amp * Real.sin (pi * (6 * s - 2)) else 0
  else if s ≤ 4 / 6 then
    if aj = ak + 1 then amp * Real.sin (pi * (6 * s - 3)) else 0
  else if s ≤ 5 / 6 then 0
  else
    if aj = ak then amp * Real.sin (pi * (6 * s - 5)) else 0

private lemma etaBump_props (aj ak : ℕ) :
    (∀ s : ℝ, eBmp aj ak 0 s = 0) ∧
    (∀ τ : ℝ, eBmp aj ak τ 0 = 0 ∧ eBmp aj ak τ 1 = 0) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ eBmp aj ak τ s ∧ |eBmp aj ak τ s| ≤ (1 : ℝ) / 10) ∧
    ContinuousOn (Function.uncurry (eBmp aj ak)) (Icc 0 1 ×ˢ Icc 0 1) ∧
    ContDiffOn ℝ 1 (eBmp aj ak 1) (Ioo 0 1 \ (lPt : Set ℝ)) := by
  have hseg_nn : ∀ (c : Prop) [Decidable c] {τ u : ℝ},
      τ ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      0 ≤ (if c then (τ / 10) * Real.sin (pi * u) else 0) ∧
      |if c then (τ / 10) * Real.sin (pi * u) else 0| ≤ (1 : ℝ) / 10 := by
    intro c _ τ u hτ hu; split_ifs
    · have hsn : 0 ≤ Real.sin (pi * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
          (by nlinarith [Real.pi_pos, hu.2])
      have hnn : 0 ≤ τ / 10 * Real.sin (pi * u) := mul_nonneg (by linarith [hτ.1]) hsn
      refine ⟨hnn, ?_⟩
      rw [abs_of_nonneg hnn]
      calc τ / 10 * Real.sin (pi * u) ≤ (1 / 10) * 1 :=
            mul_le_mul (by linarith [hτ.2]) (Real.sin_le_one _) hsn (by norm_num)
        _ = 1 / 10 := mul_one _
    · exact ⟨le_rfl, by norm_num⟩
  have hseg_c : ∀ (c : Prop) [Decidable c] (a : ℝ),
      Continuous (fun p : ℝ × ℝ =>
        if c then (p.1 / 10) * Real.sin (pi * (6 * p.2 - a)) else 0) := by
    intro c _ a; by_cases hc : c <;> simp only [hc, ↓reduceIte]
    · exact (continuous_fst.div_const 10).mul (Real.continuous_sin.comp
        (continuous_const.mul ((continuous_const.mul continuous_snd).sub continuous_const)))
    · exact continuous_const
  have hseg_d : ∀ (c : Prop) [Decidable c] (a : ℝ),
      ContDiff ℝ 1 (fun x : ℝ =>
        if c then ((1 : ℝ) / 10) * Real.sin (pi * (6 * x - a)) else 0) := by
    intro c _ a; by_cases hc : c <;> simp only [hc, ↓reduceIte]
    · exact contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    · exact contDiff_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; unfold eBmp; split_ifs <;> simp
  · intro τ; constructor
    · rw [eBmp, if_pos (by norm_num)]; split_ifs <;> simp
    · rw [eBmp, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
        if_neg (by norm_num), if_neg (by norm_num),
        show (6 : ℝ) * 1 - 5 = 1 by norm_num, mul_one, Real.sin_pi, mul_zero, ite_self]
  · intro τ hτ s hs; unfold eBmp
    by_cases h1 : s ≤ 1 / 6
    · rw [if_pos h1]; exact hseg_nn _ hτ ⟨by linarith [hs.1], by linarith⟩
    · rw [if_neg h1]; by_cases h2 : s ≤ 2 / 6
      · rw [if_pos h2]; exact ⟨le_rfl, by norm_num⟩
      · rw [if_neg h2]; by_cases h3 : s ≤ 3 / 6
        · rw [if_pos h3]; exact hseg_nn _ hτ ⟨by linarith, by linarith⟩
        · rw [if_neg h3]; by_cases h4 : s ≤ 4 / 6
          · rw [if_pos h4]; exact hseg_nn _ hτ ⟨by linarith, by linarith⟩
          · rw [if_neg h4]; by_cases h5 : s ≤ 5 / 6
            · rw [if_pos h5]; exact ⟨le_rfl, by norm_num⟩
            · rw [if_neg h5]; exact hseg_nn _ hτ ⟨by linarith, by linarith [hs.2]⟩
  · have hcov : ∀ a b : ℝ, ∀ (f : ℝ × ℝ → ℝ), Continuous f →
        (∀ p : ℝ × ℝ, p.2 ∈ Icc a b → eBmp aj ak p.1 p.2 = f p) →
        ContinuousOn (Function.uncurry (eBmp aj ak)) (Icc 0 1 ×ˢ Icc a b) :=
      fun _ _ _ hf heq => hf.continuousOn.congr fun p hp => heq p hp.2
    have h01 := hcov 0 (1 / 6) _ (hseg_c (aj + 1 = ak) 0) fun p hs => by
      rw [eBmp, if_pos hs.2, sub_zero]
    have h12 := hcov (1 / 6) (2 / 6) _ continuous_const fun p hs => by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, eBmp, if_pos le_rfl, show (6 : ℝ) * (1 / 6) = 1 by norm_num,
          mul_one, Real.sin_pi, mul_zero, ite_self]
      · rw [eBmp, if_neg (not_le.mpr hlt), if_pos hs.2]
    have h23 := hcov (2 / 6) (3 / 6) _ (hseg_c (aj = ak) 2) fun p hs => by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, eBmp, if_neg (by norm_num), if_pos le_rfl,
          show (6 : ℝ) * (2 / 6) - 2 = 0 by norm_num, mul_zero, Real.sin_zero, mul_zero, ite_self]
      · rw [eBmp, if_neg (by linarith), if_neg (not_le.mpr hlt), if_pos hs.2]
    have h34 := hcov (3 / 6) (4 / 6) _ (hseg_c (aj = ak + 1) 3) fun p hs => by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, eBmp, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl,
          show (6 : ℝ) * (3 / 6) - 2 = 1 by norm_num, show (6 : ℝ) * (3 / 6) - 3 = 0 by norm_num,
          mul_one, mul_zero, Real.sin_pi, Real.sin_zero, mul_zero, ite_self, ite_self]
      · rw [eBmp, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hlt),
          if_pos hs.2]
    have h45 := hcov (4 / 6) (5 / 6) _ continuous_const fun p hs => by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, eBmp, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
          if_pos le_rfl, show (6 : ℝ) * (4 / 6) - 3 = 1 by norm_num,
          mul_one, Real.sin_pi, mul_zero, ite_self]
      · rw [eBmp, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_neg (not_le.mpr hlt), if_pos hs.2]
    have h56 := hcov (5 / 6) 1 _ (hseg_c (aj = ak) 5) fun p hs => by
      rcases eq_or_lt_of_le hs.1 with heq | hlt
      · rw [← heq, eBmp, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
          if_neg (by norm_num), if_pos le_rfl, show (6 : ℝ) * (5 / 6) - 5 = 0 by norm_num,
          mul_zero, Real.sin_zero, mul_zero, ite_self]
      · rw [eBmp, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_neg (not_le.mpr hlt)]
    have paste : ∀ {b c : ℝ} {g : ℝ × ℝ → ℝ},
        ContinuousOn g (Icc 0 1 ×ˢ Icc 0 b) →
        ContinuousOn g (Icc 0 1 ×ˢ Icc b c) → 0 ≤ b → b ≤ c →
        ContinuousOn g (Icc 0 1 ×ˢ Icc 0 c) := fun {b c _} h1 h2 hb hbc => by
      have hu : Icc (0 : ℝ) 1 ×ˢ Icc 0 c =
          (Icc 0 1 ×ˢ Icc 0 b) ∪ (Icc 0 1 ×ˢ Icc b c) := by
        rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc hb hbc]
      rw [hu]; intro x _
      rw [ContinuousWithinAt, nhdsWithin_union, Filter.tendsto_sup]
      constructor
      · by_cases hx1 : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 b
        · exact h1 x hx1
        · rw [Filter.not_neBot.mp fun hnb => hx1 ((isClosed_Icc.prod isClosed_Icc).closure_subset
            (mem_closure_iff_nhdsWithin_neBot.mpr hnb))]; exact Filter.tendsto_bot
      · by_cases hx2 : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc b c
        · exact h2 x hx2
        · rw [Filter.not_neBot.mp fun hnb => hx2 ((isClosed_Icc.prod isClosed_Icc).closure_subset
            (mem_closure_iff_nhdsWithin_neBot.mpr hnb))]; exact Filter.tendsto_bot
    exact paste (paste (paste (paste (paste h01 h12 (by norm_num) (by norm_num))
      h23 (by norm_num) (by norm_num)) h34 (by norm_num) (by norm_num))
      h45 (by norm_num) (by norm_num)) h56 (by norm_num) (by norm_num)
  · intro s hs
    rcases mem_open_seg_of_not_mem_part hs with h | h | h | h | h | h
    · exact ((hseg_d (aj + 1 = ak) 0).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h.2) fun x (hx : x < 1 / 6) => by
          dsimp; rw [eBmp, if_pos hx.le, sub_zero])).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          dsimp; rw [eBmp, if_neg (not_le.mpr hx.1), if_pos hx.2.le])).contDiffWithinAt
    · exact ((hseg_d (aj = ak) 2).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          dsimp; rw [eBmp, if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1),
            if_pos hx.2.le])).contDiffWithinAt
    · exact ((hseg_d (aj = ak + 1) 3).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          dsimp; rw [eBmp, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
            if_neg (not_le.mpr hx.1), if_pos hx.2.le])).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx => by
          dsimp; rw [eBmp, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
            if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1),
            if_pos hx.2.le])).contDiffWithinAt
    · exact ((hseg_d (aj = ak) 5).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h.1) fun x (hx : 5 / 6 < x) => by
          dsimp; rw [eBmp, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_neg (not_le.mpr hx)])).contDiffWithinAt

private noncomputable def k3PCyc (b : ℂ) (aj : ℕ) (k : Fin 20) :
    ClosedFiberedCycle (k3S b) :=
  let ep := etaBump_props aj (k.1 % 2)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  mkCyc b (k.1 / 2) (k.1 % 2) 1 h1 (eBmp aj (k.1 % 2) 1)
    (ep.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs => ⟨h1, hs⟩)
    ((ep.2.1 1).1.trans (ep.2.1 1).2.symm)
    (fun s hs => (ep.2.2.1 1 h1 s hs).2) ep.2.2.2.2

private lemma k3Cycle_homotopic_pert {b : ℂ} (hb : ‖b‖ < bR0) (aj : ℕ) (k : Fin 20) :
    AreHomotopicCycles (k3S b) (k3C b k) (k3PCyc b aj k) := by
  rcases etaBump_props aj (k.1 % 2) with ⟨he0, he_end, he_bd, he_cont, _⟩
  let m := k.1 / 2
  let ak := k.1 % 2
  have hpow : ∀ τ s : ℝ, (x12 ^ m * hLp τ s) ^ 12 = (hLp τ s) ^ 12 := fun τ s => by
    rw [mul_pow, ← pow_mul, mul_comm m 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  refine ⟨fun τ s => x12 ^ m * hLp τ s,
    fun τ s θ => cFib b (hLog τ s) ak (eBmp aj ak τ s) θ,
    continuousOn_const.mul homLoop0_cont,
    fun τ _ => by simp only [homLoop0_closed],
    fun τ hτ s hs => k3Surface_not_singular_of_norm hb
      (by rw [hpow]; exact homLoop0_one_sub_pow12_norm hτ hs),
    fun s _ => ⟨rfl, rfl⟩, ?_,
    fun τ hτ θ _ => by change cFib _ _ _ _ _ = cFib _ _ _ _ _; rw [homLogNegC0_closed, (he_end τ).1,
      (he_end τ).2],
    fun τ _ s _ => cardanoFiber_periodic _ _ _ _,
    fun τ hτ s hs θ _ => cardanoFiber_onFiber hb
      (by rw [hpow]; exact homLogNegC0_exp hτ hs)
      (by rw [hpow]; exact homLoop0_one_sub_pow12_norm hτ hs) ak _ θ,
    fun s _ θ _ => by
      refine ⟨?_, ?_⟩
      · change cFib b (hLog 0 s) ak (eBmp aj ak 0 s) θ =
          cFib (clB b) (hLog 0 s) ak 0 θ
        rw [he0 s, clampBase_eq hb]
      · change cFib b (hLog 1 s) ak (eBmp aj ak 1 s) θ =
          cFib (clB b) (hLog 1 s) ak (eBmp aj ak 1 s) θ
        rw [clampBase_eq hb]⟩
  have hrew : (fun p : ℝ × ℝ × ℝ =>
      cFib b (hLog p.1 p.2.1) ak (eBmp aj ak p.1 p.2.1) p.2.2) =
      fun p : ℝ × ℝ × ℝ =>
        cFib b
          (hLog p.1 p.2.1 + I * ((2 * pi * (ak : ℝ) : ℝ) : ℂ))
          0 (eBmp aj ak p.1 p.2.1) p.2.2 := by
    funext p; exact cardanoFiber_shift _ _ _ _ _
  rw [hrew]
  have h12 : Continuous (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  refine ContinuousOn.comp
    (f := fun p : ℝ × ℝ × ℝ =>
      (b, hLog p.1 p.2.1 + I * ((2 * pi * (ak : ℝ) : ℝ) : ℂ),
        eBmp aj ak p.1 p.2.1, p.2.2))
    cardanoFiber_joint_cont
    (continuousOn_const.prodMk
      (((homLogNegC0_cont.comp h12.continuousOn fun p hp => ⟨hp.1, hp.2.1⟩).add
        continuousOn_const).prodMk
        ((he_cont.comp h12.continuousOn fun p hp => ⟨hp.1, hp.2.1⟩).prodMk
          (continuous_snd.comp continuous_snd).continuousOn)))
    fun ⟨τ, s, θ⟩ ⟨hτ, hs, _⟩ => ⟨hb, ?_, (he_bd τ hτ s hs).2⟩
  rw [Complex.exp_add,
    show I * ((2 * pi * (ak : ℝ) : ℝ) : ℂ) =
      (ak : ℂ) * (2 * pi * I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one, homLogNegC0_exp hτ hs]
  exact homLoop0_one_sub_pow12_norm hτ hs

private def inSec0 (z : ℂ) : Prop :=
  0 < z.im ∧ 0 < (starRingEnd ℂ z * x12).im

private lemma xi12_conj_sym :
    x12 * starRingEnd ℂ (hBp 1) = hBp 1 ∧
    x12 * starRingEnd ℂ (hE0 1) = hE1 1 := by
  refine ⟨?_, ?_⟩
  · simp only [hBp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, map_div₀, Complex.conj_ofNat,
      show starRingEnd ℂ (pi : ℂ) = (pi : ℂ) from Complex.conj_ofReal _]
    rw [x12, mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  · simp only [hE0, hE1, map_sub, map_one, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, neg_mul]
    congr 2; congr 1; push_cast; ring

private lemma pert_endpoints_in_sector :
    inSec0 (hBp 1) ∧ inSec0 (hE0 1) ∧ inSec0 (hE1 1) := by
  have hp_im : 0 < (hBp 1).im := by
    simp only [hBp, show I * (pi / 12 : ℂ) =
        ((pi / 12 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_one]
    rw [zero_add]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 12)) (by linarith [Real.pi_pos]))
  have hp : inSec0 (hBp 1) :=
    ⟨hp_im, by rwa [mul_comm, xi12_conj_sym.1]⟩
  have hq0_im : 0 < (hE0 1).im := by
    have hsin : 0 < Real.sin aSh :=
      Real.sin_pos_of_pos_of_lt_pi (by unfold aSh; norm_num)
        (by unfold aSh; linarith [Real.pi_gt_three])
    have hr : hRd 1 = lRd / 2 := by unfold hRd; ring
    simp only [hE0, hr, show I * ((-(1 * aSh) : ℝ) : ℂ) =
        ((-aSh : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith [loopRad_pos]
  have hq1_im : 0 < (hE1 1).im := by
    have hdiff : ‖hE1 1 - x12‖ = lRd / 2 := by
      have hr : hRd 1 = lRd / 2 := by unfold hRd; ring
      have : hE1 1 - x12 = -x12 * ((lRd / 2 : ℝ) : ℂ) *
          Complex.exp (I * ((1 * aSh : ℝ) : ℂ)) := by
        simp only [hE1, hr]; push_cast; ring
      rw [this, norm_mul, norm_mul, norm_neg, norm_xi12, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [loopRad_pos]), mul_comm I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hxi_im : (x12).im = 1 / 2 := by rw [xi12_val]; simp
    have him := le_trans (Complex.abs_im_le_norm (hE1 1 - x12)) hdiff.le
    simp only [Complex.sub_im, hxi_im, abs_le] at him
    unfold lRd at him; linarith
  have hq0 : inSec0 (hE0 1) :=
    ⟨hq0_im, by rwa [mul_comm, xi12_conj_sym.2]⟩
  have hq1 : inSec0 (hE1 1) := by
    refine ⟨hq1_im, ?_⟩
    have : starRingEnd ℂ (hE1 1) * x12 = hE0 1 := by
      have h := congrArg (starRingEnd ℂ) xi12_conj_sym.2
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h
      have h1 : x12 * starRingEnd ℂ x12 = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_xi12]; norm_num
      calc starRingEnd ℂ (hE1 1) * x12
          = (x12 * starRingEnd ℂ x12) * hE0 1 := by rw [← h]; ring
        _ = hE0 1 := by rw [h1, one_mul]
    rwa [this]
  exact ⟨hp, hq0, hq1⟩

private lemma inOpenSector0_convex {z₁ z₂ : ℂ} (h₁ : inSec0 z₁) (h₂ : inSec0 z₂)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    inSec0 (((1 - v : ℝ) : ℂ) * z₁ + (v : ℂ) * z₂) := by
  have him1 : (((1 - v : ℝ) : ℂ) * z₁ + (v : ℂ) * z₂).im =
      (1 - v) * z₁.im + v * z₂.im := by simp
  have him2 : (starRingEnd ℂ (((1 - v : ℝ) : ℂ) * z₁ + (v : ℂ) * z₂) * x12).im =
      (1 - v) * (starRingEnd ℂ z₁ * x12).im + v * (starRingEnd ℂ z₂ * x12).im := by
    rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, add_mul,
      mul_assoc, mul_assoc]; simp
  rcases eq_or_lt_of_le hv.1 with rfl | hpos
  · exact ⟨by rw [him1]; linarith [h₁.1], by rw [him2]; linarith [h₁.2]⟩
  · exact ⟨by rw [him1]; nlinarith [h₁.1, h₂.1, hv.2],
      by rw [him2]; nlinarith [h₁.2, h₂.2, hv.2]⟩

private lemma xi12_pow_not_inOpenSector0 (e : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ¬inSec0 (x12 ^ e * (r : ℂ)) := by
  rw [← Nat.div_add_mod e 12, pow_add, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  have hlt : e % 12 < 12 := Nat.mod_lt e (by norm_num : 0 < 12)
  have him_pow : ∀ m : ℕ, (x12 ^ m).im = Real.sin ((m : ℝ) * (pi / 6)) := fun m => by
    rw [x12, ← Complex.exp_nat_mul,
      show (m : ℕ) * (I * (pi / 6 : ℂ)) =
        (((m : ℝ) * (pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hconj_pow : ∀ m : ℕ, m ≤ 11 →
      (starRingEnd ℂ (x12 ^ m) * x12).im = Real.sin (((1 : ℝ) - m) * (pi / 6)) := by
    intro m _
    rw [x12, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add,
      show starRingEnd ℂ ((m : ℕ) * (I * (pi / 6 : ℂ))) +
          I * (pi / 6 : ℂ) =
        ((((1 : ℝ) - m) * (pi / 6) : ℝ) : ℂ) * I by
        simp [Complex.conj_ofReal, map_ofNat]; ring,
      Complex.exp_ofReal_mul_I_im]
  rintro ⟨h1, h2⟩
  rw [mul_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    him_pow] at h1
  rw [map_mul, Complex.conj_ofReal, mul_right_comm, mul_comm _ (r : ℂ), Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    hconj_pow _ (by omega)] at h2
  set m := e % 12
  by_cases hm0 : m = 0
  · rw [hm0] at h1; simp at h1
  · by_cases hm6 : m ≤ 6
    · have hle : Real.sin (((1 : ℝ) - m) * (pi / 6)) ≤ 0 := by
        rw [show ((1 : ℝ) - m) * (pi / 6) = -(((m : ℝ) - 1) * (pi / 6)) by ring,
          Real.sin_neg, neg_nonpos]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have hm6' : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg (by linarith) (by linarith [Real.pi_pos]))
          (by nlinarith [Real.pi_pos])
      nlinarith
    · have hle : Real.sin ((m : ℝ) * (pi / 6)) ≤ 0 := by
        rw [show (m : ℝ) * (pi / 6) = ((m : ℝ) - 6) * (pi / 6) + pi by ring,
          Real.sin_add_pi, neg_nonpos]
        have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
        have hm11 : (m : ℝ) ≤ 11 := by exact_mod_cast (show m ≤ 11 by omega)
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg (by linarith) (by linarith [Real.pi_pos]))
          (by nlinarith [Real.pi_pos])
      nlinarith

private lemma xi12_pow_dist_from_sector {e : ℕ} (he : 2 ≤ e ∧ e ≤ 11)
    {w : ℂ} (hw : inSec0 w) : lRd < ‖w - x12 ^ e‖ := by
  have him_pow : ∀ m : ℕ, (x12 ^ m).im = Real.sin ((m : ℝ) * (pi / 6)) := fun m => by
    rw [x12, ← Complex.exp_nat_mul,
      show (m : ℕ) * (I * (pi / 6 : ℂ)) =
        (((m : ℝ) * (pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  by_cases he6 : e ≤ 6
  · have h2 : (starRingEnd ℂ (x12 ^ e) * x12).im ≤ -(1 / 2) := by
      have hval : (starRingEnd ℂ (x12 ^ e) * x12).im =
          -Real.sin (((e : ℝ) - 1) * (pi / 6)) := by
        rw [x12, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add,
          show starRingEnd ℂ ((e : ℕ) * (I * (pi / 6 : ℂ))) +
              I * (pi / 6 : ℂ) =
            ((-(((e : ℝ) - 1) * (pi / 6)) : ℝ) : ℂ) * I by
            simp [Complex.conj_ofReal, map_ofNat]; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      rcases he with ⟨he1, _⟩; rw [hval]; interval_cases e <;> simp only [Nat.cast_ofNat]
      · rw [show ((2 : ℝ) - 1) * (pi / 6) = pi / 6 by ring, Real.sin_pi_div_six]
      · rw [show ((3 : ℝ) - 1) * (pi / 6) = pi / 3 by ring, Real.sin_pi_div_three]
        have : (1 : ℝ) ≤ sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · rw [show ((4 : ℝ) - 1) * (pi / 6) = pi / 2 by ring, Real.sin_pi_div_two]; linarith
      · rw [show ((5 : ℝ) - 1) * (pi / 6) = pi - pi / 3 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_three]
        have : (1 : ℝ) ≤ sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · rw [show ((6 : ℝ) - 1) * (pi / 6) = pi - pi / 6 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_six]
    have hn : ‖w - x12 ^ e‖ = ‖starRingEnd ℂ (w - x12 ^ e) * x12‖ := by
      rw [norm_mul, RingHomIsometric.norm_map, norm_xi12, mul_one]
    have him := Complex.abs_im_le_norm (starRingEnd ℂ (w - x12 ^ e) * x12)
    rw [map_sub, sub_mul, Complex.sub_im] at him
    have : (1 : ℝ) / 2 ≤ ‖w - x12 ^ e‖ := by
      rw [hn, map_sub, sub_mul]; linarith [hw.2, (abs_le.mp him).2]
    unfold lRd; linarith
  · have h7 : (x12 ^ e).im ≤ -(1 / 2) := by
      rcases he with ⟨_, he2⟩; rw [him_pow]; interval_cases e <;> simp only [Nat.cast_ofNat]
      · rw [show (7 : ℝ) * (pi / 6) = pi / 6 + pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_six]
      · rw [show (8 : ℝ) * (pi / 6) = pi / 3 + pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_three]
        have : (1 : ℝ) ≤ sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · rw [show (9 : ℝ) * (pi / 6) = pi / 2 + pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]; linarith
      · rw [show (10 : ℝ) * (pi / 6) = (pi - pi / 3) + pi by ring,
          Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
        have : (1 : ℝ) ≤ sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · rw [show (11 : ℝ) * (pi / 6) = (pi - pi / 6) + pi by ring,
          Real.sin_add_pi, Real.sin_pi_sub, Real.sin_pi_div_six]
    have him := Complex.abs_im_le_norm (w - x12 ^ e)
    rw [Complex.sub_im] at him
    have : (1 : ℝ) / 2 ≤ ‖w - x12 ^ e‖ := by
      linarith [hw.1, le_abs_self (w.im - (x12 ^ e).im)]
    unfold lRd; linarith

private lemma dist_xi12_pow_one {e : ℕ} (he : e % 12 ≠ 0) :
    (1 : ℝ) / 2 ≤ ‖x12 ^ e - 1‖ := by
  rw [← Nat.div_add_mod e 12, pow_add, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  set m := e % 12
  have hm : 1 ≤ m ∧ m ≤ 11 := ⟨Nat.pos_of_ne_zero he, by
    have := Nat.mod_lt e (by norm_num : 0 < 12); omega⟩
  have h1 : (1 : ℝ) / 2 ≤ ‖x12 - 1‖ := by
    rw [norm_sub_rev, Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _),
      xi12_val, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im]
    have hsq : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hub : sqrt 3 ≤ 7 / 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith
  have hnsq : ∀ k : ℕ, Complex.normSq (x12 ^ k - 1) =
      2 - 2 * Real.cos ((k : ℝ) * (pi / 6)) := fun k => by
    rw [x12, ← Complex.exp_nat_mul,
      show (k : ℕ) * (I * (pi / 6 : ℂ)) =
        (((k : ℝ) * (pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.one_im]
    linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * (pi / 6))]
  have hcos_le : Real.cos ((m : ℝ) * (pi / 6)) ≤ Real.cos (pi / 6) := by
    by_cases hm6 : m ≤ 6
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
      have hm6' : (m : ℝ) ≤ 6 := by exact_mod_cast hm6
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · rw [show (m : ℝ) * (pi / 6) = 2 * pi - (12 - (m : ℝ)) * (pi / 6) by ring,
        Real.cos_two_pi_sub]
      have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
      have hm11 : (m : ℝ) ≤ 11 := by exact_mod_cast hm.2
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  calc (1 : ℝ) / 2 ≤ ‖x12 - 1‖ := h1
    _ ≤ ‖x12 ^ m - 1‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        have h1' := hnsq 1; simp only [Nat.cast_one, one_mul, pow_one] at h1'
        rw [h1', hnsq m]; linarith

private lemma unique_seg_circle_cross :
    ∃ (v₀ u₀ : ℝ), v₀ ∈ Ioo (0 : ℝ) 1 ∧ u₀ ∈ Ioo (1 / 2 : ℝ) 1 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
        ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 =
          1 - (lRd : ℂ) * Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) ↔
          v = v₀ ∧ u = u₀) ∧
      0 < (starRingEnd ℂ (-(lRd : ℂ) * (I * (12 * pi : ℂ)) *
            Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ))) *
          (hE0 1 - hBp 1)).im := by
  set p := hBp 1
  set q := hE0 1
  have hp_n : ‖p‖ = 1 / 4 := by
    simp only [p, hBp, norm_mul, Complex.norm_real,
      show I * (pi / 12 : ℂ) = ((pi / 12 : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  have hp1 : (1 : ℝ) / 2 < ‖p - 1‖ := by
    have := norm_sub_le (1 : ℂ) p
    rw [norm_one, hp_n, show (1 : ℂ) - p = -(p - 1) by ring, norm_neg] at this
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 - p‖ + ‖p‖ := by simpa using norm_add_le (1 - p) p
    rw [norm_one, hp_n, norm_sub_rev] at htri; linarith
  have hq1 : ‖q - 1‖ = lRd / 2 := by
    have hr : hRd 1 = lRd / 2 := by unfold hRd; ring
    have : q - 1 = -((lRd / 2 : ℝ) : ℂ) *
        Complex.exp (I * ((-(1 * aSh) : ℝ) : ℂ)) := by
      simp only [q, hE0, hr]; ring
    rw [this, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [loopRad_pos]), mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let f : ℝ → ℝ := fun v => Complex.normSq (((1 - v : ℝ) : ℂ) * p + (v : ℂ) * q - 1)
  have hf_quad : ∀ v : ℝ, f v = Complex.normSq (p - 1) +
      2 * (starRingEnd ℂ (p - 1) * (q - p)).re * v + Complex.normSq (q - p) * v ^ 2 := by
    intro v; dsimp [f]
    rw [show ((1 - v : ℝ) : ℂ) * p + (v : ℂ) * q - 1 = (p - 1) + (v : ℂ) * (q - p) by
      push_cast; ring, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, Complex.conj_re,
      Complex.conj_im]
    ring
  have hf0 : lRd ^ 2 < f 0 := by
    dsimp [f]; simp only [sub_zero, Complex.ofReal_one, one_mul,
      zero_mul, add_zero, Complex.normSq_eq_norm_sq]
    have : lRd < 1 / 2 := by unfold lRd; norm_num
    nlinarith [loopRad_pos]
  have hf1 : f 1 < lRd ^ 2 := by
    dsimp [f]; simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, one_mul,
      Complex.normSq_eq_norm_sq, hq1]
    nlinarith [loopRad_pos]
  have hfc : ContinuousOn f (Icc 0 1) := by
    exact ((by fun_prop : Continuous fun v : ℝ => _).congr fun v => (hf_quad v).symm).continuousOn
  obtain ⟨v₀, hv₀I, hv₀_eq⟩ := intermediate_value_Icc' zero_le_one hfc ⟨hf1.le, hf0.le⟩
  have hv₀ : v₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hv₀I.1 fun h => by rw [← h] at hv₀_eq; linarith,
     lt_of_le_of_ne hv₀I.2 fun h => by rw [h] at hv₀_eq; linarith⟩
  have hqp_pos : 0 < Complex.normSq (q - p) := Complex.normSq_pos.mpr fun h0 => by
    have he := sub_eq_zero.mp h0; rw [he] at hq1; unfold lRd at hq1; linarith
  have hf_unique : ∀ v ∈ Icc (0 : ℝ) 1, f v = lRd ^ 2 → v = v₀ := by
    intro v hv hfv
    by_contra hne
    set A := Complex.normSq (q - p)
    set B := 2 * (starRingEnd ℂ (p - 1) * (q - p)).re
    have hdiff1 : A * (v + v₀) + B = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne) (by
        have e1 := hf_quad v; have e2 := hf_quad v₀; nlinarith)
    have hdiff2 : (1 - v₀) * (A * (1 + v₀) + B) < 0 := by
      have e1 := hf_quad 1; have e2 := hf_quad v₀; nlinarith
    have hlt1 : A * (1 + v₀) + B < 0 := by nlinarith [hv₀.2]
    have : A * (1 - v) < 0 := by linarith
    nlinarith [hv.2]
  have hslope_neg : (starRingEnd ℂ (((1 - v₀ : ℝ) : ℂ) * p + (v₀ : ℂ) * q - 1) *
      (q - p)).re < 0 := by
    have hconv : 2 * (starRingEnd ℂ (((1 - v₀ : ℝ) : ℂ) * p + (v₀ : ℂ) * q - 1) *
        (q - p)).re * (1 - v₀) + Complex.normSq (q - p) * (1 - v₀) ^ 2 = f 1 - f v₀ := by
      have hsub : q - 1 = (((1 - v₀ : ℝ) : ℂ) * p + (v₀ : ℂ) * q - 1) +
          ((1 - v₀ : ℝ) : ℂ) * (q - p) := by push_cast; ring
      have hf1' : f 1 = Complex.normSq (q - 1) := by dsimp [f]; simp
      rw [hf1', hsub]; dsimp [f]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hlt : f 1 - f v₀ < 0 := by linarith
    have hsq_pos : 0 < Complex.normSq (q - p) * (1 - v₀) ^ 2 :=
      mul_pos hqp_pos (sq_pos_of_pos (by linarith [hv₀.2]))
    nlinarith [hv₀.2]
  set z₀ : ℂ := ((1 - v₀ : ℝ) : ℂ) * p + (v₀ : ℂ) * q
  set w₀ : ℂ := (1 - z₀) / (lRd : ℂ)
  have hw₀_n : ‖w₀‖ = 1 := by
    dsimp [w₀]; rw [norm_div, norm_sub_rev, Complex.norm_real,
      Real.norm_of_nonneg loopRad_pos.le, div_eq_one_iff_eq (ne_of_gt loopRad_pos)]
    have : ‖z₀ - 1‖ ^ 2 = lRd ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact hv₀_eq
    nlinarith [norm_nonneg (z₀ - 1), loopRad_pos]
  have hw₀_im : w₀.im < 0 := by
    have hz_im : 0 < z₀.im :=
      (inOpenSector0_convex pert_endpoints_in_sector.1 pert_endpoints_in_sector.2.1 hv₀I).1
    dsimp [w₀]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, Complex.one_im, zero_sub]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr loopRad_pos) (neg_neg_of_pos hz_im)
  have harg_range : Complex.arg w₀ ∈ Ioo (-pi) 0 :=
    ⟨lt_of_le_of_ne (Complex.neg_pi_lt_arg w₀).le (ne_of_lt (Complex.neg_pi_lt_arg w₀)),
     Complex.arg_neg_iff.mpr hw₀_im⟩
  let u₀ : ℝ := (Complex.arg w₀ + 2 * pi) / (2 * pi)
  have hu₀ : u₀ ∈ Ioo (1 / 2 : ℝ) 1 := by
    dsimp [u₀]; rw [Set.mem_Ioo, lt_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    exact ⟨by linarith [harg_range.1], by linarith [harg_range.2]⟩
  have hexp_u₀ : Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) = w₀ := by
    have hmul : 2 * pi * u₀ = Complex.arg w₀ + 2 * pi :=
      mul_div_cancel₀ _ (ne_of_gt Real.two_pi_pos)
    rw [hmul, exp_add_two_pi_I_phase, mul_comm I]
    have h1 := Complex.norm_mul_exp_arg_mul_I w₀
    rwa [hw₀_n, Complex.ofReal_one, one_mul] at h1
  have hz₀_eq : z₀ = 1 - (lRd : ℂ) *
      Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) := by
    rw [hexp_u₀]; dsimp [w₀]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt loopRad_pos))]; ring
  refine ⟨v₀, u₀, hv₀, hu₀, ?_, ?_⟩
  · intro v hv u hu; constructor
    · intro heq
      have hfv : f v = lRd ^ 2 := by
        dsimp [f]; rw [heq, show 1 - (lRd : ℂ) *
            Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) - 1 =
          -(lRd : ℂ) * Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) by ring,
          Complex.normSq_eq_norm_sq, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg loopRad_pos.le, mul_comm I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hvv : v = v₀ := hf_unique v hv hfv
      subst hvv
      refine ⟨rfl, ?_⟩
      change z₀ = _ at heq
      rw [hz₀_eq] at heq
      have hexp_eq : Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) =
          Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt loopRad_pos))
          (by linear_combination heq)
      rcases Complex.exp_eq_exp_iff_exists_int.mp hexp_eq with ⟨k, hk⟩
      have hki : 2 * pi * u = 2 * pi * u₀ + (k : ℝ) * (2 * pi) := by
        have h := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          show (2 * (pi : ℂ)).re = 2 * pi by simp,
          show (2 * (pi : ℂ)).im = 0 by simp,
          one_mul, zero_mul, mul_one, mul_zero, add_zero] at h
        linarith
      have hku : u = u₀ + (k : ℝ) :=
        mul_left_cancel₀ (ne_of_gt Real.two_pi_pos) (by linarith)
      have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hu.1, hu₀.2]
        have h2 : (k : ℝ) < 1 := by linarith [hu.2, hu₀.1]
        have z1 : (-1 : ℤ) < k := by exact_mod_cast h1
        have z2 : k < 1 := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, add_zero] at hku; exact hku
    · rintro ⟨rfl, rfl⟩; exact hz₀_eq
  · have hrew : -(lRd : ℂ) * (I * (12 * pi : ℂ)) *
        Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) =
        ((12 * pi : ℝ) : ℂ) * I * (z₀ - 1) := by
      rw [hz₀_eq]; push_cast; ring
    rw [hrew, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show ((12 * pi : ℝ) : ℂ) * -I * starRingEnd ℂ (z₀ - 1) * (q - p) =
        ((-12 * pi : ℝ) : ℂ) * (I * (starRingEnd ℂ (z₀ - 1) * (q - p))) by
        push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.I_mul_im]
    nlinarith [Real.pi_pos, hslope_neg]

private lemma cross_far_from_other_cusp :
    ∀ v ∈ Icc (0 : ℝ) 1,
      lRd < ‖((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 - x12‖ ∧
      lRd < ‖((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 - 1‖ := by
  intro v hv
  have h1 : lRd < ‖((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 - x12‖ := by
    have hp_im : (hBp 1).im ≤ 1 / 4 :=
      le_trans (Complex.im_le_norm _) (by
        rw [hBp, norm_mul, show I * (pi / 12 : ℂ) =
            ((pi / 12 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num)
    have hq_im : (hE0 1).im ≤ lRd := by
      have hr : hRd 1 = lRd / 2 := by unfold hRd; ring
      have hn : ‖hE0 1 - 1‖ = lRd / 2 := by
        rw [show hE0 1 - 1 = -((lRd / 2 : ℝ) : ℂ) *
            Complex.exp (I * ((-(1 * aSh) : ℝ) : ℂ)) by
          simp [hE0, hr],
          norm_mul, norm_neg, Complex.norm_real, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [Real.norm_of_nonneg (by linarith [loopRad_pos])]
      have := le_trans (Complex.im_le_norm (hE0 1 - 1)) hn.le
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
      linarith [loopRad_pos]
    have hxi_im : x12.im = 1 / 2 := by rw [xi12_val]; simp
    have hz_im : (((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1).im ≤ 1 / 4 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have : lRd ≤ 1 / 4 := by unfold lRd; norm_num
      nlinarith [hv.1, hv.2]
    have him := Complex.abs_im_le_norm
      (((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 - x12)
    rw [Complex.sub_im, hxi_im] at him
    have : (1 : ℝ) / 4 ≤ ‖((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 - x12‖ := by
      linarith [neg_le_abs
        ((((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1).im - 1 / 2)]
    unfold lRd; linarith
  refine ⟨h1, ?_⟩
  have hsym : ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 - 1 =
      x12 * starRingEnd ℂ
        (((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 - x12) := by
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, mul_sub, mul_add]
    have hx : x12 * starRingEnd ℂ x12 = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_xi12]; norm_num
    calc ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 - 1
        = ((1 - v : ℝ) : ℂ) * (x12 * starRingEnd ℂ (hBp 1)) +
            (v : ℂ) * (x12 * starRingEnd ℂ (hE0 1)) - x12 * starRingEnd ℂ x12 := by
          rw [xi12_conj_sym.1, xi12_conj_sym.2, hx]
      _ = _ := by ring
  rw [hsym, norm_mul, norm_xi12, one_mul, RingHomIsometric.norm_map]; exact h1

private lemma homLoop0_zero_dist_cusps {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (e : ℕ) :
    lRd ≤ ‖hLp 0 s - x12 ^ e‖ := by
  have hray : ∀ r ∈ Icc (0 : ℝ) (1 - lRd), ∀ m : ℕ, lRd ≤ ‖(r : ℂ) - x12 ^ m‖ := by
    intro r hr m
    by_cases hm : m % 12 = 0
    · have hp : x12 ^ m = 1 := by
        rw [← Nat.div_add_mod m 12, hm, add_zero, pow_mul, xi12_pow_twelve, one_pow]
      rw [hp, show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.2, loopRad_pos])]
      linarith [hr.2]
    · have him_or_re : lRd ≤ ‖(r : ℂ) - x12 ^ m‖ := by
        rw [← Nat.div_add_mod m 12, pow_add, pow_mul, xi12_pow_twelve, one_pow, one_mul]
        set k := m % 12
        have hk : 1 ≤ k ∧ k ≤ 11 :=
          ⟨Nat.pos_of_ne_zero hm, by have := Nat.mod_lt m (by norm_num : 0 < 12); omega⟩
        by_cases hk6 : k = 6
        · rw [hk6, xi12_pow_six, show (r : ℂ) - -1 = ((r + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
          unfold lRd; linarith [hr.1]
        · have him_abs : (1 : ℝ) / 2 ≤ |(x12 ^ k).im| := by
            have heq : (x12 ^ k).im = Real.sin ((k : ℝ) * (pi / 6)) := by
              rw [x12, ← Complex.exp_nat_mul,
                show (k : ℕ) * (I * (pi / 6 : ℂ)) =
                  (((k : ℝ) * (pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
                Complex.exp_ofReal_mul_I_im]
            rw [heq]
            have hs3 : (1 : ℝ) ≤ sqrt 3 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            rcases hk with ⟨hk1, hk2⟩; interval_cases k <;> simp only [Nat.cast_one, Nat.cast_ofNat]
            · rw [one_mul, Real.sin_pi_div_six]; linarith
            · rw [show (2 : ℝ) * (pi / 6) = pi / 3 by ring, Real.sin_pi_div_three,
                abs_of_nonneg (by positivity)]; linarith
            · rw [show (3 : ℝ) * (pi / 6) = pi / 2 by ring, Real.sin_pi_div_two]; linarith
            · rw [show (4 : ℝ) * (pi / 6) = pi - pi / 3 by ring,
                Real.sin_pi_sub, Real.sin_pi_div_three, abs_of_nonneg (by positivity)]; linarith
            · rw [show (5 : ℝ) * (pi / 6) = pi - pi / 6 by ring,
                Real.sin_pi_sub, Real.sin_pi_div_six]; linarith
            · exact absurd rfl hk6
            · rw [show (7 : ℝ) * (pi / 6) = pi / 6 + pi by ring,
                Real.sin_add_pi, abs_neg, Real.sin_pi_div_six]; linarith
            · rw [show (8 : ℝ) * (pi / 6) = pi / 3 + pi by ring,
                Real.sin_add_pi, abs_neg, Real.sin_pi_div_three,
                abs_of_nonneg (by positivity)]; linarith
            · rw [show (9 : ℝ) * (pi / 6) = pi / 2 + pi by ring,
                Real.sin_add_pi, abs_neg, Real.sin_pi_div_two]; linarith
            · rw [show (10 : ℝ) * (pi / 6) = (pi - pi / 3) + pi by ring,
                Real.sin_add_pi, abs_neg, Real.sin_pi_sub, Real.sin_pi_div_three,
                abs_of_nonneg (by positivity)]; linarith
            · rw [show (11 : ℝ) * (pi / 6) = (pi - pi / 6) + pi by ring,
                Real.sin_add_pi, abs_neg, Real.sin_pi_sub, Real.sin_pi_div_six]; linarith
          have h1 := Complex.abs_im_le_norm ((r : ℂ) - x12 ^ k)
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
          unfold lRd; linarith
      exact him_or_re
  have hcirc : ∀ φ : ℝ, ∀ m : ℕ,
      lRd ≤ ‖(1 - (lRd : ℂ) * Complex.exp (I * (φ : ℂ))) - x12 ^ m‖ := by
    intro φ m
    set w : ℂ := (lRd : ℂ) * Complex.exp (I * (φ : ℂ))
    have hwn : ‖w‖ = lRd := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg loopRad_pos.le,
        mul_comm I, Complex.norm_exp_ofReal_mul_I]
    by_cases hm : m % 12 = 0
    · have hp : x12 ^ m = 1 := by
        rw [← Nat.div_add_mod m 12, hm, add_zero, pow_mul, xi12_pow_twelve, one_pow]
      rw [hp, show (1 - w) - 1 = -w by ring, norm_neg, hwn]
    · have hd := dist_xi12_pow_one hm
      have htri : ‖x12 ^ m - 1‖ ≤ ‖(1 - w) - x12 ^ m‖ + ‖w‖ := by
        calc ‖x12 ^ m - 1‖ = ‖-((1 - w) - x12 ^ m) - w‖ := by congr 1; ring
          _ ≤ ‖-((1 - w) - x12 ^ m)‖ + ‖w‖ := norm_sub_le _ _
          _ = ‖(1 - w) - x12 ^ m‖ + ‖w‖ := by rw [norm_neg]
      rw [hwn] at htri; unfold lRd at htri ⊢; linarith
  have hshift1 : ∀ z : ℂ, ‖x12 * z - x12 ^ e‖ = ‖z - x12 ^ (e + 11)‖ := fun z => by
    have : x12 ^ e = x12 * x12 ^ (e + 11) := by
      rw [← pow_succ', show e + 11 + 1 = e + 12 by omega, pow_add, xi12_pow_twelve, mul_one]
    rw [this, ← mul_sub, norm_mul, norm_xi12, one_mul]
  have he0 : hE0 0 = ((1 - lRd : ℝ) : ℂ) := by
    simp [hE0, hRd]
  have he1 : hE1 0 = x12 * ((1 - lRd : ℝ) : ℂ) := by
    simp [hE1, hRd]
  have hbp : hBp 0 = 0 := by simp [hBp]
  have hlr : 0 ≤ 1 - lRd := by unfold lRd; norm_num
  unfold hLp
  by_cases h1 : s ≤ 1 / 6
  · simp only [h1, ↓reduceIte, hbp, he0, mul_zero, zero_add, ← Complex.ofReal_mul]
    exact hray _ ⟨mul_nonneg (by linarith [hs.1]) hlr,
      mul_le_of_le_one_left hlr (by linarith)⟩ e
  · by_cases h2 : s ≤ 2 / 6
    · simp only [h1, h2, ↓reduceIte, hRd, zero_div, sub_zero, one_mul, zero_mul,
        neg_zero, zero_add]
      exact hcirc _ e
    · by_cases h3 : s ≤ 3 / 6
      · simp only [h1, h2, h3, ↓reduceIte, hbp, he0, mul_zero, add_zero, ← Complex.ofReal_mul]
        exact hray _ ⟨mul_nonneg (by linarith) hlr, mul_le_of_le_one_left hlr (by linarith)⟩ e
      · by_cases h4 : s ≤ 4 / 6
        · simp only [h1, h2, h3, h4, ↓reduceIte, hbp, he1, mul_zero, zero_add]
          rw [mul_left_comm, ← Complex.ofReal_mul, hshift1]
          exact hray _ ⟨mul_nonneg (by linarith) hlr,
            mul_le_of_le_one_left hlr (by linarith)⟩ (e + 11)
        · by_cases h5 : s ≤ 5 / 6
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, hRd, zero_div, sub_zero, one_mul,
              zero_mul, zero_sub, hshift1]
            exact hcirc _ (e + 11)
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, hbp, he1, mul_zero, add_zero]
            rw [mul_left_comm, ← Complex.ofReal_mul, hshift1]
            exact hray _ ⟨mul_nonneg (by linarith [hs.2]) hlr,
              mul_le_of_le_one_left hlr (by linarith)⟩ (e + 11)

private lemma base_crossings_iff (d : ℕ) (hd : d < 12) (v₀ u₀ : ℝ)
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (1 / 2 : ℝ) 1)
    (hcross : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
      ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 =
        1 - (lRd : ℂ) * Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) ↔
        v = v₀ ∧ u = u₀)
    (s t : ℝ) :
    (s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 ∧
      hLp 0 s = x12 ^ d * hLp 1 t) ↔
      (d = 0 ∧
        ((s = (1 + u₀) / 6 ∧ (t = v₀ / 6 ∨ t = (3 - v₀) / 6)) ∨
         (s = (4 + u₀) / 6 ∧ (t = (3 + v₀) / 6 ∨ t = (6 - v₀) / 6)))) ∨
      (d = 1 ∧ s = (5 - u₀) / 6 ∧ (t = v₀ / 6 ∨ t = (3 - v₀) / 6)) ∨
      (d = 11 ∧ s = (2 - u₀) / 6 ∧ (t = (3 + v₀) / 6 ∨ t = (6 - v₀) / 6)) := by
  have hcross1 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
      ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 =
        x12 * (1 - (lRd : ℂ) * Complex.exp (I * ((-(2 * pi * u) : ℝ) : ℂ))) ↔
        v = v₀ ∧ u = u₀ := by
    intro v hv u hu
    have hxi_ne : x12 ≠ 0 := fun h0 => by
      have := norm_xi12; rw [h0, norm_zero] at this; norm_num at this
    have hlhs : ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 =
        x12 * starRingEnd ℂ (((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, mul_add]
      rw [mul_left_comm x12, xi12_conj_sym.1, mul_left_comm x12, xi12_conj_sym.2]
    have hrhs : (1 : ℂ) - (lRd : ℂ) *
          Complex.exp (I * ((-(2 * pi * u) : ℝ) : ℂ)) =
        starRingEnd ℂ (1 - (lRd : ℂ) *
          Complex.exp (I * ((2 * pi * u : ℝ) : ℂ))) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I]; congr 3; push_cast; ring
    rw [hlhs, hrhs, mul_right_inj' hxi_ne, (starRingEnd ℂ).injective.eq_iff]
    exact hcross v hv u hu
  have hcross_flip : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1 =
        1 - (lRd : ℂ) * Complex.exp (I * ((-(2 * pi * u) : ℝ) : ℂ)) ↔
        v = v₀ ∧ u = 1 - u₀ := by
    intro v hv u hu
    have hper : Complex.exp (I * ((-(2 * pi * u) : ℝ) : ℂ)) =
        Complex.exp (I * ((2 * pi * (1 - u) : ℝ) : ℂ)) := by
      rw [show (2 * pi * (1 - u) : ℝ) = -(2 * pi * u) + 2 * pi by ring,
        exp_add_two_pi_I_phase]
    rw [hper, hcross v hv (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have hcross1_flip : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
      ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1 =
        x12 * (1 - (lRd : ℂ) * Complex.exp (I * ((2 * pi * u : ℝ) : ℂ))) ↔
        v = v₀ ∧ u = 1 - u₀ := by
    intro v hv u hu
    have hper : Complex.exp (I * ((2 * pi * u : ℝ) : ℂ)) =
        Complex.exp (I * ((-(2 * pi * (1 - u)) : ℝ) : ℂ)) := by
      rw [show -(2 * pi * (1 - u)) = 2 * pi * u - 2 * pi by ring,
        exp_sub_two_pi_I_phase]
    rw [hper, hcross1 v hv (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  constructor
  · rintro ⟨hs, ht, heq⟩
    have hr1 : hRd 1 = lRd / 2 := by unfold hRd; ring
    have ht_not_c1 : ¬(1 / 6 < t ∧ t ≤ 2 / 6) := by
      rintro ⟨h1, h2⟩
      have hdist : ‖x12 ^ d * hLp 1 t - x12 ^ d‖ = lRd / 2 := by
        rw [← mul_sub_one, norm_mul, norm_pow, norm_xi12, one_pow, one_mul]
        simp only [hLp, not_le.mpr h1, h2, ↓reduceIte, hr1, sub_sub_cancel_left,
          norm_neg, norm_mul, Complex.norm_real, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [Real.norm_of_nonneg (by linarith [loopRad_pos])]
      have hlb := homLoop0_zero_dist_cusps hs d
      rw [heq, hdist] at hlb; linarith [loopRad_pos]
    have ht_not_c4 : ¬(4 / 6 < t ∧ t ≤ 5 / 6) := by
      rintro ⟨h4, h5⟩
      have hdist : ‖x12 ^ d * hLp 1 t - x12 ^ (d + 1)‖ = lRd / 2 := by
        simp only [hLp, show ¬(t ≤ 1 / 6) by linarith, show ¬(t ≤ 2 / 6) by linarith,
          show ¬(t ≤ 3 / 6) by linarith, not_le.mpr h4, h5, ↓reduceIte, hr1]
        rw [← mul_assoc, ← pow_succ, ← mul_sub_one, norm_mul, norm_pow, norm_xi12, one_pow,
          one_mul, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [loopRad_pos]), mul_comm I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlb := homLoop0_zero_dist_cusps hs (d + 1)
      rw [heq, hdist] at hlb; linarith [loopRad_pos]
    rcases pert_endpoints_in_sector with ⟨hsec_p, hsec_q0, hsec_q1⟩
    have ht_cases :
        (∃ v ∈ Icc (0 : ℝ) 1,
          (t = v / 6 ∨ t = (3 - v) / 6) ∧
          hLp 1 t = ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE0 1) ∨
        (∃ v ∈ Icc (0 : ℝ) 1,
          (t = (3 + v) / 6 ∨ t = (6 - v) / 6) ∧
          hLp 1 t = ((1 - v : ℝ) : ℂ) * hBp 1 + (v : ℂ) * hE1 1) := by
      by_cases a1 : t ≤ 1 / 6
      · exact Or.inl ⟨6 * t, ⟨by linarith [ht.1], by linarith⟩, Or.inl (by ring),
          by simp only [hLp, a1, ↓reduceIte]⟩
      · by_cases a2 : t ≤ 2 / 6
        · exact absurd ⟨lt_of_not_ge a1, a2⟩ ht_not_c1
        · by_cases a3 : t ≤ 3 / 6
          · refine Or.inl ⟨3 - 6 * t, ⟨by linarith, by linarith⟩, Or.inr (by ring), ?_⟩
            simp only [hLp, a1, a2, a3, ↓reduceIte]; push_cast; ring
          · by_cases a4 : t ≤ 4 / 6
            · exact Or.inr ⟨6 * t - 3, ⟨by linarith, by linarith⟩, Or.inl (by ring),
                by simp only [hLp, a1, a2, a3, a4, ↓reduceIte]⟩
            · by_cases a5 : t ≤ 5 / 6
              · exact absurd ⟨lt_of_not_ge a4, a5⟩ ht_not_c4
              · refine Or.inr ⟨6 - 6 * t, ⟨by linarith [ht.2], by linarith⟩, Or.inr (by ring), ?_⟩
                simp only [hLp, a1, a2, a3, a4, a5, ↓reduceIte]; push_cast; ring
    have ht_sec : inSec0 (hLp 1 t) := by
      rcases ht_cases with ⟨v, hv, _, hv_eq⟩ | ⟨v, hv, _, hv_eq⟩
      · rw [hv_eq]; exact inOpenSector0_convex hsec_p hsec_q0 hv
      · rw [hv_eq]; exact inOpenSector0_convex hsec_p hsec_q1 hv
    have hnot_ray : ∀ (e : ℕ) (r : ℝ), 0 ≤ r → hLp 0 s ≠ x12 ^ e * (r : ℂ) := by
      intro e r hr hsr
      have hw : hLp 1 t = x12 ^ (e + (12 - d)) * (r : ℂ) := by
        have h1 : x12 ^ d * (x12 ^ (e + (12 - d)) * (r : ℂ)) = x12 ^ e * (r : ℂ) := by
          rw [← mul_assoc, ← pow_add, show d + (e + (12 - d)) = e + 12 by omega,
            pow_add, xi12_pow_twelve, mul_one]
        have hne : x12 ^ d ≠ 0 := pow_ne_zero d fun h0 => by
          have := norm_xi12; rw [h0, norm_zero] at this; norm_num at this
        exact mul_left_cancel₀ hne (by rw [← heq, hsr, h1])
      rw [hw] at ht_sec
      exact xi12_pow_not_inOpenSector0 _ r hr ht_sec
    have hlr : 0 ≤ 1 - lRd := by unfold lRd; norm_num
    have hs_circ : (s ∈ Ioo (1 / 6 : ℝ) (2 / 6)) ∨ (s ∈ Ioo (4 / 6 : ℝ) (5 / 6)) := by
      by_cases b1 : s ≤ 1 / 6
      · exfalso; refine hnot_ray 0 ((6 * s) * (1 - lRd)) (mul_nonneg (by linarith [hs.1]) hlr) ?_
        simp only [hLp, b1, hBp, hE0, hRd, ↓reduceIte]; simp
      · by_cases b2 : s < 2 / 6
        · exact Or.inl ⟨lt_of_not_ge b1, b2⟩
        · by_cases b3 : s ≤ 3 / 6
          · exfalso
            refine hnot_ray 0 ((3 - 6 * s) * (1 - lRd)) (mul_nonneg (by linarith) hlr) ?_
            by_cases be : s ≤ 2 / 6
            · have := le_antisymm be (le_of_not_gt b2); subst this
              simp only [hLp, b1, le_refl, ↓reduceIte, hRd, zero_div, sub_zero, one_mul,
                zero_mul, neg_zero, zero_add, show (6 : ℝ) * (2 / 6) - 1 = 1 by norm_num,
                mul_one, show I * ((2 * pi : ℝ) : ℂ) = 2 * pi * I by
                  push_cast; ring, Complex.exp_two_pi_mul_I, pow_zero]
              push_cast; ring
            · rw [hLp, if_neg b1, if_neg be, if_pos b3]
              simp only [hBp, hE0, hRd, zero_mul, mul_zero, neg_zero,
                Complex.ofReal_zero, Complex.exp_zero, mul_one]
              push_cast; ring
          · by_cases b4 : s ≤ 4 / 6
            · exfalso
              refine hnot_ray 1 ((6 * s - 3) * (1 - lRd)) (mul_nonneg (by linarith) hlr) ?_
              simp only [hLp, b1, show ¬(s ≤ 2 / 6) by linarith, b3, b4,
                hBp, hE1, hRd, ↓reduceIte]; simp; ring
            · by_cases b5 : s < 5 / 6
              · exact Or.inr ⟨lt_of_not_ge b4, b5⟩
              · exfalso
                refine hnot_ray 1 ((6 - 6 * s) * (1 - lRd))
                  (mul_nonneg (by linarith [hs.2]) hlr) ?_
                by_cases be : s ≤ 5 / 6
                · have := le_antisymm be (le_of_not_gt b5); subst this
                  simp only [hLp, b1, show ¬((5 : ℝ) / 6 ≤ 2 / 6) by norm_num,
                    show ¬((5 : ℝ) / 6 ≤ 3 / 6) by norm_num, b4, le_refl, ↓reduceIte,
                    hRd, zero_div, sub_zero, one_mul, zero_mul, zero_sub,
                    show (6 : ℝ) * (5 / 6) - 4 = 1 by norm_num, mul_one,
                    show I * ((-(2 * pi) : ℝ) : ℂ) = -(2 * pi * I) by
                      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, pow_one]
                  push_cast; ring
                · simp only [hLp, b1, show ¬(s ≤ 2 / 6) by linarith,
                    show ¬(s ≤ 3 / 6) by linarith, b4, be, hBp, hE1, hRd, ↓reduceIte]; simp; ring
    rcases hs_circ with hs1 | hs4
    · have hs_eq : hLp 0 s = 1 - (lRd : ℂ) *
          Complex.exp (I * ((2 * pi * (6 * s - 1) : ℝ) : ℂ)) := by
        simp only [hLp, hRd, not_le.mpr hs1.1, hs1.2.le, ↓reduceIte]; simp
      have hdist1 : ‖hLp 1 t - x12 ^ ((12 - d) % 12)‖ = lRd := by
        have hmul : x12 ^ d * x12 ^ ((12 - d) % 12) = 1 := by
          by_cases hd0 : d = 0
          · subst hd0; simp
          · rw [Nat.mod_eq_of_lt (show 12 - d < 12 by omega), ← pow_add,
              show d + (12 - d) = 12 by omega, xi12_pow_twelve]
        rw [show hLp 1 t - x12 ^ ((12 - d) % 12) =
            x12 ^ ((12 - d) % 12) * (x12 ^ d * hLp 1 t - 1) by
              rw [mul_sub, ← mul_assoc, mul_comm (x12 ^ ((12 - d) % 12)) (x12 ^ d),
                hmul, one_mul, mul_one],
          norm_mul, norm_pow, norm_xi12, one_pow, one_mul, ← heq, hs_eq,
          sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg loopRad_pos.le, mul_comm I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hd0 : d = 0
      · subst hd0; rw [pow_zero, one_mul] at heq
        rcases ht_cases with ⟨v, hv, htv, hteq⟩ | ⟨v, hv, _, hteq⟩
        · rw [hs_eq, hteq] at heq
          rcases (hcross v hv (6 * s - 1) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).mp
            heq.symm with ⟨rfl, hu⟩
          exact Or.inl ⟨rfl, Or.inl ⟨by linarith, htv⟩⟩
        · exfalso; have hf := (cross_far_from_other_cusp v hv).2
          simp only [Nat.mod_self, pow_zero, hteq] at hdist1; linarith
      · by_cases hd11 : d = 11
        · subst hd11
          rcases ht_cases with ⟨v, hv, _, hteq⟩ | ⟨v, hv, htv, hteq⟩
          · exfalso; have hf := (cross_far_from_other_cusp v hv).1
            simp only [show (12 - 11) % 12 = 1 by norm_num, pow_one, hteq] at hdist1; linarith
          · have heq' : hLp 1 t = x12 * hLp 0 s := by
              rw [heq, ← mul_assoc, ← pow_succ', xi12_pow_twelve, one_mul]
            rw [hs_eq, hteq] at heq'
            rcases (hcross1_flip v hv (6 * s - 1) ⟨by linarith [hs1.1], by linarith [hs1.2]⟩).mp
              heq' with ⟨rfl, hu⟩
            exact Or.inr (Or.inr ⟨rfl, by linarith, htv⟩)
        · exfalso
          have he : 2 ≤ (12 - d) % 12 ∧ (12 - d) % 12 ≤ 11 := by omega
          linarith [xi12_pow_dist_from_sector he ht_sec]
    · have hs_eq : hLp 0 s = x12 * (1 - (lRd : ℂ) *
          Complex.exp (I * ((-(2 * pi * (6 * s - 4)) : ℝ) : ℂ))) := by
        simp only [hLp, hRd, show ¬(s ≤ 1 / 6) by linarith [hs4.1],
          show ¬(s ≤ 2 / 6) by linarith [hs4.1], show ¬(s ≤ 3 / 6) by linarith [hs4.1],
          not_le.mpr hs4.1, hs4.2.le, ↓reduceIte]; simp
      have hdist_xi : ‖hLp 1 t - x12 ^ ((13 - d) % 12)‖ = lRd := by
        have hmul : x12 ^ d * x12 ^ ((13 - d) % 12) = x12 := by
          rw [← pow_add]
          have : (d + (13 - d) % 12) % 12 = 1 := by omega
          rw [← Nat.div_add_mod (d + (13 - d) % 12) 12, this, pow_add, pow_mul,
            xi12_pow_twelve, one_pow, one_mul, pow_one]
        have h1 : ‖x12 ^ d * (hLp 1 t - x12 ^ ((13 - d) % 12))‖ = lRd := by
          rw [mul_sub, hmul, ← heq, hs_eq, ← mul_sub_one, norm_mul, norm_xi12, one_mul,
            sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg loopRad_pos.le, mul_comm I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rwa [norm_mul, norm_pow, norm_xi12, one_pow, one_mul] at h1
      by_cases hd0 : d = 0
      · subst hd0; rw [pow_zero, one_mul] at heq
        rcases ht_cases with ⟨v, hv, _, hteq⟩ | ⟨v, hv, htv, hteq⟩
        · exfalso; have hf := (cross_far_from_other_cusp v hv).1
          simp only [show (13 - 0) % 12 = 1 by norm_num, pow_one, hteq] at hdist_xi; linarith
        · rw [hs_eq, hteq] at heq
          rcases (hcross1 v hv (6 * s - 4) ⟨by linarith [hs4.1], by linarith [hs4.2]⟩).mp
            heq.symm with ⟨rfl, hu⟩
          exact Or.inl ⟨rfl, Or.inr ⟨by linarith, htv⟩⟩
      · by_cases hd1 : d = 1
        · subst hd1; rw [pow_one] at heq
          rcases ht_cases with ⟨v, hv, htv, hteq⟩ | ⟨v, hv, _, hteq⟩
          · rw [hs_eq, hteq] at heq
            have hxi_ne : x12 ≠ 0 := fun h0 => by
              have := norm_xi12; rw [h0, norm_zero] at this; norm_num at this
            rcases (hcross_flip v hv (6 * s - 4) ⟨by linarith [hs4.1], by linarith [hs4.2]⟩).mp
              (mul_left_cancel₀ hxi_ne heq.symm) with ⟨rfl, hu⟩
            exact Or.inr (Or.inl ⟨rfl, by linarith, htv⟩)
          · exfalso; have hf := (cross_far_from_other_cusp v hv).2
            simp only [show (13 - 1) % 12 = 0 by norm_num, pow_zero, hteq] at hdist_xi; linarith
        · exfalso
          have he : 2 ≤ (13 - d) % 12 ∧ (13 - d) % 12 ≤ 11 := by omega
          linarith [xi12_pow_dist_from_sector he ht_sec]
  ·
    have hvI : v₀ ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.le, hv₀.2.le⟩
    have huI : u₀ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu₀.1], hu₀.2⟩
    have hu1 : 1 - u₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
    have heq0 := (hcross v₀ hvI u₀ huI).mpr ⟨rfl, rfl⟩
    have heq1 := (hcross1 v₀ hvI u₀ huI).mpr ⟨rfl, rfl⟩
    have heq0f := (hcross_flip v₀ hvI (1 - u₀) hu1).mpr ⟨rfl, by ring⟩
    have heq1f := (hcross1_flip v₀ hvI (1 - u₀) hu1).mpr ⟨rfl, by ring⟩
    have ht0 : ∀ t' : ℝ, (t' = v₀ / 6 ∨ t' = (3 - v₀) / 6) →
        t' ∈ Ico (0 : ℝ) 1 ∧
        hLp 1 t' = ((1 - v₀ : ℝ) : ℂ) * hBp 1 + (v₀ : ℂ) * hE0 1 := by
      rintro t' (rfl | rfl)
      · refine ⟨⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩, ?_⟩
        simp only [hLp, show v₀ / 6 ≤ 1 / 6 by linarith [hv₀.2],
          show (6 : ℝ) * (v₀ / 6) = v₀ by ring, ↓reduceIte]
      · refine ⟨⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩, ?_⟩
        simp only [hLp, show ¬((3 - v₀) / 6 ≤ 1 / 6) by linarith [hv₀.2],
          show ¬((3 - v₀) / 6 ≤ 2 / 6) by linarith [hv₀.2],
          show (3 - v₀) / 6 ≤ 3 / 6 by linarith [hv₀.1], ↓reduceIte,
          show (6 : ℝ) * ((3 - v₀) / 6) - 2 = 1 - v₀ by ring]
        push_cast; ring
    have ht1 : ∀ t' : ℝ, (t' = (3 + v₀) / 6 ∨ t' = (6 - v₀) / 6) →
        t' ∈ Ico (0 : ℝ) 1 ∧
        hLp 1 t' = ((1 - v₀ : ℝ) : ℂ) * hBp 1 + (v₀ : ℂ) * hE1 1 := by
      rintro t' (rfl | rfl)
      · refine ⟨⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩, ?_⟩
        simp only [hLp, show ¬((3 + v₀) / 6 ≤ 1 / 6) by linarith [hv₀.1],
          show ¬((3 + v₀) / 6 ≤ 2 / 6) by linarith [hv₀.1],
          show ¬((3 + v₀) / 6 ≤ 3 / 6) by linarith [hv₀.1],
          show (3 + v₀) / 6 ≤ 4 / 6 by linarith [hv₀.2],
          show (6 : ℝ) * ((3 + v₀) / 6) - 3 = v₀ by ring, ↓reduceIte]
      · refine ⟨⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩, ?_⟩
        simp only [hLp, show ¬((6 - v₀) / 6 ≤ 1 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 2 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 3 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 4 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 5 / 6) by linarith [hv₀.2], ↓reduceIte,
          show (6 : ℝ) * ((6 - v₀) / 6) - 5 = 1 - v₀ by ring]
        push_cast; ring
    rintro (⟨rfl, ⟨rfl, htv⟩ | ⟨rfl, htv⟩⟩ | ⟨rfl, rfl, htv⟩ | ⟨rfl, rfl, htv⟩)
    · refine ⟨⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩, (ht0 t htv).1, ?_⟩
      rw [pow_zero, one_mul, (ht0 t htv).2, heq0]
      simp only [hLp, hRd, show ¬((1 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
        show (1 + u₀) / 6 ≤ 2 / 6 by linarith [hu₀.2],
        show (6 : ℝ) * ((1 + u₀) / 6) - 1 = u₀ by ring, ↓reduceIte]; simp
    · refine ⟨⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩, (ht1 t htv).1, ?_⟩
      rw [pow_zero, one_mul, (ht1 t htv).2, heq1]
      simp only [hLp, hRd, show ¬((4 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 2 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 3 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 4 / 6) by linarith [hu₀.1],
        show (4 + u₀) / 6 ≤ 5 / 6 by linarith [hu₀.2],
        show (6 : ℝ) * ((4 + u₀) / 6) - 4 = u₀ by ring, ↓reduceIte]; simp
    · refine ⟨⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩, (ht0 t htv).1, ?_⟩
      rw [pow_one, (ht0 t htv).2, heq0f]
      simp only [hLp, hRd, show ¬((5 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 2 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 3 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 4 / 6) by linarith [hu₀.2],
        show (5 - u₀) / 6 ≤ 5 / 6 by linarith [hu₀.1],
        show (6 : ℝ) * ((5 - u₀) / 6) - 4 = 1 - u₀ by ring, ↓reduceIte]; simp
    · refine ⟨⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩, (ht1 t htv).1, ?_⟩
      have hmul : x12 ^ 11 * x12 = 1 := by rw [← pow_succ, xi12_pow_twelve]
      rw [(ht1 t htv).2, heq1f, ← mul_assoc, hmul, one_mul]
      simp only [hLp, hRd, show ¬((2 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
        show (2 - u₀) / 6 ≤ 2 / 6 by linarith [hu₀.1],
        show (6 : ℝ) * ((2 - u₀) / 6) - 1 = 1 - u₀ by ring, ↓reduceIte]; simp

private lemma fiber_crossing_disjoint {b lq : ℂ} (hb : ‖b‖ < bR0)
    (hc : lRd / 4 ≤ ‖Complex.exp lq‖) (S : ℕ) {η : ℝ} (hη0 : 0 < η)
    (θ ψ : ℝ) :
    cFib b lq S 0 θ ≠ cFib b lq S η ψ := by
  intro heq
  have hx := congrArg Prod.fst heq
  set q := Complex.exp (cFlq b lq S)
  set r0 := cRt b q 0
  set r1 := cRt b q 1
  have hr01_ne : (r0 - r1) / 2 ≠ 0 := by
    refine div_ne_zero ?_ two_ne_zero
    have hz_ne : zt3 ≠ 0 := fun h0 => by
      have := zeta3_cubed; rw [h0] at this; norm_num at this
    have hinv1 : (zt3 * q)⁻¹ = zt3 ^ 2 * q⁻¹ := by
      rw [mul_inv, show zt3⁻¹ = zt3 ^ 2 from
        mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, ← pow_succ', zeta3_cubed])]
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hqi2 : q * (q⁻¹) ^ 2 = q⁻¹ := by rw [sq, ← mul_assoc, hqq, one_mul]
    have hsub : r0 - r1 = q * ((1 - zt3) * (1 - (b / q ^ 2) * zt3 ^ 2)) := by
      simp only [r0, r1, cRt, pow_zero, one_mul, pow_one, div_eq_mul_inv, hinv1]
      have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
      field_simp [hq_ne]
      ring_nf; rw [zeta3_cubed]; ring
    rw [hsub]
    refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (fun h0 => ?_) (fun h0 => ?_))
    · have := congrArg Complex.im (sub_eq_zero.mp h0); rw [zeta3_val] at this; simp at this
      linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
    · have hn : ‖(b / q ^ 2) * zt3 ^ 2‖ ≤ 1 / 10 := by
        rw [norm_mul, norm_pow, show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow],
          one_pow, mul_one]; exact cardano_b_div_q_sq_small hb hc S
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; norm_num at hn
  simp only [cFib, Complex.ofReal_zero, mul_zero, sub_zero] at hx
  have hcos : Complex.cos (θ : ℂ) = Complex.cos ((ψ : ℂ) - I * (η : ℂ)) :=
    mul_left_cancel₀ hr01_ne (add_left_cancel hx)
  have hexp : Complex.cos ((ψ : ℂ) - I * (η : ℂ)) =
      ((Real.cos ψ * Real.cosh η : ℝ) : ℂ) + I * ((Real.sin ψ * Real.sinh η : ℝ) : ℂ) := by
    rw [Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show I * (η : ℂ) = (η : ℂ) * I by ring,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  rw [← Complex.ofReal_cos, hexp] at hcos
  have him := congrArg Complex.im hcos
  simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_mul, zero_add] at him
  have hsh_pos : 0 < Real.sinh η := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -η < η by linarith)]
  have hsin0 : Real.sin ψ = 0 := (mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hsh_pos)
  have hacos : |Real.cos ψ| = 1 := by
    have hcs : Real.cos ψ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, hsin0]
    rcases sq_eq_one_iff.mp hcs with hc | hc <;> simp [hc]
  have hre := congrArg (fun z => |z.re|) hcos
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, hacos, one_mul,
    abs_of_pos (Real.cosh_pos η)] at hre
  have hch_gt : 1 < Real.cosh η := by
    rw [Real.cosh_eq]
    have hp : Real.exp η * Real.exp (-η) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : 0 < (Real.exp η - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hη0))
    nlinarith [Real.exp_pos η]
  linarith [Real.abs_cos_le_one θ]

private noncomputable def fXPt (S₁ S₂ : ℕ) : ℝ × ℝ :=
  if (S₂ + 3 - S₁) % 3 = 1 then (pi, 0) else (0, pi)

private lemma fiber_crossing_transverse {b t lq : ℂ} (hb : ‖b‖ < bR0)
    (hlq : Complex.exp lq = 1 - t ^ 12) (hc : lRd / 4 ≤ ‖1 - t ^ 12‖)
    {S₁ S₂ : ℕ} (hS₁ : S₁ ≤ 2) (hS₂ : S₂ ≤ 2) (hne : S₁ ≠ S₂) :
    (∀ θ ∈ Ico (0 : ℝ) (2 * pi), ∀ ψ ∈ Ico (0 : ℝ) (2 * pi),
      cFib b lq S₁ 0 θ = cFib b lq S₂ 0 ψ ↔
        (θ, ψ) = fXPt S₁ S₂) ∧
    (let pt := fXPt S₁ S₂
     let w₁ := fiberFormCoeff (k3S b) t (cFib b lq S₁ 0 pt.1)
       (deriv (cFib b lq S₁ 0) pt.1)
     let w₂ := fiberFormCoeff (k3S b) t (cFib b lq S₂ 0 pt.2)
       (deriv (cFib b lq S₂ 0) pt.2)
     if S₁ < S₂ then (starRingEnd ℂ w₁ * w₂).im < 0 else 0 < (starRingEnd ℂ w₁ * w₂).im) := by
  have hcn : lRd / 4 ≤ ‖Complex.exp lq‖ := by rwa [hlq]
  have hroot_shift : ∀ S : ℕ,
      Complex.exp (cFlq b lq S) = zt3 ^ S * Complex.exp (cFlq b lq 0) := by
    intro S; simp only [cFlq, Complex.exp_add]
    rw [show I * ((2 * pi * ((0 : ℕ) : ℝ) / 3 : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, mul_one, mul_comm]
    congr 1
    rw [zt3, x12, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hroot_rot : ∀ S j : ℕ,
      cRt b (Complex.exp (cFlq b lq S)) j =
        cRt b (Complex.exp (cFlq b lq 0)) ((S + j) % 3) := by
    intro S j; simp only [cRt, hroot_shift S, ← mul_assoc, ← pow_add, add_comm j S]
    have hzmod : ∀ n : ℕ, zt3 ^ n = zt3 ^ (n % 3) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 3]
      rw [pow_add, pow_mul, zeta3_cubed, one_pow, one_mul]
    rw [hzmod (S + j), hzmod ((S + j) % 3), Nat.mod_mod]
  have hnoncol : ∀ S : ℕ,
      let q := Complex.exp (cFlq b lq S)
      (starRingEnd ℂ (cRt b q 0 - cRt b q 1) *
        (cRt b q 2 - cRt b q 1)).im ≠ 0 := by
    intro S q
    have hz_ne : zt3 ≠ 0 := fun h0 => by
      have := zeta3_cubed; rw [h0] at this; norm_num at this
    have hinv1 : (zt3 * q)⁻¹ = zt3 ^ 2 * q⁻¹ := by
      rw [mul_inv, show zt3⁻¹ = zt3 ^ 2 from
        mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, ← pow_succ', zeta3_cubed])]
    have hinv2 : (zt3 ^ 2 * q)⁻¹ = zt3 * q⁻¹ := by
      rw [mul_inv, show (zt3 ^ 2)⁻¹ = zt3 from
        mul_left_cancel₀ (pow_ne_zero 2 hz_ne)
          (by rw [mul_inv_cancel₀ (pow_ne_zero 2 hz_ne), ← pow_succ, zeta3_cubed])]
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hqi2 : q * (q⁻¹) ^ 2 = q⁻¹ := by rw [sq, ← mul_assoc, hqq, one_mul]
    set εq := b / q ^ 2
    have hε : ‖εq‖ ≤ 1 / 10 := cardano_b_div_q_sq_small hb hcn S
    have hd1 : cRt b q 0 - cRt b q 1 =
        q * ((1 - zt3) + εq * (1 - zt3 ^ 2)) := by
      simp only [cRt, εq, pow_zero, one_mul, pow_one, div_eq_mul_inv, hinv1]
      have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
      field_simp [hq_ne]; ring
    have hd2 : cRt b q 2 - cRt b q 1 =
        q * ((zt3 ^ 2 - zt3) + εq * (zt3 - zt3 ^ 2)) := by
      simp only [cRt, εq, pow_one, div_eq_mul_inv, hinv1, hinv2]
      have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
      field_simp [hq_ne]; ring
    rw [hd1, hd2, map_mul,
      show starRingEnd ℂ q * starRingEnd ℂ ((1 - zt3) + εq * (1 - zt3 ^ 2)) *
          (q * ((zt3 ^ 2 - zt3) + εq * (zt3 - zt3 ^ 2))) =
        ((Complex.normSq q : ℝ) : ℂ) *
          (starRingEnd ℂ ((1 - zt3) + εq * (1 - zt3 ^ 2)) *
            ((zt3 ^ 2 - zt3) + εq * (zt3 - zt3 ^ 2))) by
        rw [← Complex.mul_conj]; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    refine mul_ne_zero (ne_of_gt (Complex.normSq_pos.mpr (Complex.exp_ne_zero _))) ?_
    set u0 : ℂ := 1 - zt3
    set v0 : ℂ := zt3 ^ 2 - zt3
    set du : ℂ := εq * (1 - zt3 ^ 2)
    set dv : ℂ := εq * (zt3 - zt3 ^ 2)
    have hmain : (starRingEnd ℂ u0 * v0).im = -((3 / 2 : ℝ) * sqrt 3) := by
      have hs3 : (sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      have hI3 : I ^ 3 = -I := by
        rw [show 3 = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
      have hev : starRingEnd ℂ u0 * v0 = ((3 / 2 : ℝ) : ℂ) -
          ((3 / 2 * sqrt 3 : ℝ) : ℂ) * I := by
        simp only [u0, v0, zeta3_val, map_sub, map_one, map_add, map_neg, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        have h3 : ((sqrt 3 : ℂ)) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have h3c : ((sqrt 3 : ℂ)) ^ 3 = 3 * (sqrt 3 : ℂ) := by
          rw [show 3 = 2 + 1 by rfl, pow_add, pow_one, h3]
        push_cast; ring_nf; rw [Complex.I_sq, hI3, h3, h3c]; ring
      rw [hev]; simp
    have hzn : ‖zt3‖ = 1 := by rw [zt3, norm_pow, norm_xi12, one_pow]
    have hu0_n : ‖u0‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [norm_one, hzn]; norm_num)
    have hv0_n : ‖v0‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [norm_pow, hzn]; norm_num)
    have hdu_n : ‖du‖ ≤ 1 / 5 := by
      dsimp [du]; rw [norm_mul]
      have : ‖(1 : ℂ) - zt3 ^ 2‖ ≤ 2 := le_trans (norm_sub_le _ _) (by
        rw [norm_one, norm_pow, hzn]; norm_num)
      nlinarith [norm_nonneg εq, norm_nonneg ((1 : ℂ) - zt3 ^ 2)]
    have hdv_n : ‖dv‖ ≤ 1 / 5 := by
      dsimp [dv]; rw [norm_mul]
      have : ‖zt3 - zt3 ^ 2‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [norm_pow, hzn]; norm_num)
      nlinarith [norm_nonneg εq, norm_nonneg (zt3 - zt3 ^ 2)]
    have hrem : ‖starRingEnd ℂ (u0 + du) * (v0 + dv) - starRingEnd ℂ u0 * v0‖ ≤ 1 := by
      rw [show starRingEnd ℂ (u0 + du) * (v0 + dv) - starRingEnd ℂ u0 * v0 =
          starRingEnd ℂ u0 * dv + starRingEnd ℂ du * v0 + starRingEnd ℂ du * dv by
        rw [map_add]; ring]
      have t1 := norm_add_le (starRingEnd ℂ u0 * dv + starRingEnd ℂ du * v0) (starRingEnd ℂ du * dv)
      have t2 := norm_add_le (starRingEnd ℂ u0 * dv) (starRingEnd ℂ du * v0)
      simp only [norm_mul, RingHomIsometric.norm_map] at t1 t2
      nlinarith [norm_nonneg u0, norm_nonneg v0, norm_nonneg du, norm_nonneg dv]
    have him_d := le_trans (Complex.abs_im_le_norm _) hrem
    rw [Complex.sub_im, hmain] at him_d
    have hs3_gt : (1 : ℝ) < sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hneg : (starRingEnd ℂ (u0 + du) * (v0 + dv)).im < 0 := by
      linarith [(abs_le.mp him_d).2]
    exact ne_of_lt hneg
  have hlin_ind : ∀ {u v : ℂ} {a c : ℝ}, (starRingEnd ℂ u * v).im ≠ 0 →
      (a : ℂ) * u = (c : ℂ) * v → a = 0 ∧ c = 0 := by
    intro u v a c hni heq
    have hc0 : c = 0 := by
      have h := congrArg (fun z => (starRingEnd ℂ u * z).im) heq
      have hl : (starRingEnd ℂ u * ((a : ℂ) * u)).im = 0 := by
        rw [← mul_assoc, mul_comm (starRingEnd ℂ u), mul_assoc, mul_comm _ u,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
      have hr : (starRingEnd ℂ u * ((c : ℂ) * v)).im = c * (starRingEnd ℂ u * v).im := by
        rw [mul_left_comm, Complex.im_ofReal_mul]
      rw [hl, hr] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hni
    subst hc0; simp only [Complex.ofReal_zero, zero_mul] at heq
    have hu_ne : u ≠ 0 := fun h0 => hni (by simp [h0])
    exact ⟨by exact_mod_cast (mul_eq_zero.mp heq).resolve_right hu_ne, rfl⟩
  have hcos_Ico : ∀ α ∈ Ico (0 : ℝ) (2 * pi),
      (Real.cos α = 1 ↔ α = 0) ∧ (Real.cos α = -1 ↔ α = pi) := by
    intro α hα; refine ⟨⟨fun hc => ?_, fun h => by simp [h]⟩, ⟨fun hc => ?_, fun h => by simp [h]⟩⟩
    · by_contra hne
      have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hne)
      by_cases hle : α ≤ pi
      · linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos, Real.cos_zero]
      · have h2 : 2 * pi - α ∈ Ioo (0 : ℝ) pi := ⟨by linarith [hα.2], by linarith⟩
        have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h2.1.le, h2.2.le⟩ h2.1
        rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt; linarith
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [Real.strictAntiOn_cos ⟨hα.1, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt, Real.cos_pi]
      · have h2 : 2 * pi - α ∈ Ico (0 : ℝ) pi := ⟨by linarith [hα.2], by linarith⟩
        have h1 := Real.strictAntiOn_cos ⟨h2.1, h2.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h2.2
        rw [Real.cos_two_pi_sub, Real.cos_pi] at h1; linarith
  refine ⟨?_, ?_⟩
  · intro θ hθ ψ hψ
    unfold fXPt
    by_cases hmod : (S₂ + 3 - S₁) % 3 = 1
    · simp only [hmod, ↓reduceIte, Prod.mk.injEq]
      have hr_eq0 : cRt b (Complex.exp (cFlq b lq S₂)) 0 =
          cRt b (Complex.exp (cFlq b lq S₁)) 1 := by
        rw [hroot_rot S₁, hroot_rot S₂]; congr 1; omega
      have hr_eq1 : cRt b (Complex.exp (cFlq b lq S₂)) 1 =
          cRt b (Complex.exp (cFlq b lq S₁)) 2 := by
        rw [hroot_rot S₁, hroot_rot S₂]; congr 1; omega
      constructor
      · intro heq
        have hx := congrArg Prod.fst heq
        simp only [cFib, Complex.ofReal_zero, mul_zero, sub_zero,
          hr_eq0, hr_eq1] at hx
        set q := Complex.exp (cFlq b lq S₁)
        have hlin : (((1 + Real.cos θ) / 2 : ℝ) : ℂ) * (cRt b q 0 - cRt b q 1) =
            (((1 - Real.cos ψ) / 2 : ℝ) : ℂ) * (cRt b q 2 - cRt b q 1) := by
          dsimp [q]; push_cast; linear_combination hx
        rcases hlin_ind (hnoncol S₁) hlin with ⟨h1, h2⟩
        exact ⟨(hcos_Ico θ hθ).2.mp (by linarith), (hcos_Ico ψ hψ).1.mp (by linarith)⟩
      · rintro ⟨rfl, rfl⟩
        simp [cFib, hr_eq0, hr_eq1, Complex.cos_pi, Complex.sin_pi]; ring
    · have hmod2 : (S₂ + 3 - S₁) % 3 = 2 := by omega
      simp only [hmod, ↓reduceIte, Prod.mk.injEq]
      have hr_eq0 : cRt b (Complex.exp (cFlq b lq S₁)) 0 =
          cRt b (Complex.exp (cFlq b lq S₂)) 1 := by
        rw [hroot_rot S₁, hroot_rot S₂]; congr 1; omega
      have hr_eq1 : cRt b (Complex.exp (cFlq b lq S₁)) 1 =
          cRt b (Complex.exp (cFlq b lq S₂)) 2 := by
        rw [hroot_rot S₁, hroot_rot S₂]; congr 1; omega
      constructor
      · intro heq
        have hx := congrArg Prod.fst heq
        simp only [cFib, Complex.ofReal_zero, mul_zero, sub_zero,
          hr_eq0, hr_eq1] at hx
        set q := Complex.exp (cFlq b lq S₂)
        have hlin : (((1 + Real.cos ψ) / 2 : ℝ) : ℂ) * (cRt b q 0 - cRt b q 1) =
            (((1 - Real.cos θ) / 2 : ℝ) : ℂ) * (cRt b q 2 - cRt b q 1) := by
          dsimp [q]; push_cast; linear_combination -hx
        rcases hlin_ind (hnoncol S₂) hlin with ⟨h1, h2⟩
        exact ⟨(hcos_Ico θ hθ).1.mp (by linarith), (hcos_Ico ψ hψ).2.mp (by linarith)⟩
      · rintro ⟨rfl, rfl⟩
        simp [cFib, hr_eq0, hr_eq1, Complex.cos_pi, Complex.sin_pi]; ring
  ·
    intro pt w₁ w₂
    have hw1 : w₁ = (I / 2) / cSqr b lq S₁ (pt.1 : ℂ) := by
      simpa [w₁] using cardanoFiber_formCoeff hb hlq hc S₁
        (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) pt.1
    have hw2 : w₂ = (I / 2) / cSqr b lq S₂ (pt.2 : ℂ) := by
      simpa [w₂] using cardanoFiber_formCoeff hb hlq hc S₂
        (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) pt.2
    have hsign_of_arg : ∀ (S a : ℕ) (α : ℝ),
        let r := cRat b (Complex.exp (cFlq b lq S)) (α : ℂ)
        let _ := a
        Complex.arg (r ^ (-(1 : ℂ) / 2)) = -(Complex.arg r / 2) ∧
        |Complex.arg r| ≤ pi / 4 := by
      intro S _ α r _
      set q := Complex.exp (cFlq b lq S)
      have hcos_val : (α = 0 ∨ α = pi) → True := fun _ => trivial
      have _ := hcos_val
      have hre : (1 : ℝ) / 2 ≤ r.re := by
        simpa [r] using cardanoRatio_re_pos hb hcn S (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) α
      have hr_ne : r ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; norm_num at hre
      have ha_in : Complex.arg r ∈ Ioo (-(pi / 2)) (pi / 2) :=
        ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith)),
         Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))⟩
      have him_bd : |r.im| ≤ (9 : ℝ) / 10 := by
        dsimp only [r]; rw [cardanoRatio_eq (Complex.exp_ne_zero _)]
        have ha0_im : |(a0A (α : ℂ)).im| ≤ (6 : ℝ) / 10 := by
          simp only [a0A, ← Complex.ofReal_cos, div_eq_mul_inv, ← Complex.ofReal_inv,
            Complex.sub_im, Complex.one_im, zero_sub, abs_neg, Complex.mul_im, Complex.I_re,
              Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul]
          rw [mul_zero, zero_add, abs_mul, zero_add]
          have hs3 : (5 : ℝ) / 3 ≤ sqrt 3 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hinv : |(sqrt 3)⁻¹| ≤ (3 : ℝ) / 5 := by
            rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by norm_num)]
            exact le_trans (by norm_num) hs3
          exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one α)) (by
            linarith [hinv])
        have herr : ‖(b / q ^ 2) * (zt3 ^ 2 *
            (1 + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)))‖ ≤ (3 : ℝ) / 10 := by
          rw [norm_mul, norm_mul, norm_pow,
            show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow], one_pow, one_mul]
          have h1 := cardano_b_div_q_sq_small hb hcn S
          have hs3 : (1 : ℝ) ≤ sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have h2 : ‖(1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)‖ ≤ 2 := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_one, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg 3), ← Complex.ofReal_cos, Complex.norm_real,
              Real.norm_eq_abs]
            have : (1 / sqrt 3) * |Real.cos α| ≤ 1 :=
              mul_le_one₀ (div_le_one_of_le₀ hs3 (Real.sqrt_nonneg 3))
                (abs_nonneg _) (Real.abs_cos_le_one α)
            linarith
          nlinarith [norm_nonneg (b / q ^ 2),
            norm_nonneg ((1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ))]
        have h2 := le_trans (Complex.abs_im_le_norm _) herr
        rw [Complex.add_im]
        exact le_trans (abs_add_le _ _) (by linarith)
      have hre7 : (7 : ℝ) / 10 ≤ r.re := by
        dsimp only [r]; rw [cardanoRatio_eq (Complex.exp_ne_zero _)]
        have ha0_r : (a0A (α : ℂ)).re = 1 := by
          simp [a0A, ← Complex.ofReal_cos, div_eq_mul_inv, ← Complex.ofReal_inv]
        have herr : ‖(b / q ^ 2) * (zt3 ^ 2 *
            (1 + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)))‖ ≤ (3 : ℝ) / 10 := by
          rw [norm_mul, norm_mul, norm_pow,
            show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow], one_pow, one_mul]
          have h1 := cardano_b_div_q_sq_small hb hcn S
          have hs3 : (1 : ℝ) ≤ sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have h2 : ‖(1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)‖ ≤ 2 := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_one, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg 3), ← Complex.ofReal_cos, Complex.norm_real,
              Real.norm_eq_abs]
            have : (1 / sqrt 3) * |Real.cos α| ≤ 1 :=
              mul_le_one₀ (div_le_one_of_le₀ hs3 (Real.sqrt_nonneg 3))
                (abs_nonneg _) (Real.abs_cos_le_one α)
            linarith
          nlinarith [norm_nonneg (b / q ^ 2),
            norm_nonneg ((1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ))]
        have h2 := le_trans (Complex.abs_re_le_norm _) herr
        rw [Complex.add_re, ha0_r]; linarith [(abs_le.mp h2).1]
      refine ⟨?_, ?_⟩
      · rw [Complex.cpow_def_of_ne_zero hr_ne,
          show Complex.log r * (-(1 : ℂ) / 2) =
            ((-(Real.log ‖r‖ / 2) : ℝ) : ℂ) + ((-(Complex.arg r / 2) : ℝ) : ℂ) * I by
            rw [← Complex.re_add_im (Complex.log r), Complex.log_re, Complex.log_im]
            push_cast; ring,
          Complex.exp_add, ← Complex.ofReal_exp,
          Complex.arg_real_mul _ (Real.exp_pos _),
          ← Complex.log_im, Complex.log_exp
            (by simp [Complex.mul_im]; linarith [ha_in.1, ha_in.2, Real.pi_pos])
            (by simp [Complex.mul_im]; linarith [ha_in.1, ha_in.2, Real.pi_pos])]
        simp [Complex.mul_im]
      ·
        have hb100 : ‖b / q ^ 2‖ ≤ (1 : ℝ) / 20 := by
          have hq3 : lRd / 8 ≤ ‖q‖ ^ 3 := by
            rcases cardanoU_near_one (c := -Complex.exp lq) hb (by rwa [norm_neg]) with
              ⟨_, hu_re, _, hu_ne, _, _⟩
            have hq3e : q ^ 3 = Complex.exp lq * cU b (-Complex.exp lq) := by
              simp only [q, cFlq, ← Complex.exp_nat_mul]
              rw [show (3 : ℕ) * ((lq + Complex.log (cU b (-Complex.exp lq))) / 3 +
                    I * ((2 * pi * (S : ℝ) / 3 : ℝ) : ℂ)) =
                  lq + Complex.log (cU b (-Complex.exp lq)) +
                    (S : ℂ) * (2 * pi * I) by push_cast; ring,
                Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
                Complex.exp_two_pi_mul_I, one_pow, mul_one, Complex.exp_log hu_ne]
            have hun : (1 : ℝ) / 2 ≤ ‖cU b (-Complex.exp lq)‖ :=
              le_trans (by linarith [hu_re] : (1 : ℝ) / 2 ≤ (cU b (-Complex.exp lq)).re)
                (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
            rw [← norm_pow, hq3e, norm_mul]
            nlinarith [loopRad_pos, hcn, hun]
          rw [norm_div, norm_pow,
            div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)))]
          refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
          have h1 : ‖b‖ ^ 3 ≤ bR0 ^ 3 := pow_le_pow_left₀ (norm_nonneg b) hb.le 3
          have h2 : (lRd / 8) ^ 2 ≤ (‖q‖ ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by linarith [loopRad_pos]) hq3 2
          have h3 : bR0 ^ 3 ≤ ((1 : ℝ) / 20) ^ 3 * (lRd / 8) ^ 2 := by
            unfold bR0 lRd; norm_num
          calc ‖b‖ ^ 3 ≤ ((1 : ℝ) / 20) ^ 3 * (‖q‖ ^ 3) ^ 2 :=
                le_trans (le_trans h1 h3) (mul_le_mul_of_nonneg_left h2 (by norm_num))
            _ = ((1 : ℝ) / 20 * ‖q‖ ^ 2) ^ 3 := by ring
        have him7 : |r.im| ≤ (7 : ℝ) / 10 := by
          dsimp only [r]; rw [cardanoRatio_eq (Complex.exp_ne_zero _), Complex.add_im]
          have ha0_im : |(a0A (α : ℂ)).im| ≤ (6 : ℝ) / 10 := by
            simp only [a0A, ← Complex.ofReal_cos, div_eq_mul_inv, ← Complex.ofReal_inv,
              Complex.sub_im, Complex.one_im, zero_sub, abs_neg, Complex.mul_im, Complex.I_re,
                Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul]
            rw [mul_zero, zero_add, abs_mul, zero_add]
            have hs3 : (5 : ℝ) / 3 ≤ sqrt 3 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hinv : |(sqrt 3)⁻¹| ≤ (3 : ℝ) / 5 := by
              rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by norm_num)]
              exact le_trans (by norm_num) hs3
            exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one α)) (by
              linarith [hinv])
          have he2 : ‖(b / q ^ 2) * (zt3 ^ 2 *
              (1 + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)))‖ ≤ (1 : ℝ) / 10 := by
            rw [norm_mul, norm_mul, norm_pow,
              show ‖zt3‖ = 1 by rw [zt3, norm_pow, norm_xi12, one_pow], one_pow, one_mul]
            have hs3 : (1 : ℝ) ≤ sqrt 3 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
            have h2 : ‖(1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ)‖ ≤ 2 := by
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_one, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg 3), ← Complex.ofReal_cos, Complex.norm_real,
                Real.norm_eq_abs]
              have : (1 / sqrt 3) * |Real.cos α| ≤ 1 :=
                mul_le_one₀ (div_le_one_of_le₀ hs3 (Real.sqrt_nonneg 3))
                  (abs_nonneg _) (Real.abs_cos_le_one α)
              linarith
            nlinarith [hb100, norm_nonneg (b / q ^ 2),
              norm_nonneg ((1 : ℂ) + (I / (sqrt 3 : ℂ)) * Complex.cos (α : ℂ))]
          exact le_trans (abs_add_le _ _) (by linarith [le_trans (Complex.abs_im_le_norm _) he2])
        have htan : |Real.tan (Complex.arg r)| ≤ Real.tan (pi / 4) := by
          have hrp : 0 < r.re := by linarith [hre7]
          rw [Complex.tan_arg, Real.tan_pi_div_four, abs_div, abs_of_pos hrp, div_le_one hrp]
          linarith [him7, hre7]
        rw [abs_le] at htan ⊢
        have hp4 : pi / 4 ∈ Ioo (-(pi / 2)) (pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hnp4 : -(pi / 4) ∈ Ioo (-(pi / 2)) (pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        refine ⟨?_, ?_⟩
        · by_contra h
          have ht := Real.strictMonoOn_tan ha_in hnp4 (lt_of_not_ge h)
          rw [Real.tan_neg] at ht; linarith [htan.1]
        · by_contra h
          linarith [Real.strictMonoOn_tan hp4 ha_in (lt_of_not_ge h), htan.2]
    have hw1_ne : w₁ ≠ 0 := by
      rw [hw1]; refine div_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero) ?_
      simp only [cSqr]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) ?_)
        (Complex.exp_ne_zero _)) fun h0 => ?_
      · exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
      · intro h0; have := zeta3_cubed; rw [h0] at this; norm_num at this
      · have hre := cardanoRatio_re_pos hb hcn S₁ (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) pt.1
        simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hre
        rw [Complex.cpow_def_of_ne_zero (fun h => by
          rw [h, Complex.zero_re] at hre; linarith)] at h0
        exact Complex.exp_ne_zero _ h0
    have hprod_im : ∀ {z₁ z₂ : ℂ}, z₁ ≠ 0 →
        (starRingEnd ℂ z₁ * z₂).im = Complex.normSq z₁ * (z₂ / z₁).im := fun {z₁ z₂} hz => by
      have : starRingEnd ℂ z₁ * z₂ = ((Complex.normSq z₁ : ℝ) : ℂ) * (z₂ / z₁) := by
        rw [div_eq_mul_inv, ← Complex.mul_conj,
          show (z₁ * starRingEnd ℂ z₁) * (z₂ * z₁⁻¹) =
            starRingEnd ℂ z₁ * z₂ * (z₁ * z₁⁻¹) by ring,
          mul_inv_cancel₀ hz, mul_one]
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    set r₁ := cRat b (Complex.exp (cFlq b lq S₁)) (pt.1 : ℂ)
    set r₂ := cRat b (Complex.exp (cFlq b lq S₂)) (pt.2 : ℂ)
    have hratio : w₂ / w₁ =
        Complex.exp (I * ((-(((S₂ : ℝ) - (S₁ : ℝ)) * (pi / 3)) : ℝ) : ℂ)) *
          (r₁ ^ ((1 : ℂ) / 2) * r₂ ^ (-(1 : ℂ) / 2)) := by
      have hc0 : (sqrt (3 / 2) : ℂ) * I * zt3 ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) fun h0 => by
          have := zeta3_cubed; rw [h0] at this; norm_num at this
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 / 2 by norm_num))
      have hI2 : (I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
      rw [hw1, hw2]; simp only [cSqr]
      have hex : Complex.exp (cFlq b lq S₁ / 2) /
          Complex.exp (cFlq b lq S₂ / 2) =
          Complex.exp (I * ((-(((S₂ : ℝ) - (S₁ : ℝ)) * (pi / 3)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_sub]; congr 1
        simp only [cFlq]; push_cast; ring
      have hcp : (r₂ ^ ((1 : ℂ) / 2))⁻¹ = r₂ ^ (-(1 : ℂ) / 2) := by
        rw [show (-(1 : ℂ) / 2) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]
      calc (I / 2 / ((sqrt (3 / 2) : ℂ) * I * zt3 *
              Complex.exp (cFlq b lq S₂ / 2) * r₂ ^ ((1 : ℂ) / 2))) /
            (I / 2 / ((sqrt (3 / 2) : ℂ) * I * zt3 *
              Complex.exp (cFlq b lq S₁ / 2) * r₁ ^ ((1 : ℂ) / 2)))
          = ((I / 2) / (I / 2)) *
              (((sqrt (3 / 2) : ℂ) * I * zt3) /
                ((sqrt (3 / 2) : ℂ) * I * zt3)) *
              (Complex.exp (cFlq b lq S₁ / 2) /
                Complex.exp (cFlq b lq S₂ / 2)) *
              (r₁ ^ ((1 : ℂ) / 2) * (r₂ ^ ((1 : ℂ) / 2))⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
        _ = _ := by rw [div_self hI2, div_self hc0, hex, hcp]; ring
    have hr1_bd := (hsign_of_arg S₁ 0 pt.1).2
    have hr2_bd := (hsign_of_arg S₂ 0 pt.2).2
    have hr1_ne : r₁ ≠ 0 := fun h0 => by
      have := cardanoRatio_re_pos hb hcn S₁ (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) pt.1
      simp [r₁, h0] at this; linarith
    have hr2_ne : r₂ ≠ 0 := fun h0 => by
      have := cardanoRatio_re_pos hb hcn S₂ (show |(0 : ℝ)| ≤ 1 / 10 by norm_num) pt.2
      simp [r₂, h0] at this; linarith
    let R : ℝ := Real.exp ((Real.log ‖r₁‖ - Real.log ‖r₂‖) / 2)
    let Θ : ℝ := -(((S₂ : ℝ) - (S₁ : ℝ)) * (pi / 3)) + (Complex.arg r₁ - Complex.arg r₂) / 2
    have hpolar : w₂ / w₁ = (R : ℂ) * Complex.exp ((Θ : ℂ) * I) := by
      rw [hratio, Complex.cpow_def_of_ne_zero hr1_ne, Complex.cpow_def_of_ne_zero hr2_ne,
        ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [← Complex.re_add_im (Complex.log r₁), ← Complex.re_add_im (Complex.log r₂),
        Complex.log_re, Complex.log_im, Complex.log_re, Complex.log_im]
      dsimp [Θ]; push_cast; ring
    have him_eq : (starRingEnd ℂ w₁ * w₂).im =
        Complex.normSq w₁ * R * Real.sin Θ := by
      rw [hprod_im hw1_ne, hpolar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add]
      ring
    have hpos_fac : 0 < Complex.normSq w₁ * R :=
      mul_pos (Complex.normSq_pos.mpr hw1_ne) (Real.exp_pos _)
    have hdiff_arg : |(Complex.arg r₁ - Complex.arg r₂) / 2| ≤ pi / 4 := by
      rw [abs_le] at hr1_bd hr2_bd ⊢; constructor <;> linarith
    rw [him_eq]; rw [abs_le] at hdiff_arg
    by_cases hlt : S₁ < S₂
    · simp only [hlt, ↓reduceIte]
      have hdS : (S₂ : ℝ) - (S₁ : ℝ) = 1 ∨ (S₂ : ℝ) - (S₁ : ℝ) = 2 := by
        rcases (show S₂ - S₁ = 1 ∨ S₂ - S₁ = 2 by omega) with h | h
        · left; exact_mod_cast (show (S₂ : ℤ) - S₁ = 1 by omega)
        · right; exact_mod_cast (show (S₂ : ℤ) - S₁ = 2 by omega)
      have hΘ : Θ ∈ Ioo (-pi) 0 := by
        dsimp [Θ]; rcases hdS with h | h <;> rw [h] <;>
          exact ⟨by linarith [hdiff_arg.1, Real.pi_pos], by linarith [hdiff_arg.2, Real.pi_pos]⟩
      have hsn_neg : Real.sin Θ < 0 := by
        rw [← neg_neg Θ, Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hΘ.2]) (by linarith [hΘ.1])
      exact mul_neg_of_pos_of_neg hpos_fac hsn_neg
    · simp only [hlt, ↓reduceIte]
      have hdS : (S₁ : ℝ) - (S₂ : ℝ) = 1 ∨ (S₁ : ℝ) - (S₂ : ℝ) = 2 := by
        rcases (show S₁ - S₂ = 1 ∨ S₁ - S₂ = 2 by omega) with h | h
        · left; exact_mod_cast (show (S₁ : ℤ) - S₂ = 1 by omega)
        · right; exact_mod_cast (show (S₁ : ℤ) - S₂ = 2 by omega)
      have hΘ : Θ ∈ Ioo 0 pi := by
        dsimp [Θ]
        rw [show -(((S₂ : ℝ) - (S₁ : ℝ)) * (pi / 3)) =
          ((S₁ : ℝ) - (S₂ : ℝ)) * (pi / 3) by ring]
        rcases hdS with h | h <;> rw [h] <;>
          exact ⟨by linarith [hdiff_arg.1, Real.pi_pos],
                 by linarith [hdiff_arg.2, Real.pi_pos]⟩
      exact mul_pos hpos_fac (Real.sin_pos_of_pos_of_lt_pi hΘ.1 hΘ.2)

private lemma cardanoFiber_add_two_pi_I (b lq : ℂ) (a m : ℕ) (η θ : ℝ) :
    cFib b (lq + I * ((2 * pi * (m : ℝ) : ℝ) : ℂ)) a η θ =
      cFib b lq (a + m) η θ := by
  rw [cardanoFiber_shift, cardanoFiber_shift (shift := a + m)]
  exact congrArg (fun z => cFib b z 0 η θ) (by push_cast; ring)

private lemma crossing_u0_gt_three_quarters {v₀ u₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (1 / 2 : ℝ) 1)
    (heq : ((1 - v₀ : ℝ) : ℂ) * hBp 1 + (v₀ : ℂ) * hE0 1 =
      1 - (lRd : ℂ) * Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ))) :
    (3 : ℝ) / 4 < u₀ := by
  have hbp_re : (hBp 1).re < 1 := by
    have hn : ‖hBp 1‖ = 1 / 4 := by
      rw [hBp, show I * (pi / 12 : ℂ) =
          ((pi / 12 : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
    have h1 := le_trans (le_abs_self _) (Complex.abs_re_le_norm (hBp 1))
    linarith
  have he0_re : (hE0 1).re < 1 := by
    have hr1 : hRd 1 = lRd / 2 := by unfold hRd; ring
    simp only [hE0, hr1,
      mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
      one_mul, Real.cos_neg]
    have hcos : 0 < Real.cos aSh := Real.cos_pos_of_mem_Ioo
      ⟨by unfold aSh; linarith [Real.pi_gt_three],
       by unfold aSh; linarith [Real.pi_gt_three]⟩
    linarith [mul_pos (half_pos loopRad_pos) hcos]
  have hlhs_re : (((1 - v₀ : ℝ) : ℂ) * hBp 1 + (v₀ : ℂ) * hE0 1).re < 1 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith [hv₀.1, hv₀.2]
  rw [heq] at hlhs_re
  have hrhs_re : (1 - (lRd : ℂ) *
      Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ))).re =
      1 - lRd * Real.cos (2 * pi * u₀) := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hrhs_re] at hlhs_re
  have hcos_pos : 0 < Real.cos (2 * pi * u₀) :=
    pos_of_mul_pos_right (by linarith) loopRad_pos.le
  by_contra hle
  have hle' : u₀ ≤ 3 / 4 := not_lt.mp hle
  have hnonpos : Real.cos (2 * pi * u₀) ≤ 0 := by
    rw [show 2 * pi * u₀ = 2 * pi * u₀ - pi + pi by ring, Real.cos_add_pi,
      neg_nonpos]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [hu₀.1, Real.pi_pos], by nlinarith [hle', Real.pi_pos]⟩
  linarith

private lemma log_circle_half_plane {φ : ℝ} (hφ : |φ| ≤ pi / 2) :
    let w : ℂ := (lRd : ℂ) * Complex.exp (I * (φ : ℂ))
    ((Real.log (12 * lRd) : ℝ) : ℂ) + I * (φ : ℂ) + Complex.log (gPoly w) =
      Complex.log (1 - (1 - w) ^ 12) := by
  intro w
  have hw : ‖w‖ ≤ lRd := by
    simp [w, abs_of_pos loopRad_pos, mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have hexp : Complex.exp (((Real.log (12 * lRd) : ℝ) : ℂ) + I * (φ : ℂ) +
      Complex.log (gPoly w)) = 1 - (1 - w) ^ 12 := by
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by linarith [loopRad_pos]),
      Complex.exp_log (Complex.slitPlane_ne_zero (gPoly_slitPlane hw)),
      show ((12 * lRd : ℝ) : ℂ) * Complex.exp (I * (φ : ℂ)) * gPoly w =
        12 * w * gPoly w by simp only [w]; push_cast; ring,
      ← one_sub_pow12_eq w]
  have hne : 1 - (1 - w) ^ 12 ≠ 0 := by rw [← hexp]; exact Complex.exp_ne_zero _
  have hgim : |(Complex.log (gPoly w)).im| ≤ (1 : ℝ) / 2 := by
    rw [Complex.log_im]
    have hbd := norm_gPoly_sub_one hw
    have hre : (9 : ℝ) / 10 ≤ (gPoly w).re := by
      have h1 := le_trans (Complex.abs_re_le_norm (gPoly w - 1)) hbd
      rw [Complex.sub_re, Complex.one_re] at h1
      linarith [(abs_le.mp h1).1, loopRad_pos, show lRd ≤ 1 / 1000 by unfold lRd; norm_num]
    have him : |(gPoly w).im| ≤ (1 : ℝ) / 10 := by
      have h1 := le_trans (Complex.abs_im_le_norm (gPoly w - 1)) hbd
      rw [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith [loopRad_pos, show lRd ≤ 1 / 1000 by unfold lRd; norm_num]
    have hain : Complex.arg (gPoly w) ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith)),
       Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))⟩
    have h12 : (1 : ℝ) / 2 ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hn12 : -((1 : ℝ) / 2) ∈ Ioo (-(pi / 2)) (pi / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have htan12 : (1 : ℝ) / 2 ≤ Real.tan (1 / 2) := by
      have hsin := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
      have hcp : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo h12
      have hcs : Real.cos (1 / 2) ≤ (9 : ℝ) / 10 := by
        nlinarith [Real.sin_sq_add_cos_sq (1 / 2)]
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcp]
      nlinarith
    have hta : |Real.tan (Complex.arg (gPoly w))| ≤ Real.tan (1 / 2) := by
      have hre_pos : 0 < (gPoly w).re := by linarith [hre]
      rw [Complex.tan_arg, abs_div, abs_of_pos hre_pos]
      refine le_trans (div_le_div_of_nonneg_left (abs_nonneg (gPoly w).im)
        (by norm_num : (0 : ℝ) < 9 / 10) hre) (le_trans ?_ htan12)
      linarith [him]
    rw [abs_le] at hta ⊢
    refine ⟨?_, ?_⟩
    · by_contra h; have := Real.strictMonoOn_tan hain hn12 (not_le.mp h)
      rw [Real.tan_neg] at this; linarith
    · by_contra h; linarith [Real.strictMonoOn_tan h12 hain (not_le.mp h)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp.trans (Complex.exp_log hne).symm)
  have hki := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at hki
  have hlt : -pi < (Complex.log (1 - (1 - w) ^ 12)).im :=
    (Complex.log_im _) ▸ Complex.neg_pi_lt_arg _
  have hle : (Complex.log (1 - (1 - w) ^ 12)).im ≤ pi :=
    (Complex.log_im _) ▸ Complex.arg_le_pi _
  rw [abs_le] at hφ hgim
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith [Real.pi_gt_three])
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_gt_three])
  have hk0 : k = 0 := by omega
  rw [hk0] at hk; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hk

private lemma crossing_base_derivs {v₀ u₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (1 / 2 : ℝ) 1) :
    let wCirc : ℂ := -(lRd : ℂ) * (I * (12 * (pi : ℂ))) *
      Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ))
    (deriv (hLp 0) ((1 + u₀) / 6) = wCirc ∧
     deriv (hLp 0) ((4 + u₀) / 6) = x12 * starRingEnd ℂ wCirc ∧
     deriv (hLp 0) ((5 - u₀) / 6) = -(x12 * wCirc) ∧
     deriv (hLp 0) ((2 - u₀) / 6) = -starRingEnd ℂ wCirc) ∧
    (deriv (hLp 1) (v₀ / 6) = 6 * (hE0 1 - hBp 1) ∧
     deriv (hLp 1) ((3 - v₀) / 6) = -6 * (hE0 1 - hBp 1) ∧
     deriv (hLp 1) ((3 + v₀) / 6) = 6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1)) ∧
     deriv (hLp 1) ((6 - v₀) / 6) =
       -6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1))) := by
  intro wCirc
  have hconj_wCirc : starRingEnd ℂ wCirc = (lRd : ℂ) * (I * (12 * (pi : ℂ))) *
      Complex.exp (I * ((-(2 * pi * u₀) : ℝ) : ℂ)) := by
    simp only [wCirc, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      ← Complex.exp_conj]
    have h1 : I * ((-(2 * pi * u₀) : ℝ) : ℂ) =
        -(I * ((2 * pi * u₀ : ℝ) : ℂ)) := by push_cast; ring
    rw [h1]; ring
  refine ⟨?_, ?_⟩
  · have hc1 : ∀ s₀ : ℝ, 1 / 6 < s₀ → s₀ < 2 / 6 →
        deriv (hLp 0) s₀ = -(lRd : ℂ) * (I * (12 * (pi : ℂ))) *
          Complex.exp (I * ((2 * pi * (6 * s₀ - 1) : ℝ) : ℂ)) := fun s₀ h1 h2 => by
      have harg : HasDerivAt (fun x : ℝ => 2 * pi * (6 * x - 1)) (12 * pi) s₀ :=
        ((((hasDerivAt_id' s₀).const_mul 6).sub_const 1).const_mul (2 * pi)).congr_deriv
          (by ring)
      have he := (Complex.hasDerivAt_exp _).comp s₀
        ((hasDerivAt_ofReal_comp harg).const_mul I)
      exact ((((he.const_mul (lRd : ℂ)).const_sub 1).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h1 h2) fun x hx => by
          rw [hLp, if_neg (by linarith [hx.1]), if_pos hx.2.le]
          dsimp [hRd, Function.comp]; push_cast; ring)).congr_deriv
        (by push_cast; ring)).deriv
    have hc4 : ∀ s₀ : ℝ, 4 / 6 < s₀ → s₀ < 5 / 6 →
        deriv (hLp 0) s₀ = x12 * ((lRd : ℂ) * (I * (12 * (pi : ℂ))) *
          Complex.exp (I * ((-(2 * pi * (6 * s₀ - 4)) : ℝ) : ℂ))) :=
        fun s₀ h1 h2 => by
      have harg : HasDerivAt (fun x : ℝ => -(2 * pi * (6 * x - 4))) (-(12 * pi)) s₀ :=
        (((((hasDerivAt_id' s₀).const_mul 6).sub_const 4).const_mul (2 * pi)).neg).congr_deriv
          (by ring)
      have he := (Complex.hasDerivAt_exp _).comp s₀
        ((hasDerivAt_ofReal_comp harg).const_mul I)
      exact (((((he.const_mul (lRd : ℂ)).const_sub 1).const_mul x12).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds h1 h2) fun x hx => by
          rw [hLp, if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]),
            if_neg (by linarith [hx.1]), if_neg (not_le.mpr hx.1), if_pos hx.2.le]
          dsimp [hRd, Function.comp]; push_cast; ring)).congr_deriv
        (by push_cast; ring)).deriv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1 _ (by linarith [hu₀.1]) (by linarith [hu₀.2]),
        show (6 : ℝ) * ((1 + u₀) / 6) - 1 = u₀ by ring]
    · rw [hc4 _ (by linarith [hu₀.1]) (by linarith [hu₀.2]),
        show (6 : ℝ) * ((4 + u₀) / 6) - 4 = u₀ by ring, hconj_wCirc]
    · rw [hc4 _ (by linarith [hu₀.2]) (by linarith [hu₀.1])]
      have he1 : I * ((-(2 * pi * (6 * ((5 - u₀) / 6) - 4)) : ℝ) : ℂ) =
          I * ((2 * pi * u₀ : ℝ) : ℂ) - 2 * pi * I := by
        push_cast; ring
      rw [he1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      dsimp only [wCirc]; ring
    · rw [hc1 _ (by linarith [hu₀.2]) (by linarith [hu₀.1]), hconj_wCirc]
      have he2 : I * ((2 * pi * (6 * ((2 - u₀) / 6) - 1) : ℝ) : ℂ) =
          I * ((-(2 * pi * u₀) : ℝ) : ℂ) + 2 * pi * I := by
        push_cast; ring
      rw [he2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; ring
  · have hlin : ∀ (p q : ℂ) (a s₀ : ℝ),
        HasDerivAt (fun x : ℝ => ((1 - (6 * x - a) : ℝ) : ℂ) * p + ((6 * x - a : ℝ) : ℂ) * q)
          (6 * (q - p)) s₀ := fun p q a s₀ => by
      have h1 := (((hasDerivAt_id' s₀).const_mul 6).sub_const a).const_sub 1
      have h2 := ((hasDerivAt_id' s₀).const_mul 6).sub_const a
      exact (((hasDerivAt_ofReal_comp h1).mul_const p).add
        ((hasDerivAt_ofReal_comp h2).mul_const q)).congr_deriv (by push_cast; ring)
    have hsym : hE1 1 - hBp 1 = x12 * starRingEnd ℂ (hE0 1 - hBp 1) := by
      rw [map_sub, mul_sub, xi12_conj_sym.1, xi12_conj_sym.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hlin (hBp 1) (hE0 1) 0 (v₀ / 6)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds (show v₀ / 6 < 1 / 6 by linarith [hv₀.2]))
          fun x hx => by
            have hx' : x < 1 / 6 := hx
            simp only [hLp, hx'.le, ↓reduceIte, sub_zero])).deriv
    · exact (((hlin (hE0 1) (hBp 1) 2 ((3 - v₀) / 6)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds (show 2 / 6 < (3 - v₀) / 6 by linarith [hv₀.2])
          (show (3 - v₀) / 6 < 3 / 6 by linarith [hv₀.1])) fun x hx => by
          simp only [hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1], not_le.mpr hx.1, hx.2.le,
            ↓reduceIte])).congr_deriv (by ring)).deriv
    · rw [← hsym]
      exact ((hlin (hBp 1) (hE1 1) 3 ((3 + v₀) / 6)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds (show 3 / 6 < (3 + v₀) / 6 by linarith [hv₀.1])
          (show (3 + v₀) / 6 < 4 / 6 by linarith [hv₀.2])) fun x hx => by
          simp only [hLp, show ¬(x ≤ 1 / 6) by linarith [hx.1],
            show ¬(x ≤ 2 / 6) by linarith [hx.1], not_le.mpr hx.1, hx.2.le, ↓reduceIte])).deriv
    · rw [← hsym]
      exact (((hlin (hE1 1) (hBp 1) 5 ((6 - v₀) / 6)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (show 5 / 6 < (6 - v₀) / 6 by linarith [hv₀.2]))
          fun x hx => by
          have hx' : 5 / 6 < x := hx
          simp only [hLp, show ¬(x ≤ 1 / 6) by linarith, show ¬(x ≤ 2 / 6) by linarith,
            show ¬(x ≤ 3 / 6) by linarith, show ¬(x ≤ 4 / 6) by linarith, not_le.mpr hx',
            ↓reduceIte])).congr_deriv (by ring)).deriv

private lemma single_crossing_package {b : ℂ} (hb : ‖b‖ < bR0) (j k : Fin 20)
    (s t : ℝ) (m₁ m₂ : ℕ) (bPos : Bool)
    (hs0 : s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ))
    (ht0 : t ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ))
    (hbt : (k3C b j).baseLoop s = (k3PCyc b (j.1 % 2) k).baseLoop t)
    (hl0 : hLog 0 s = Complex.log (1 - ((k3C b j).baseLoop s) ^ 12) +
      I * ((2 * pi * (m₁ : ℝ) : ℝ) : ℂ))
    (hl1 : hLog 1 t = Complex.log (1 - ((k3PCyc b (j.1 % 2) k).baseLoop t) ^ 12) +
      I * ((2 * pi * (m₂ : ℝ) : ℝ) : ℂ))
    (hm1 : m₁ ≤ 1) (hm2 : m₂ ≤ 1)
    (heta : if j.1 % 2 + m₁ = k.1 % 2 + m₂ then 0 < eBmp (j.1 % 2) (k.1 % 2) 1 t
      else eBmp (j.1 % 2) (k.1 % 2) 1 t = 0)
    (hbsgn : if bPos then
        0 < (starRingEnd ℂ (deriv (k3C b j).baseLoop s) *
          deriv (k3PCyc b (j.1 % 2) k).baseLoop t).im
      else
        (starRingEnd ℂ (deriv (k3C b j).baseLoop s) *
          deriv (k3PCyc b (j.1 % 2) k).baseLoop t).im < 0) :
    ∃ S : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ p : (ℝ × ℝ) × (ℝ × ℝ), p ∈ S ↔
        p.1.1 = s ∧ p.2.1 = t ∧ p.1.2 ∈ Ico 0 (2 * pi) ∧
          p.2.2 ∈ Ico 0 (2 * pi) ∧
          (k3C b j).fiberMap p.1.1 p.1.2 =
            (k3PCyc b (j.1 % 2) k).fiberMap p.2.1 p.2.2) ∧
      (∀ p ∈ S, p.1.1 ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
        p.2.1 ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
        orientedCrossingDet (k3S b) (k3C b j)
          (k3PCyc b (j.1 % 2) k) p ≠ 0) ∧
      (∑ p ∈ S, (if 0 < orientedCrossingDet (k3S b) (k3C b j)
          (k3PCyc b (j.1 % 2) k) p then (1 : ℤ) else -1)) =
        (if j.1 % 2 + m₁ = k.1 % 2 + m₂ then 0
         else if j.1 % 2 + m₁ < k.1 % 2 + m₂ then (if bPos then 1 else -1)
         else (if bPos then -1 else 1)) := by
  have haj_le : j.1 % 2 ≤ 1 := by omega
  have hak_le : k.1 % 2 ≤ 1 := by omega
  set zt := (k3C b j).baseLoop s
  set lq := Complex.log (1 - zt ^ 12)
  have hpow0 : zt ^ 12 = (hLp 0 s) ^ 12 := by
    change (x12 ^ (j.1 / 2) * hLp 0 s) ^ 12 = _
    rw [mul_pow, ← pow_mul, mul_comm (j.1 / 2) 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
  have hcn : lRd / 4 ≤ ‖1 - zt ^ 12‖ := by
    rw [hpow0]; exact homLoop0_one_sub_pow12_norm ⟨le_rfl, zero_le_one⟩ ⟨hs0.1.1.le, hs0.1.2.le⟩
  have hne12 : 1 - zt ^ 12 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hcn; linarith [loopRad_pos]
  have hlq_exp : Complex.exp lq = 1 - zt ^ 12 := Complex.exp_log hne12
  have hfm1 : ∀ θ : ℝ, (k3C b j).fiberMap s θ = cFib b lq ((j.1 % 2) + m₁) 0 θ := fun θ => by
    change cFib (clB b) (hLog 0 s) (j.1 % 2) 0 θ = _
    rw [clampBase_eq hb, hl0, cardanoFiber_add_two_pi_I]
  have hfm2 : ∀ ψ : ℝ, (k3PCyc b (j.1 % 2) k).fiberMap t ψ =
      cFib b lq ((k.1 % 2) + m₂) (eBmp (j.1 % 2) (k.1 % 2) 1 t) ψ := fun ψ => by
    change cFib (clB b) (hLog 1 t) (k.1 % 2) (eBmp (j.1 % 2) (k.1 % 2) 1 t) ψ = _
    rw [clampBase_eq hb, hl1, ← hbt, cardanoFiber_add_two_pi_I]
  by_cases hS : j.1 % 2 + m₁ = k.1 % 2 + m₂
  · simp only [hS, ↓reduceIte] at heta ⊢
    refine ⟨∅, fun p => ?_, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hs' ht' _ _ hfeq
    rw [hs', ht', hfm1, hfm2, hS] at hfeq
    exact fiber_crossing_disjoint hb (by rwa [hlq_exp]) ((k.1 % 2) + m₂) heta _ _ hfeq
  · simp only [hS, ↓reduceIte] at heta ⊢
    rcases fiber_crossing_transverse hb hlq_exp hcn (show (j.1 % 2) + m₁ ≤ 2 by omega)
      (show (k.1 % 2) + m₂ ≤ 2 by omega) hS with ⟨huniq, hfsgn⟩
    let pt := fXPt ((j.1 % 2) + m₁) ((k.1 % 2) + m₂)
    have hpi_mem : pi ∈ Ico 0 (2 * pi) :=
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have h0_mem : (0 : ℝ) ∈ Ico 0 (2 * pi) :=
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hpt_mem : pt.1 ∈ Ico 0 (2 * pi) ∧ pt.2 ∈ Ico 0 (2 * pi) := by
      dsimp only [pt, fXPt]; split_ifs
      · exact ⟨hpi_mem, h0_mem⟩
      · exact ⟨h0_mem, hpi_mem⟩
    let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((s, pt.1), (t, pt.2))
    refine ⟨{p₀}, fun ⟨⟨s', θ⟩, ⟨t', ψ⟩⟩ => ?_, ?_, ?_⟩
    · simp only [Finset.mem_singleton, p₀, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        refine ⟨rfl, rfl, hpt_mem.1, hpt_mem.2, ?_⟩
        rw [hfm1, hfm2, heta]; exact (huniq pt.1 hpt_mem.1 pt.2 hpt_mem.2).mpr rfl
      · rintro ⟨rfl, rfl, hθ, hψ, hfeq⟩
        rw [hfm1, hfm2, heta] at hfeq
        have hp := (huniq θ hθ ψ hψ).mp hfeq
        exact ⟨⟨rfl, congrArg Prod.fst hp⟩, ⟨rfl, congrArg Prod.snd hp⟩⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp; subst hp
      refine ⟨hs0, ht0, ?_⟩
      unfold orientedCrossingDet
      simp only [p₀, ← hbt,
        show (k3C b j).fiberMap s = cFib b lq ((j.1 % 2) + m₁) 0 from funext hfm1,
        show (k3PCyc b (j.1 % 2) k).fiberMap t = cFib b lq ((k.1 % 2) + m₂) 0 from
          funext fun ψ => by rw [hfm2 ψ, heta]]
      dsimp only at hfsgn
      refine neg_ne_zero.mpr (mul_ne_zero ?_ ?_)
      · cases bPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbsgn <;> linarith
      · split_ifs at hfsgn <;> linarith
    · rw [Finset.sum_singleton]
      have hdet : orientedCrossingDet (k3S b) (k3C b j) (k3PCyc b (j.1 % 2) k) p₀ =
          -((starRingEnd ℂ (deriv (k3C b j).baseLoop s) *
            deriv (k3PCyc b (j.1 % 2) k).baseLoop t).im *
            (starRingEnd ℂ (fiberFormCoeff (k3S b) zt
                (cFib b lq ((j.1 % 2) + m₁) 0 pt.1)
                (deriv (cFib b lq ((j.1 % 2) + m₁) 0) pt.1)) *
              fiberFormCoeff (k3S b) zt
                (cFib b lq ((k.1 % 2) + m₂) 0 pt.2)
                (deriv (cFib b lq ((k.1 % 2) + m₂) 0) pt.2)).im) := by
        have hf1 : (k3C b j).fiberMap s = cFib b lq (j.1 % 2 + m₁) 0 := funext hfm1
        have hf2 : (k3PCyc b (j.1 % 2) k).fiberMap t =
            cFib b lq (k.1 % 2 + m₂) 0 := funext fun ψ => by rw [hfm2 ψ, heta]
        dsimp only [orientedCrossingDet, p₀, zt]
        rw [← hbt, hf1, hf2]
      rw [hdet]; dsimp only at hfsgn
      by_cases hlt : (j.1 % 2) + m₁ < (k.1 % 2) + m₂ <;> simp only [hlt, ↓reduceIte] at hfsgn ⊢ <;>
        cases bPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbsgn ⊢
      · rw [if_neg (by nlinarith)]
      · rw [if_pos (by nlinarith)]
      · rw [if_pos (by nlinarith)]
      · rw [if_neg (by nlinarith)]

private lemma crossing_log_and_eta {b : ℂ} (j k : Fin 20) {v₀ u₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (1 / 2 : ℝ) 1)
    (hu₀_34 : (3 : ℝ) / 4 < u₀) :
    (∀ (s : ℝ) (m₁ : ℕ),
      (s = (1 + u₀) / 6 ∧ m₁ = 1) ∨ (s = (4 + u₀) / 6 ∧ m₁ = 0) ∨
      (s = (5 - u₀) / 6 ∧ m₁ = 1) ∨ (s = (2 - u₀) / 6 ∧ m₁ = 0) →
      s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
        hLog 0 s = Complex.log (1 - ((k3C b j).baseLoop s) ^ 12) +
          I * ((2 * pi * (m₁ : ℝ) : ℝ) : ℂ)) ∧
    (∀ (t : ℝ) (m₁ m₂ : ℕ),
      (t = v₀ / 6 ∧ m₁ = 1 ∧ m₂ = 0) ∨ (t = (3 - v₀) / 6 ∧ m₁ = 1 ∧ m₂ = 1) ∨
      (t = (3 + v₀) / 6 ∧ m₁ = 0 ∧ m₂ = 1) ∨ (t = (6 - v₀) / 6 ∧ m₁ = 0 ∧ m₂ = 0) →
      t ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
        hLog 1 t =
          Complex.log (1 - ((k3PCyc b (j.1 % 2) k).baseLoop t) ^ 12) +
            I * ((2 * pi * (m₂ : ℝ) : ℝ) : ℂ) ∧
        (if j.1 % 2 + m₁ = k.1 % 2 + m₂ then 0 < eBmp (j.1 % 2) (k.1 % 2) 1 t
         else eBmp (j.1 % 2) (k.1 % 2) 1 t = 0)) := by
  let mj : ℕ := j.1 / 2
  let aj : ℕ := j.1 % 2
  let mk : ℕ := k.1 / 2
  let ak : ℕ := k.1 % 2
  let Γ₁ := k3C b j
  let Γ₂' := k3PCyc b aj k
  have hτ0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hτ1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hlog0 : ∀ (s : ℝ) (m₁ : ℕ),
      ((s = (1 + u₀) / 6 ∧ m₁ = 1) ∨ (s = (4 + u₀) / 6 ∧ m₁ = 0) ∨
       (s = (5 - u₀) / 6 ∧ m₁ = 1) ∨ (s = (2 - u₀) / 6 ∧ m₁ = 0)) →
      s ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
      hLog 0 s = Complex.log (1 - (Γ₁.baseLoop s) ^ 12) +
        I * ((2 * pi * (m₁ : ℝ) : ℝ) : ℂ) := by
    intro s m₁ hcase
    have hpow : (Γ₁.baseLoop s) ^ 12 = (hLp 0 s) ^ 12 := by
      change (x12 ^ mj * hLp 0 s) ^ 12 = _
      rw [mul_pow, ← pow_mul, mul_comm mj 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
    have hpart : ∀ x : ℝ, (1 / 6 < x ∧ x < 2 / 6 ∨ 4 / 6 < x ∧ x < 5 / 6) →
        x ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      · simp only [lPt, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have hφ1 : |2 * pi * (u₀ - 1)| ≤ pi / 2 := by
      rw [abs_of_neg (by nlinarith [hu₀.2, Real.pi_pos])]; nlinarith [hu₀_34, Real.pi_pos]
    have hφ2 : |2 * pi * (1 - u₀)| ≤ pi / 2 := by
      rw [abs_of_pos (by nlinarith [hu₀.2, Real.pi_pos])]; nlinarith [hu₀_34, Real.pi_pos]
    have hexp_sub : Complex.exp (I * ((2 * pi * (u₀ - 1) : ℝ) : ℂ)) =
        Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) := by
      rw [show I * ((2 * pi * (u₀ - 1) : ℝ) : ℂ) =
          I * ((2 * pi * u₀ : ℝ) : ℂ) - 2 * pi * I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hexp_neg : Complex.exp (I * ((2 * pi * (1 - u₀) : ℝ) : ℂ)) =
        Complex.exp (I * ((-(2 * pi * u₀) : ℝ) : ℂ)) := by
      rw [show I * ((2 * pi * (1 - u₀) : ℝ) : ℂ) =
          I * ((-(2 * pi * u₀) : ℝ) : ℂ) + 2 * pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hpart _ (Or.inl ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩), ?_⟩
      have hsm := log_circle_half_plane hφ1
      dsimp only at hsm; rw [hexp_sub] at hsm
      rw [hpow]
      have hl : hLp 0 ((1 + u₀) / 6) =
          1 - (lRd : ℂ) * Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) := by
        simp only [hLp, show ¬((1 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
          show (1 + u₀) / 6 ≤ 2 / 6 by linarith [hu₀.2], ↓reduceIte, hRd,
          zero_div, sub_zero, one_mul, zero_mul, neg_zero, zero_add,
          show (6 : ℝ) * ((1 + u₀) / 6) - 1 = u₀ by ring]
      simp only [hLog, show ¬((1 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
        show (1 + u₀) / 6 ≤ 2 / 6 by linarith [hu₀.2], ↓reduceIte, hRd,
        zero_div, sub_zero, one_mul, zero_mul, neg_zero, zero_add,
        show (6 : ℝ) * ((1 + u₀) / 6) - 1 = u₀ by ring, hl, ← hsm]
      push_cast; ring
    · refine ⟨hpart _ (Or.inr ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩), ?_⟩
      have hsm := log_circle_half_plane hφ2
      dsimp only at hsm; rw [hexp_neg] at hsm
      rw [hpow]
      have hl : (hLp 0 ((4 + u₀) / 6)) ^ 12 =
          (1 - (lRd : ℂ) * Complex.exp (I * ((-(2 * pi * u₀) : ℝ) : ℂ))) ^ 12 := by
        simp only [hLp, show ¬((4 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
          show ¬((4 + u₀) / 6 ≤ 2 / 6) by linarith [hu₀.1],
          show ¬((4 + u₀) / 6 ≤ 3 / 6) by linarith [hu₀.1],
          show ¬((4 + u₀) / 6 ≤ 4 / 6) by linarith [hu₀.1],
          show (4 + u₀) / 6 ≤ 5 / 6 by linarith [hu₀.2], ↓reduceIte, hRd,
          zero_div, sub_zero, one_mul, zero_mul, zero_sub,
          show (6 : ℝ) * ((4 + u₀) / 6) - 4 = u₀ by ring, mul_pow, xi12_pow_twelve]
      simp only [hLog, show ¬((4 + u₀) / 6 ≤ 1 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 2 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 3 / 6) by linarith [hu₀.1],
        show ¬((4 + u₀) / 6 ≤ 4 / 6) by linarith [hu₀.1],
        show (4 + u₀) / 6 ≤ 5 / 6 by linarith [hu₀.2], ↓reduceIte, hRd,
        zero_div, sub_zero, one_mul, zero_mul, zero_sub,
        show (6 : ℝ) * ((4 + u₀) / 6) - 4 = u₀ by ring, hl, ← hsm]
      push_cast; ring
    · refine ⟨hpart _ (Or.inr ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩), ?_⟩
      have hsm := log_circle_half_plane hφ1
      dsimp only at hsm
      rw [hpow]
      have he1 : -(2 * pi * ((6 : ℝ) * ((5 - u₀) / 6) - 4)) = 2 * pi * (u₀ - 1) := by
        ring
      have hl : (hLp 0 ((5 - u₀) / 6)) ^ 12 =
          (1 - (lRd : ℂ) *
            Complex.exp (I * ((2 * pi * (u₀ - 1) : ℝ) : ℂ))) ^ 12 := by
        simp only [hLp, show ¬((5 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
          show ¬((5 - u₀) / 6 ≤ 2 / 6) by linarith [hu₀.2],
          show ¬((5 - u₀) / 6 ≤ 3 / 6) by linarith [hu₀.2],
          show ¬((5 - u₀) / 6 ≤ 4 / 6) by linarith [hu₀.2],
          show (5 - u₀) / 6 ≤ 5 / 6 by linarith [hu₀.1], ↓reduceIte, hRd,
          zero_div, sub_zero, one_mul, zero_mul, zero_sub, he1, mul_pow, xi12_pow_twelve]
      simp only [hLog, show ¬((5 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 2 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 3 / 6) by linarith [hu₀.2],
        show ¬((5 - u₀) / 6 ≤ 4 / 6) by linarith [hu₀.2],
        show (5 - u₀) / 6 ≤ 5 / 6 by linarith [hu₀.1], ↓reduceIte, hRd,
        zero_div, sub_zero, one_mul, zero_mul, zero_sub, he1, hl, ← hsm]
      push_cast; ring
    · refine ⟨hpart _ (Or.inl ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩), ?_⟩
      have hsm := log_circle_half_plane hφ2
      dsimp only at hsm; rw [hpow]
      have he1 : (6 : ℝ) * ((2 - u₀) / 6) - 1 = 1 - u₀ := by ring
      have hl : hLp 0 ((2 - u₀) / 6) =
          1 - (lRd : ℂ) *
            Complex.exp (I * ((2 * pi * (1 - u₀) : ℝ) : ℂ)) := by
        simp only [hLp, show ¬((2 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
          show (2 - u₀) / 6 ≤ 2 / 6 by linarith [hu₀.1], ↓reduceIte, hRd,
          zero_div, sub_zero, one_mul, zero_mul, neg_zero, zero_add, he1]
      simp only [hLog, show ¬((2 - u₀) / 6 ≤ 1 / 6) by linarith [hu₀.2],
        show (2 - u₀) / 6 ≤ 2 / 6 by linarith [hu₀.1], ↓reduceIte, hRd,
        zero_div, sub_zero, one_mul, zero_mul, neg_zero, zero_add, he1, hl, ← hsm]
      push_cast; ring
  have hlog1 : ∀ (t : ℝ) (m₁ m₂ : ℕ),
      ((t = v₀ / 6 ∧ m₁ = 1 ∧ m₂ = 0) ∨ (t = (3 - v₀) / 6 ∧ m₁ = 1 ∧ m₂ = 1) ∨
       (t = (3 + v₀) / 6 ∧ m₁ = 0 ∧ m₂ = 1) ∨ (t = (6 - v₀) / 6 ∧ m₁ = 0 ∧ m₂ = 0)) →
      t ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) ∧
      hLog 1 t = Complex.log (1 - (Γ₂'.baseLoop t) ^ 12) +
        I * ((2 * pi * (m₂ : ℝ) : ℝ) : ℂ) ∧
      (if aj + m₁ = ak + m₂ then 0 < eBmp aj ak 1 t else eBmp aj ak 1 t = 0) := by
    intro t m₁ m₂ hcase
    have hpow : (Γ₂'.baseLoop t) ^ 12 = (hLp 1 t) ^ 12 := by
      change (x12 ^ mk * hLp 1 t) ^ 12 = _
      rw [mul_pow, ← pow_mul, mul_comm mk 12, pow_mul, xi12_pow_twelve, one_pow, one_mul]
    have hsn1 : 0 < (1 : ℝ) / 10 * Real.sin (pi * v₀) :=
      mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv₀.1)
        (by nlinarith [hv₀.2, Real.pi_pos]))
    have hsn2 : 0 < (1 : ℝ) / 10 * Real.sin (pi * (1 - v₀)) :=
      mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (by linarith [hv₀.2])) (by nlinarith [hv₀.1, Real.pi_pos]))
    have hnp : ∀ x : ℝ, (0 < x ∧ x < 1 / 6 ∨ 2 / 6 < x ∧ x < 3 / 6 ∨
        3 / 6 < x ∧ x < 4 / 6 ∨ 5 / 6 < x ∧ x < 1) →
        x ∈ Ioo (0 : ℝ) 1 \ (lPt : Set ℝ) := by
      intro x hx; refine ⟨?_, ?_⟩
      · rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      · simp only [lPt, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨hnp _ (Or.inl ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩), ?_, ?_⟩
      · simp only [hLog, show v₀ / 6 ≤ 1 / 6 by linarith [hv₀.2], ↓reduceIte, hpow]
        push_cast; ring
      · simp only [eBmp, show v₀ / 6 ≤ 1 / 6 by linarith [hv₀.2], ↓reduceIte, add_zero,
          show (6 : ℝ) * (v₀ / 6) = v₀ by ring]
        split_ifs <;> [exact hsn1; rfl]
    · refine ⟨hnp _ (Or.inr (Or.inl ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩)), ?_, ?_⟩
      · simp only [hLog, show ¬((3 - v₀) / 6 ≤ 1 / 6) by linarith [hv₀.2],
          show ¬((3 - v₀) / 6 ≤ 2 / 6) by linarith [hv₀.2],
          show (3 - v₀) / 6 ≤ 3 / 6 by linarith [hv₀.1], ↓reduceIte, hpow]
        push_cast; ring
      · simp only [eBmp, show ¬((3 - v₀) / 6 ≤ 1 / 6) by linarith [hv₀.2],
          show ¬((3 - v₀) / 6 ≤ 2 / 6) by linarith [hv₀.2],
          show (3 - v₀) / 6 ≤ 3 / 6 by linarith [hv₀.1], ↓reduceIte, add_left_inj,
          show (6 : ℝ) * ((3 - v₀) / 6) - 2 = 1 - v₀ by ring]
        split_ifs <;> [exact hsn2; rfl]
    · refine ⟨hnp _ (Or.inr (Or.inr (Or.inl ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩))), ?_, ?_⟩
      · rw [hLog, if_neg (by linarith [hv₀.1]), if_neg (by linarith [hv₀.1]),
          if_neg (by linarith [hv₀.1]), if_pos (by linarith [hv₀.2]), hpow]
        push_cast; ring
      · simp only [eBmp, show ¬((3 + v₀) / 6 ≤ 1 / 6) by linarith [hv₀.1],
          show ¬((3 + v₀) / 6 ≤ 2 / 6) by linarith [hv₀.1],
          show ¬((3 + v₀) / 6 ≤ 3 / 6) by linarith [hv₀.1],
          show (3 + v₀) / 6 ≤ 4 / 6 by linarith [hv₀.2], ↓reduceIte, add_zero,
          show (6 : ℝ) * ((3 + v₀) / 6) - 3 = v₀ by ring]
        split_ifs <;> [exact hsn1; rfl]
    · refine ⟨hnp _ (Or.inr (Or.inr (Or.inr ⟨by linarith [hv₀.2], by linarith [hv₀.1]⟩))), ?_, ?_⟩
      · rw [hLog, if_neg (by linarith [hv₀.2]), if_neg (by linarith [hv₀.2]),
          if_neg (by linarith [hv₀.2]), if_neg (by linarith [hv₀.2]),
          if_neg (by linarith [hv₀.2]), hpow]
        push_cast; ring
      · simp only [eBmp, show ¬((6 - v₀) / 6 ≤ 1 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 2 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 3 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 4 / 6) by linarith [hv₀.2],
          show ¬((6 - v₀) / 6 ≤ 5 / 6) by linarith [hv₀.2], ↓reduceIte, add_zero,
          show (6 : ℝ) * ((6 - v₀) / 6) - 5 = 1 - v₀ by ring]
        split_ifs <;> [exact hsn2; rfl]
  exact ⟨hlog0, hlog1⟩

private lemma k3Cycle_hasTransverseIntersection {b : ℂ} (hb : ‖b‖ < bR0) (j k : Fin 20) :
    HasTransverseIntersection (k3S b) (k3C b j) (k3C b k) (g20 j k) := by
  let mj : ℕ := j.1 / 2
  let aj : ℕ := j.1 % 2
  let mk : ℕ := k.1 / 2
  let ak : ℕ := k.1 % 2
  have hmj : mj < 10 := by omega
  have haj : aj < 2 := by omega
  have hmk : mk < 10 := by omega
  have hak : ak < 2 := by omega
  let Γ₁ := k3C b j
  let Γ₂' := k3PCyc b aj k
  have hhom : AreHomotopicCycles (k3S b) (k3C b k) Γ₂' :=
    k3Cycle_homotopic_pert hb aj k
  obtain ⟨v₀, u₀, hv₀, hu₀, hcross, hI₀⟩ := unique_seg_circle_cross
  have hu₀_34 : (3 : ℝ) / 4 < u₀ :=
    crossing_u0_gt_three_quarters hv₀ hu₀ ((hcross v₀ ⟨hv₀.1.le, hv₀.2.le⟩ u₀
      ⟨by linarith [hu₀.1], hu₀.2⟩).mpr ⟨rfl, rfl⟩)
  let d : ℕ := (mk + 12 - mj) % 12
  have hd_lt : d < 12 := Nat.mod_lt _ (by norm_num)
  have hbl_eq : ∀ s t : ℝ, Γ₁.baseLoop s = Γ₂'.baseLoop t ↔
      hLp 0 s = x12 ^ d * hLp 1 t := by
    intro s t
    change x12 ^ mj * hLp 0 s = x12 ^ mk * hLp 1 t ↔ _
    have hmul : x12 ^ mj * x12 ^ d = x12 ^ mk := by
      rw [← pow_add, ← Nat.div_add_mod (mj + d) 12,
        show (mj + d) % 12 = mk by omega, pow_add, pow_mul, xi12_pow_twelve, one_pow, one_mul]
    have hne : x12 ^ mj ≠ 0 := pow_ne_zero mj fun h0 => by
      have := norm_xi12; rw [h0, norm_zero] at this; norm_num at this
    rw [← hmul, mul_assoc, mul_right_inj' hne]
  have hτ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hτ1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases crossing_log_and_eta (b := b) j k hv₀ hu₀ hu₀_34 with ⟨hlog0, hlog1⟩
  obtain ⟨wC, hwC_eq, hd0_val, hd1_val⟩ :
      ∃ wC : ℂ, wC = -(lRd : ℂ) * (I * (12 * (pi : ℂ))) *
          Complex.exp (I * ((2 * pi * u₀ : ℝ) : ℂ)) ∧
        (deriv (hLp 0) ((1 + u₀) / 6) = wC ∧
         deriv (hLp 0) ((4 + u₀) / 6) = x12 * starRingEnd ℂ wC ∧
         deriv (hLp 0) ((5 - u₀) / 6) = -(x12 * wC) ∧
         deriv (hLp 0) ((2 - u₀) / 6) = -starRingEnd ℂ wC) ∧
        (deriv (hLp 1) (v₀ / 6) = 6 * (hE0 1 - hBp 1) ∧
         deriv (hLp 1) ((3 - v₀) / 6) = -6 * (hE0 1 - hBp 1) ∧
         deriv (hLp 1) ((3 + v₀) / 6) = 6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1)) ∧
         deriv (hLp 1) ((6 - v₀) / 6) =
           -6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1))) :=
    ⟨_, rfl, crossing_base_derivs hv₀ hu₀⟩
  have hI₀' : 0 < (starRingEnd ℂ wC * (hE0 1 - hBp 1)).im := by
    rw [hwC_eq]; exact hI₀
  have hunit_im : ∀ (u z₁ z₂ : ℂ), ‖u‖ = 1 →
      (starRingEnd ℂ (u * z₁) * (u * z₂)).im = (starRingEnd ℂ z₁ * z₂).im := by
    intro u z₁ z₂ hu
    have huu : starRingEnd ℂ u * u = 1 := by
      rw [Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
    rw [map_mul, show starRingEnd ℂ u * starRingEnd ℂ z₁ * (u * z₂) =
      (starRingEnd ℂ u * u) * (starRingEnd ℂ z₁ * z₂) by ring, huu, one_mul]
  have hconj_im : ∀ z₁ z₂ : ℂ,
      (starRingEnd ℂ (starRingEnd ℂ z₁) * starRingEnd ℂ z₂).im = -(starRingEnd ℂ z₁ * z₂).im := by
    intro z₁ z₂
    have : starRingEnd ℂ (starRingEnd ℂ z₁) * starRingEnd ℂ z₂ =
        starRingEnd ℂ (starRingEnd ℂ z₁ * z₂) := by rw [map_mul]
    rw [this, Complex.conj_im]
  have hdbl1 : ∀ s : ℝ, deriv Γ₁.baseLoop s = x12 ^ mj * deriv (hLp 0) s := fun s => by
    change deriv (fun x => x12 ^ mj * hLp 0 x) s = _; exact deriv_const_mul_field _
  have hdbl2 : ∀ t : ℝ, deriv Γ₂'.baseLoop t = x12 ^ mk * deriv (hLp 1) t := fun t => by
    change deriv (fun x => x12 ^ mk * hLp 1 x) t = _; exact deriv_const_mul_field _
  have hbc := fun s t => base_crossings_iff d hd_lt v₀ u₀ hv₀ hu₀ hcross s t
  have hb_im : ∀ (s t : ℝ) (bPos : Bool),
      (d = 0 ∧ ((s = (1 + u₀) / 6 ∧ ((t = v₀ / 6 ∧ bPos = true) ∨
                  (t = (3 - v₀) / 6 ∧ bPos = false))) ∨
                (s = (4 + u₀) / 6 ∧ ((t = (3 + v₀) / 6 ∧ bPos = false) ∨
                  (t = (6 - v₀) / 6 ∧ bPos = true))))) ∨
      (d = 1 ∧ s = (5 - u₀) / 6 ∧ ((t = v₀ / 6 ∧ bPos = false) ∨
        (t = (3 - v₀) / 6 ∧ bPos = true))) ∨
      (d = 11 ∧ s = (2 - u₀) / 6 ∧ ((t = (3 + v₀) / 6 ∧ bPos = true) ∨
        (t = (6 - v₀) / 6 ∧ bPos = false))) →
      Γ₁.baseLoop s = Γ₂'.baseLoop t ∧
      (if bPos then 0 < (starRingEnd ℂ (deriv Γ₁.baseLoop s) * deriv Γ₂'.baseLoop t).im
       else (starRingEnd ℂ (deriv Γ₁.baseLoop s) * deriv Γ₂'.baseLoop t).im < 0) := by
    intro s t bPos hc
    have hpow_n : ∀ n : ℕ, ‖x12 ^ n‖ = 1 := fun n => by rw [norm_pow, norm_xi12, one_pow]
    have hmul_im : ∀ (c : ℝ) (z₁ z₂ : ℂ),
        (starRingEnd ℂ z₁ * ((c : ℂ) * z₂)).im = c * (starRingEnd ℂ z₁ * z₂).im := fun c z₁ z₂ => by
      rw [show starRingEnd ℂ z₁ * ((c : ℂ) * z₂) = (c : ℂ) * (starRingEnd ℂ z₁ * z₂) by ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases hc with
      ⟨hd0, ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨hd1, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨hd11, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hmk_eq : mk = mj := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inl rfl⟩⟩)).2.2, ?_⟩
      simp only [↓reduceIte, hdbl1, hdbl2, hmk_eq, hunit_im _ _ _ (hpow_n mj), hd0_val.1,
        hd1_val.1, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, hmul_im]; linarith [hI₀']
    · have hmk_eq : mk = mj := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inr rfl⟩⟩)).2.2, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hdbl1, hdbl2, hmk_eq, hunit_im _ _ _ (hpow_n mj),
        hd0_val.1, hd1_val.2.1, show (-6 : ℂ) = ((-6 : ℝ) : ℂ) by norm_num, hmul_im]
      linarith [hI₀']
    · have hmk_eq : mk = mj := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inl rfl⟩⟩)).2.2, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hdbl1, hdbl2, hmk_eq, hunit_im _ _ _ (hpow_n mj),
        hd0_val.2.1, hd1_val.2.2.1, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, hmul_im,
        hunit_im x12 _ _ norm_xi12, hconj_im]; linarith [hI₀']
    · have hmk_eq : mk = mj := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inr rfl⟩⟩)).2.2, ?_⟩
      simp only [↓reduceIte, hdbl1, hdbl2, hmk_eq, hunit_im _ _ _ (hpow_n mj),
        hd0_val.2.1, hd1_val.2.2.2, show (-6 : ℂ) = ((-6 : ℝ) : ℂ) by norm_num, hmul_im,
        hunit_im x12 _ _ norm_xi12, hconj_im]; linarith [hI₀']
    · have hmk_eq : mk = mj + 1 := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inr (Or.inl ⟨hd1, rfl, Or.inl rfl⟩))).2.2, ?_⟩
      rw [if_neg Bool.false_ne_true, hdbl1, hdbl2, hmk_eq, pow_succ, mul_assoc,
        hunit_im _ _ _ (hpow_n mj), hd0_val.2.2.1, hd1_val.1,
        show starRingEnd ℂ (-(x12 * wC)) * (x12 * (6 * (hE0 1 - hBp 1))) =
          -(starRingEnd ℂ (x12 * wC) * (x12 * (((6 : ℝ) : ℂ) * (hE0 1 - hBp 1))))
          by rw [map_neg]; push_cast; ring,
        Complex.neg_im, hunit_im x12 _ _ norm_xi12, hmul_im]; linarith [hI₀']
    · have hmk_eq : mk = mj + 1 := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inr (Or.inl ⟨hd1, rfl, Or.inr rfl⟩))).2.2, ?_⟩
      rw [if_pos rfl, hdbl1, hdbl2, hmk_eq, pow_succ, mul_assoc,
        hunit_im _ _ _ (hpow_n mj), hd0_val.2.2.1, hd1_val.2.1,
        show starRingEnd ℂ (-(x12 * wC)) * (x12 * (-6 * (hE0 1 - hBp 1))) =
          starRingEnd ℂ (x12 * wC) * (x12 * (((6 : ℝ) : ℂ) * (hE0 1 - hBp 1)))
          by rw [map_neg]; push_cast; ring,
        hunit_im x12 _ _ norm_xi12, hmul_im]; linarith [hI₀']
    · have hmj_eq : mj = mk + 1 := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inr (Or.inr ⟨hd11, rfl, Or.inl rfl⟩))).2.2, ?_⟩
      rw [if_pos rfl, hdbl1, hdbl2, hmj_eq, pow_succ, mul_assoc,
        hunit_im _ _ _ (hpow_n mk), hd0_val.2.2.2, hd1_val.2.2.1,
        show starRingEnd ℂ (x12 * -starRingEnd ℂ wC) *
            (6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1))) =
          -(starRingEnd ℂ (x12 * starRingEnd ℂ wC) *
            (x12 * (((6 : ℝ) : ℂ) * starRingEnd ℂ (hE0 1 - hBp 1))))
          by rw [mul_neg, map_neg]; push_cast; ring,
        Complex.neg_im, hunit_im x12 _ _ norm_xi12, hmul_im, hconj_im]; linarith [hI₀']
    · have hmj_eq : mj = mk + 1 := by omega
      refine ⟨(hbl_eq _ _).mpr ((hbc _ _).mpr (Or.inr (Or.inr ⟨hd11, rfl, Or.inr rfl⟩))).2.2, ?_⟩
      rw [if_neg Bool.false_ne_true, hdbl1, hdbl2, hmj_eq, pow_succ, mul_assoc,
        hunit_im _ _ _ (hpow_n mk), hd0_val.2.2.2, hd1_val.2.2.2,
        show starRingEnd ℂ (x12 * -starRingEnd ℂ wC) *
            (-6 * (x12 * starRingEnd ℂ (hE0 1 - hBp 1))) =
          starRingEnd ℂ (x12 * starRingEnd ℂ wC) *
            (x12 * (((6 : ℝ) : ℂ) * starRingEnd ℂ (hE0 1 - hBp 1)))
          by rw [mul_neg, map_neg]; push_cast; ring,
        hunit_im x12 _ _ norm_xi12, hmul_im, hconj_im]; linarith [hI₀']
  by_cases hd0 : d = 0
  · have hm_eq : mj = mk := by omega
    obtain ⟨S1, hS1, hT1, hV1⟩ := single_crossing_package hb j k ((1 + u₀) / 6) (v₀ / 6) 1 0 true
      (hlog0 _ _ (Or.inl ⟨rfl, rfl⟩)).1 (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).1
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)).1
      (hlog0 _ _ (Or.inl ⟨rfl, rfl⟩)).2 (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).2.1
      le_rfl (by omega) (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).2.2
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)).2
    obtain ⟨S2, hS2, hT2, hV2⟩ :=
      single_crossing_package hb j k ((1 + u₀) / 6) ((3 - v₀) / 6) 1 1 false
      (hlog0 _ _ (Or.inl ⟨rfl, rfl⟩)).1 (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩)).1
      (hlog0 _ _ (Or.inl ⟨rfl, rfl⟩)).2 (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).2.1
      le_rfl le_rfl (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).2.2
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩)).2
    obtain ⟨S3, hS3, hT3, hV3⟩ :=
      single_crossing_package hb j k ((4 + u₀) / 6) ((3 + v₀) / 6) 0 1 false
      (hlog0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
      (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).1
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)).1
      (hlog0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))).2
      (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).2.1
      (by omega) le_rfl (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).2.2
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)).2
    obtain ⟨S4, hS4, hT4, hV4⟩ :=
      single_crossing_package hb j k ((4 + u₀) / 6) ((6 - v₀) / 6) 0 0 true
      (hlog0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
      (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).1
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩)).1
      (hlog0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))).2
      (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).2.1
      (by omega) (by omega) (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).2.2
      (hb_im _ _ _ (Or.inl ⟨hd0, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩)).2
    refine ⟨Γ₂', (S1 ∪ S2) ∪ (S3 ∪ S4), hhom, fun p => ?_, fun p hp => ?_, ?_⟩
    · dsimp only [Γ₁, Γ₂', aj] at hbl_eq ⊢; simp only [Finset.mem_union, hS1, hS2, hS3, hS4, hbl_eq]
      constructor
      · rintro ((h | h) | (h | h))
        · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
          have hc := (hbc p.1.1 p.2.1).mpr (Or.inl ⟨hd0, Or.inl ⟨hs, Or.inl ht⟩⟩)
          exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
        · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
          have hc := (hbc p.1.1 p.2.1).mpr (Or.inl ⟨hd0, Or.inl ⟨hs, Or.inr ht⟩⟩)
          exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
        · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
          have hc := (hbc p.1.1 p.2.1).mpr (Or.inl ⟨hd0, Or.inr ⟨hs, Or.inl ht⟩⟩)
          exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
        · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
          have hc := (hbc p.1.1 p.2.1).mpr (Or.inl ⟨hd0, Or.inr ⟨hs, Or.inr ht⟩⟩)
          exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
      · rintro ⟨hs, hθ, ht, hψ, hb0, hf⟩
        rcases (hbc p.1.1 p.2.1).mp ⟨hs, ht, hb0⟩ with
          ⟨_, ⟨hs', ht' | ht'⟩ | ⟨hs', ht' | ht'⟩⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (Or.inl ⟨hs', ht', hθ, hψ, hf⟩)
        · exact Or.inl (Or.inr ⟨hs', ht', hθ, hψ, hf⟩)
        · exact Or.inr (Or.inl ⟨hs', ht', hθ, hψ, hf⟩)
        · exact Or.inr (Or.inr ⟨hs', ht', hθ, hψ, hf⟩)
        · omega
        · omega
    · simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | (h | h)
      · exact hT1 p h
      · exact hT2 p h
      · exact hT3 p h
      · exact hT4 p h
    · have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := ((hS1 p).mp h1).2.1; have c := ((hS2 p).mp h2).2.1; linarith [hv₀.1, hv₀.2]
      have d34 : Disjoint S3 S4 := Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := ((hS3 p).mp h1).2.1; have c := ((hS4 p).mp h2).2.1; linarith [hv₀.1, hv₀.2]
      have d1234 : Disjoint (S1 ∪ S2) (S3 ∪ S4) := Finset.disjoint_left.mpr fun p h1 h2 => by
        have a : p.1.1 = (1 + u₀) / 6 := by
          rcases Finset.mem_union.mp h1 with h | h
          · exact ((hS1 p).mp h).1
          · exact ((hS2 p).mp h).1
        have c : p.1.1 = (4 + u₀) / 6 := by
          rcases Finset.mem_union.mp h2 with h | h
          · exact ((hS3 p).mp h).1
          · exact ((hS4 p).mp h).1
        linarith
      rw [Finset.sum_union d1234, Finset.sum_union d12, Finset.sum_union d34, hV1, hV2, hV3, hV4]
      change _ = g20 j k; unfold g20
      change _ = if mj = mk then _ else _
      rw [if_pos hm_eq]
      rcases (show aj = 0 ∨ aj = 1 by omega) with ha | ha <;>
        rcases (show ak = 0 ∨ ak = 1 by omega) with hc | hc <;>
        simp [aj, ak, ha, hc]
  · by_cases hd1 : d = 1
    · have hm_eq : mj + 1 = mk := by omega
      obtain ⟨S1, hS1, hT1, hV1⟩ := single_crossing_package hb j k ((5 - u₀) / 6) (v₀ / 6) 1 0 false
        (hlog0 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
        (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).1
        (hb_im _ _ _ (Or.inr (Or.inl ⟨hd1, rfl, Or.inl ⟨rfl, rfl⟩⟩))).1
        (hlog0 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2
        (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).2.1
        le_rfl (by omega) (hlog1 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)).2.2
        (hb_im _ _ _ (Or.inr (Or.inl ⟨hd1, rfl, Or.inl ⟨rfl, rfl⟩⟩))).2
      obtain ⟨S2, hS2, hT2, hV2⟩ :=
        single_crossing_package hb j k ((5 - u₀) / 6) ((3 - v₀) / 6) 1 1 true
        (hlog0 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).1
        (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1
        (hb_im _ _ _ (Or.inr (Or.inl ⟨hd1, rfl, Or.inr ⟨rfl, rfl⟩⟩))).1
        (hlog0 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).2
        (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).2.1
        le_rfl le_rfl (hlog1 _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).2.2
        (hb_im _ _ _ (Or.inr (Or.inl ⟨hd1, rfl, Or.inr ⟨rfl, rfl⟩⟩))).2
      refine ⟨Γ₂', S1 ∪ S2, hhom, fun p => ?_, fun p hp => ?_, ?_⟩
      · dsimp only [Γ₁, Γ₂', aj] at hbl_eq ⊢; simp only [Finset.mem_union, hS1, hS2, hbl_eq]
        constructor
        · rintro (h | h)
          · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
            have hc := (hbc p.1.1 p.2.1).mpr (Or.inr (Or.inl ⟨hd1, hs, Or.inl ht⟩))
            exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
          · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
            have hc := (hbc p.1.1 p.2.1).mpr (Or.inr (Or.inl ⟨hd1, hs, Or.inr ht⟩))
            exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
        · rintro ⟨hs, hθ, ht, hψ, hb0, hf⟩
          rcases (hbc p.1.1 p.2.1).mp ⟨hs, ht, hb0⟩ with
            ⟨h0, _⟩ | ⟨_, hs', ht' | ht'⟩ | ⟨h0, _⟩
          · omega
          · exact Or.inl ⟨hs', ht', hθ, hψ, hf⟩
          · exact Or.inr ⟨hs', ht', hθ, hψ, hf⟩
          · omega
      · rcases Finset.mem_union.mp hp with h | h; exact hT1 p h; exact hT2 p h
      · have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
          have a := ((hS1 p).mp h1).2.1; have c := ((hS2 p).mp h2).2.1; linarith [hv₀.1, hv₀.2]
        rw [Finset.sum_union d12, hV1, hV2]
        unfold g20; simp only [show ¬(j.1 / 2 = k.1 / 2) by omega,
          show j.1 / 2 + 1 = k.1 / 2 from hm_eq, ↓reduceIte]
        rcases (show aj = 0 ∨ aj = 1 by omega) with ha | ha <;>
          rcases (show ak = 0 ∨ ak = 1 by omega) with hc | hc <;>
          simp [aj, ak, ha, hc]
    · by_cases hd11 : d = 11
      · have hm_eq : mk + 1 = mj := by omega
        obtain ⟨S1, hS1, hT1, hV1⟩ :=
          single_crossing_package hb j k ((2 - u₀) / 6) ((3 + v₀) / 6) 0 1 true
          (hlog0 _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
          (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).1
          (hb_im _ _ _ (Or.inr (Or.inr ⟨hd11, rfl, Or.inl ⟨rfl, rfl⟩⟩))).1
          (hlog0 _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).2
          (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).2.1
          (by omega) le_rfl (hlog1 _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).2.2
          (hb_im _ _ _ (Or.inr (Or.inr ⟨hd11, rfl, Or.inl ⟨rfl, rfl⟩⟩))).2
        obtain ⟨S2, hS2, hT2, hV2⟩ :=
          single_crossing_package hb j k ((2 - u₀) / 6) ((6 - v₀) / 6) 0 0 false
          (hlog0 _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).1
          (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).1
          (hb_im _ _ _ (Or.inr (Or.inr ⟨hd11, rfl, Or.inr ⟨rfl, rfl⟩⟩))).1
          (hlog0 _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).2
          (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).2.1
          (by omega) (by omega) (hlog1 _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).2.2
          (hb_im _ _ _ (Or.inr (Or.inr ⟨hd11, rfl, Or.inr ⟨rfl, rfl⟩⟩))).2
        refine ⟨Γ₂', S1 ∪ S2, hhom, fun p => ?_, fun p hp => ?_, ?_⟩
        · dsimp only [Γ₁, Γ₂', aj] at hbl_eq ⊢; simp only [Finset.mem_union, hS1, hS2, hbl_eq]
          constructor
          · rintro (h | h)
            · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
              have hc := (hbc p.1.1 p.2.1).mpr (Or.inr (Or.inr ⟨hd11, hs, Or.inl ht⟩))
              exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
            · rcases h with ⟨hs, ht, hθ, hψ, hf⟩
              have hc := (hbc p.1.1 p.2.1).mpr (Or.inr (Or.inr ⟨hd11, hs, Or.inr ht⟩))
              exact ⟨hc.1, hθ, hc.2.1, hψ, hc.2.2, hf⟩
          · rintro ⟨hs, hθ, ht, hψ, hb0, hf⟩
            rcases (hbc p.1.1 p.2.1).mp ⟨hs, ht, hb0⟩ with
              ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hs', ht' | ht'⟩
            · omega
            · omega
            · exact Or.inl ⟨hs', ht', hθ, hψ, hf⟩
            · exact Or.inr ⟨hs', ht', hθ, hψ, hf⟩
        · rcases Finset.mem_union.mp hp with h | h; exact hT1 p h; exact hT2 p h
        · have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
            have a := ((hS1 p).mp h1).2.1; have c := ((hS2 p).mp h2).2.1; linarith [hv₀.1, hv₀.2]
          rw [Finset.sum_union d12, hV1, hV2]
          unfold g20; simp only [show ¬(j.1 / 2 = k.1 / 2) by omega,
            show ¬(j.1 / 2 + 1 = k.1 / 2) by omega,
            show k.1 / 2 + 1 = j.1 / 2 from hm_eq, ↓reduceIte]
          rcases (show aj = 0 ∨ aj = 1 by omega) with ha | ha <;>
            rcases (show ak = 0 ∨ ak = 1 by omega) with hc | hc <;>
            simp [aj, ak, ha, hc]
      · refine ⟨Γ₂', ∅, hhom, fun p => ?_, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
        · dsimp only [Γ₁, Γ₂', aj] at hbl_eq ⊢; simp only [Finset.notMem_empty, false_iff, hbl_eq,
            not_and]
          intro hs _ ht _ hb0 _
          rcases (hbc p.1.1 p.2.1).mp ⟨hs, ht, hb0⟩ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · rw [Finset.sum_empty]; unfold g20
          simp [show ¬(j.1 / 2 = k.1 / 2) by omega, show ¬(j.1 / 2 + 1 = k.1 / 2) by omega,
            show ¬(k.1 / 2 + 1 = j.1 / 2) by omega]

private noncomputable def buildMarkedFamily (r₁ : ℝ) (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ bR0 / 4)
    (hmem : ∀ b ∈ Metric.ball (0 : ℂ) r₁,
      lPer (pBase 0 b) (pBase 1 b) ∈ periodDomain k3Q fVec)
    (hinj : ∀ b₁ ∈ Metric.ball (0 : ℂ) r₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) r₁, ∀ c : ℂ,
      (lPer (pBase 0 b₁) (pBase 1 b₁)).1 =
        c • (lPer (pBase 0 b₂) (pBase 1 b₂)).1 → b₁ = b₂) :
    MarkedEllipticK3Family where
  Q := k3Q
  f := fVec
  s := sVec
  transBasis := tVec
  lattice_k3 := k3Q_isK3LatticeForm
  fiber_isotropic := fVec_primitiveIsotropic
  section_self := sVec_self
  fiber_section := fVec_sVec
  trans_perp_fiber := tVec_perp_f
  trans_perp_section := tVec_perp_s
  marking_unimodular := std_marking_unimodular
  base := Metric.ball (0 : ℂ) r₁
  base_open := Metric.isOpen_ball
  base_nonempty := ⟨0, Metric.mem_ball_self hr₁_pos⟩
  surface := k3S
  g2_holo := fun m => by
    have hlt : ∀ b ∈ Metric.ball (0 : ℂ) r₁, ‖b‖ < bR0 := fun b hb =>
      lt_trans (by simpa using hb) (by linarith [baseRad0_pos])
    by_cases hm : m = 0
    · subst hm
      exact ((differentiableOn_id.const_mul (-3 : ℂ)).congr fun b hb => by
        simp [k3S, k3G2, clampBase_eq (hlt b hb)])
    · exact (differentiableOn_const (0 : ℂ)).congr fun b _ => by
        simp [k3S, k3G2, Polynomial.coeff_C, hm]
  g3_holo := fun m => differentiableOn_const (k3G3.coeff m)
  cycles := k3C
  cycles_base_cont := fun k => by
    have hl : ContinuousOn (hLp 0) (Icc 0 1) :=
      homLoop0_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    exact continuousOn_const.mul (hl.comp continuousOn_snd fun _ hp => hp.2)
  cycles_fiber_cont := fun k => by
    have hlt : ∀ b ∈ Metric.ball (0 : ℂ) r₁, ‖b‖ < bR0 := fun b hb =>
      lt_trans (by simpa using hb) (by linarith [baseRad0_pos])
    let cSh : ℂ := I * ((2 * pi * ((k.1 % 2 : ℕ) : ℝ) : ℝ) : ℂ)
    let D := Metric.ball (0 : ℂ) r₁ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi))
    have hlq : ContinuousOn (hLog 0) (Icc 0 1) :=
      homLogNegC0_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    let gMap : ℂ × ℝ × ℝ → ℂ × ℂ × ℝ × ℝ := fun p =>
      (p.1, hLog 0 p.2.1 + cSh, 0, p.2.2)
    have hg : ContinuousOn gMap D :=
      continuousOn_fst.prodMk
        (((hlq.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hp => hp.2.1).add
          (continuousOn_const (c := cSh))).prodMk
          ((continuousOn_const (c := (0 : ℝ))).prodMk
            (continuous_snd.comp continuous_snd).continuousOn))
    refine (ContinuousOn.comp cardanoFiber_joint_cont hg fun p hp => ?_).congr fun p hp => ?_
    · refine ⟨hlt p.1 hp.1, ?_, by norm_num⟩
      rw [Complex.exp_add, show cSh = ((k.1 % 2 : ℕ) : ℂ) * (2 * pi * I) by
          dsimp [cSh]; push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
        homLogNegC0_exp ⟨le_rfl, zero_le_one⟩ hp.2.1]
      exact homLoop0_one_sub_pow12_norm ⟨le_rfl, zero_le_one⟩ hp.2.1
    · change cFib (clB p.1) (hLog 0 p.2.1) (k.1 % 2) 0 p.2.2 = _
      rw [clampBase_eq (hlt p.1 hp.1), cardanoFiber_shift]; rfl
  cycles_intersection := fun b hb j k => by
    rw [tVec_pairing j k]
    exact k3Cycle_hasTransverseIntersection
      (lt_trans (by simpa using hb) (by linarith [baseRad0_pos])) j k
  period := fun b => lPer (pBase 0 b) (pBase 1 b)
  period_mem := hmem
  period_holo :=
    liftPeriod_differentiableOn
      (fun b hb => (pBase_hasDerivAt 0 (lt_trans (by simpa using hb)
        (by linarith [baseRad0_pos]))).differentiableAt.differentiableWithinAt)
      (fun b hb => (pBase_hasDerivAt 1 (lt_trans (by simpa using hb)
        (by linarith [baseRad0_pos]))).differentiableAt.differentiableWithinAt)
  period_proj_inj := hinj
  period_section := fun b _ => liftPeriod_inner_s (pBase 0 b) (pBase 1 b)
  period_cycles := fun b hb k => by
    have hlt : ‖b‖ < bR0 := lt_trans (by simpa using hb) (by linarith [baseRad0_pos])
    rw [liftPeriod_inner_t, k3Cycle_period_eq hlt k]
    rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with hk | hk <;> simp [hk]

private noncomputable def vPhi (s : ℝ) : ℝ := Real.arccos (-s) / 3

private noncomputable def vE1 (s : ℝ) : ℝ := 2 * Real.cos (vPhi s + 2 * pi / 3)
private noncomputable def vE2 (s : ℝ) : ℝ := 2 * Real.cos (vPhi s - 2 * pi / 3)
private noncomputable def vE3 (s : ℝ) : ℝ := 2 * Real.cos (vPhi s)

private lemma vRoots_cubic {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (u : ℝ) :
    (u - vE1 s) * (u - vE2 s) * (u - vE3 s) = u ^ 3 - 3 * u + 2 * s := by
  have hns : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc3 : Real.cos (3 * vPhi s) = -s := by
    rw [vPhi, show 3 * (Real.arccos (-s) / 3) = Real.arccos (-s) by ring,
      Real.cos_arccos hns.1 hns.2]
  have hcos3 := Real.cos_three_mul (vPhi s)
  rw [hc3] at hcos3
  have hc2 : Real.cos (2 * pi / 3) = -(1 / 2) := by
    rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * pi / 3) = sqrt 3 / 2 := by
    rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have h1 : vE1 s = -Real.cos (vPhi s) - sqrt 3 * Real.sin (vPhi s) := by
    rw [vE1, Real.cos_add, hc2, hs2]; ring
  have h2 : vE2 s = -Real.cos (vPhi s) + sqrt 3 * Real.sin (vPhi s) := by
    rw [vE2, Real.cos_sub, hc2, hs2]; ring
  have hsc := Real.sin_sq_add_cos_sq (vPhi s)
  have hs3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h1, h2, vE3]
  set c := Real.cos (vPhi s)
  set sn := Real.sin (vPhi s)
  calc (u - (-c - sqrt 3 * sn)) * (u - (-c + sqrt 3 * sn)) * (u - 2 * c)
      = u ^ 3 - (3 * c ^ 2 + sqrt 3 ^ 2 * sn ^ 2) * u +
          2 * c * (sqrt 3 ^ 2 * sn ^ 2 - c ^ 2) := by ring
    _ = u ^ 3 - 3 * (sn ^ 2 + c ^ 2) * u +
          2 * (3 * c * (sn ^ 2 + c ^ 2) - 4 * c ^ 3) := by rw [hs3]; ring
    _ = u ^ 3 - 3 * u + 2 * s := by rw [hsc]; linarith [hcos3]

private lemma vRoots_order {s : ℝ} (_ : s ∈ Icc (-1 : ℝ) 1) :
    -2 ≤ vE1 s ∧ vE1 s ≤ vE2 s ∧ vE2 s ≤ vE3 s ∧ vE3 s ≤ 2 ∧
    (s ∈ Ioo (-1 : ℝ) 1 → vE1 s < vE2 s ∧ vE2 s < vE3 s) := by
  have hphi : vPhi s ∈ Icc (0 : ℝ) (pi / 3) := by
    unfold vPhi
    exact ⟨div_nonneg (Real.arccos_nonneg (-s)) (by norm_num),
      by have := Real.arccos_le_pi (-s); linarith⟩
  have hc2 : Real.cos (2 * pi / 3) = -(1 / 2) := by
    rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * pi / 3) = sqrt 3 / 2 := by
    rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hd12 : vE2 s - vE1 s = 2 * sqrt 3 * Real.sin (vPhi s) := by
    rw [vE1, vE2, Real.cos_add, Real.cos_sub, hc2, hs2]; ring
  have hd23 : vE3 s - vE2 s = 2 * sqrt 3 * Real.sin (pi / 3 - vPhi s) := by
    rw [vE3, vE2, Real.cos_sub, Real.sin_sub, hc2, hs2,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    have h3 : sqrt 3 * sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -Real.cos (vPhi s) * h3
  have hs3 : 0 < sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsn1 : 0 ≤ Real.sin (vPhi s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hphi.1 (by linarith [hphi.2, Real.pi_pos])
  have hsn2 : 0 ≤ Real.sin (pi / 3 - vPhi s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hphi.2]) (by linarith [hphi.1, Real.pi_pos])
  refine ⟨by rw [vE1]; linarith [Real.neg_one_le_cos (vPhi s + 2 * pi / 3)],
    by nlinarith, by nlinarith,
    by rw [vE3]; linarith [Real.cos_le_one (vPhi s)], fun hso => ?_⟩
  have hpo : vPhi s ∈ Ioo (0 : ℝ) (pi / 3) := by
    unfold vPhi
    have h1 : 0 < Real.arccos (-s) :=
      Real.arccos_pos.mpr (by linarith [hso.1])
    have h2 : Real.arccos (-s) < pi :=
      Real.arccos_lt_pi.mpr (by linarith [hso.2])
    exact ⟨by linarith, by linarith⟩
  have hp1 : 0 < Real.sin (vPhi s) :=
    Real.sin_pos_of_pos_of_lt_pi hpo.1 (by linarith [hpo.2, Real.pi_pos])
  have hp2 : 0 < Real.sin (pi / 3 - vPhi s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hpo.2]) (by linarith [hpo.1, Real.pi_pos])
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def vU (s θ : ℝ) : ℝ :=
  (vE1 s + vE2 s) / 2 + (vE2 s - vE1 s) / 2 * Real.cos θ

private noncomputable def vV (s θ : ℝ) : ℝ :=
  -((vE2 s - vE1 s) / 2) * Real.sin θ * sqrt (vE3 s - vU s θ)

private lemma vE3_sub_vU_bounds {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (θ : ℝ) :
    0 ≤ vE3 s - vU s θ ∧ vE3 s - vU s θ ≤ 4 ∧
    (s ∈ Ioo (-1 : ℝ) 1 → 0 < vE3 s - vU s θ) := by
  rcases vRoots_order hs with ⟨h1, h12, h23, h3, hopen⟩
  have hc := Real.abs_cos_le_one θ
  have hc1 := (abs_le.mp hc).1
  have hc2 := (abs_le.mp hc).2
  have hu_lo : vE1 s ≤ vU s θ := by unfold vU; nlinarith
  have hu_hi : vU s θ ≤ vE2 s := by unfold vU; nlinarith
  exact ⟨by linarith, by linarith, fun hso => by linarith [(hopen hso).2]⟩

private lemma vUV_on_cubic {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (θ : ℝ) :
    (vV s θ) ^ 2 = (vU s θ) ^ 3 - 3 * (vU s θ) + 2 * s := by
  have hnn := (vE3_sub_vU_bounds hs θ).1
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq θ
  calc (vV s θ) ^ 2
      = ((vE2 s - vE1 s) / 2) ^ 2 * Real.sin θ ^ 2 * (sqrt (vE3 s - vU s θ)) ^ 2 := by
          unfold vV; ring
    _ = (vU s θ - vE1 s) * (vU s θ - vE2 s) * (vU s θ - vE3 s) := by
          rw [Real.sq_sqrt hnn, hsc]; unfold vU; ring
    _ = (vU s θ) ^ 3 - 3 * (vU s θ) + 2 * s := vRoots_cubic hs (vU s θ)

private noncomputable def vKer (σ θ : ℝ) : ℝ :=
  1 / (2 * sqrt (vE3 (2 * σ - 1) - vU (2 * σ - 1) θ))

private noncomputable def vWt (σ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * pi), vKer σ θ

private lemma vKer_dom_bound : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * pi),
    ‖Function.uncurry vKer p‖ ≤
      (4 * (1 - p.1) ^ (-(1 : ℝ) / 8)) *
        ((min (p.2 / 4) ((2 * pi - p.2) / 4)) ^ (-(3 : ℝ) / 4)) := by
  let U0 : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 (2 * pi)
  let g1 : ℝ → ℝ := fun σ => 4 * (1 - σ) ^ (-(1 : ℝ) / 8)
  let g2 : ℝ → ℝ := fun θ => (min (θ / 4) ((2 * pi - θ) / 4)) ^ (-(3 : ℝ) / 4)
  have hp_bd : ∀ p ∈ U0, ‖Function.uncurry vKer p‖ ≤ g1 p.1 * g2 p.2 := by
    rintro ⟨σ, θ⟩ ⟨hσ, hθ⟩
    set s := 2 * σ - 1
    have hs : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hσ.1, hσ.2], by
      linarith [hσ.1, hσ.2]⟩
    have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hpos := (vE3_sub_vU_bounds hsI θ).2.2 hs
    have hker_pos : 0 < vKer σ θ := by unfold vKer; positivity
    rw [Function.uncurry, Real.norm_of_nonneg hker_pos.le]
    set mθ : ℝ := min (θ / 4) ((2 * pi - θ) / 4)
    have hmθ_pos : 0 < mθ := lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
    have hsin_lb : mθ ≤ Real.sin (θ / 2) := by
      by_cases hle : θ ≤ pi
      · have h1 := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith [hθ.1])
          (show θ / 2 ≤ pi / 2 by linarith)
        have h2 : θ / 4 ≤ 2 / pi * (θ / 2) := by
          rw [div_mul_eq_mul_div, show 2 * (θ / 2) = θ by ring]
          exact div_le_div_of_nonneg_left hθ.1.le Real.pi_pos (le_of_lt Real.pi_lt_four)
        exact le_trans (min_le_left _ _) (le_trans h2 h1)
      · have h1 := Real.mul_le_sin (show 0 ≤ (2 * pi - θ) / 2 by linarith [hθ.2])
          (show (2 * pi - θ) / 2 ≤ pi / 2 by linarith)
        rw [show (2 * pi - θ) / 2 = pi - θ / 2 by ring, Real.sin_pi_sub] at h1
        have h2 : (2 * pi - θ) / 4 ≤ 2 / pi * ((2 * pi - θ) / 2) := by
          rw [div_mul_eq_mul_div, show 2 * ((2 * pi - θ) / 2) = 2 * pi - θ by ring]
          exact div_le_div_of_nonneg_left (by linarith [hθ.2]) Real.pi_pos
            (le_of_lt Real.pi_lt_four)
        rw [show pi - θ / 2 = (2 * pi - θ) / 2 by ring] at h1
        exact le_trans (min_le_right _ _) (le_trans h2 h1)
    have hmθ_le1 : mθ ≤ 1 := le_trans hsin_lb (Real.sin_le_one _)
    have hg1_ge1 : 1 ≤ (1 - σ) ^ (-(1 : ℝ) / 8) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-(1 : ℝ) / 8) := (Real.one_rpow _).symm
        _ ≤ (1 - σ) ^ (-(1 : ℝ) / 8) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [hσ.2]) (by linarith [hσ.1]) (by norm_num)
    have hg2_ge1 : 1 ≤ g2 θ := by
      calc (1 : ℝ) = (1 : ℝ) ^ (-(3 : ℝ) / 4) := (Real.one_rpow _).symm
        _ ≤ mθ ^ (-(3 : ℝ) / 4) := Real.rpow_le_rpow_of_nonpos hmθ_pos hmθ_le1 (by norm_num)
    have hc2 : Real.cos (2 * pi / 3) = -(1 / 2) := by
      rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs2 : Real.sin (2 * pi / 3) = sqrt 3 / 2 := by
      rw [show (2 * pi / 3 : ℝ) = pi - pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    have hd12 : vE2 s - vE1 s = 2 * sqrt 3 * Real.sin (vPhi s) := by
      rw [vE1, vE2, Real.cos_add, Real.cos_sub, hc2, hs2]; ring
    have hd23 : vE3 s - vE2 s = 2 * sqrt 3 * Real.sin (pi / 3 - vPhi s) := by
      rw [vE3, vE2, Real.cos_sub, Real.sin_sub, hc2, hs2,
        Real.sin_pi_div_three, Real.cos_pi_div_three]
      have h3 : sqrt 3 * sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination -Real.cos (vPhi s) * h3
    have hdiff : vE3 s - vU s θ =
        (vE3 s - vE2 s) + (vE2 s - vE1 s) * (Real.sin (θ / 2)) ^ 2 := by
      have hch : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 2)
        have h2 := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h1; linarith
      unfold vU
      calc vE3 s - ((vE1 s + vE2 s) / 2 + (vE2 s - vE1 s) / 2 * Real.cos θ)
          = (vE3 s - vE2 s) + (vE2 s - vE1 s) / 2 * (1 - Real.cos θ) := by ring
        _ = (vE3 s - vE2 s) + (vE2 s - vE1 s) * (Real.sin (θ / 2)) ^ 2 := by rw [hch]; ring
    by_cases hσ_half : σ ≤ 1 / 2
    ·
      have hphi_le : vPhi s ≤ pi / 6 := by
        unfold vPhi
        have : Real.arccos (-s) ≤ Real.arccos 0 :=
          Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.2], by
            linarith [hs.1]⟩ (by linarith)
        rw [Real.arccos_zero] at this; linarith
      have hphi_nn : 0 ≤ vPhi s := div_nonneg (Real.arccos_nonneg _) (by norm_num)
      have hsn_lb : (1 : ℝ) / 2 ≤ Real.sin (pi / 3 - vPhi s) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      have hs3 : (1 : ℝ) ≤ sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h1 : (1 : ℝ) ≤ vE3 s - vU s θ := by
        rw [hdiff]
        have hnn : 0 ≤ (vE2 s - vE1 s) * Real.sin (θ / 2) ^ 2 :=
          mul_nonneg (by linarith [(vRoots_order hsI).2.1]) (sq_nonneg _)
        nlinarith
      have hsq : (1 : ℝ) ≤ sqrt (vE3 s - vU s θ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      have hvk : vKer σ θ ≤ 1 := by
        unfold vKer; rw [div_le_one (by positivity)]; linarith
      exact le_trans hvk (by dsimp [g1]; nlinarith [hg1_ge1, hg2_ge1])
    ·
      have hphi_ge : pi / 6 ≤ vPhi s := by
        unfold vPhi
        have : Real.arccos 0 ≤ Real.arccos (-s) :=
          Real.strictAntiOn_arccos.antitoneOn ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by norm_num,
            by norm_num⟩ (by linarith)
        rw [Real.arccos_zero] at this; linarith
      have hphi_lt : vPhi s < pi / 3 := by
        unfold vPhi; linarith [Real.arccos_lt_pi.mpr (show -1 < -s by linarith [hs.2])]
      have hs3 : (1 : ℝ) ≤ sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hd12_lb : (1 : ℝ) ≤ vE2 s - vE1 s := by
        have hsn : (1 : ℝ) / 2 ≤ Real.sin (vPhi s) := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos]) hphi_ge
        nlinarith
      have hd23_lb : (1 - σ) / 4 ≤ vE3 s - vE2 s := by
        set ψ : ℝ := pi / 3 - vPhi s
        have hψ : 0 < ψ ∧ ψ ≤ pi / 6 := by dsimp [ψ]; exact ⟨by linarith, by linarith⟩
        have hcos3ψ : 1 - s = 1 - Real.cos (3 * ψ) := by
          have : 3 * ψ = pi - Real.arccos (-s) := by dsimp [ψ, vPhi]; ring
          rw [this, Real.cos_pi_sub, Real.cos_arccos (by linarith [hs.2]) (by linarith [hs.1])]
          ring
        have h1cos : 1 - Real.cos (3 * ψ) ≤ (3 * ψ) ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := 3 * ψ)]
        have hψ_le : ψ ≤ 1 := by linarith [hψ.2, Real.pi_lt_four]
        have h2σ : 2 * (1 - σ) ≤ 9 / 2 * ψ := by
          have : 2 * (1 - σ) = 1 - s := by dsimp [s]; ring
          nlinarith
        have hsinψ : 2 / pi * ψ ≤ Real.sin ψ :=
          Real.mul_le_sin hψ.1.le (by linarith [hψ.2, Real.pi_pos])
        have hhalf : ψ / 2 ≤ Real.sin ψ :=
          le_trans (by
            rw [show 2 / pi * ψ = ψ / (pi / 2) by field_simp]
            exact div_le_div_of_nonneg_left hψ.1.le (by linarith [Real.pi_pos])
              (by linarith [Real.pi_lt_four])) hsinψ
        nlinarith
      have hamgm : ((1 - σ) / 4) ^ ((1 : ℝ) / 4) * (mθ ^ 2) ^ ((3 : ℝ) / 4) ≤
          vE3 s - vU s θ := by
        have hA : 0 < (1 - σ) / 4 := by linarith [hσ.2]
        have hB : 0 < mθ ^ 2 := sq_pos_of_pos hmθ_pos
        have hgm := Real.geom_mean_le_arith_mean2_weighted
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (le_of_lt (show (0 : ℝ) < (1 - σ) / 4 from hA))
          (le_of_lt (show (0 : ℝ) < mθ ^ 2 from hB)) (by norm_num)
        have hB_le : mθ ^ 2 ≤ (vE2 s - vE1 s) * Real.sin (θ / 2) ^ 2 := by
          calc mθ ^ 2 = 1 * mθ ^ 2 := (one_mul _).symm
            _ ≤ (vE2 s - vE1 s) * Real.sin (θ / 2) ^ 2 :=
                mul_le_mul hd12_lb (pow_le_pow_left₀ hmθ_pos.le hsin_lb 2)
                  (sq_nonneg _) (by linarith)
        rw [hdiff]; linarith
      have hsq_lb : ((1 - σ) / 4) ^ ((1 : ℝ) / 8) * mθ ^ ((3 : ℝ) / 4) ≤
          sqrt (vE3 s - vU s θ) := by
        have h1 : 0 < (1 - σ) / 4 := by linarith [hσ.2]
        rw [Real.sqrt_eq_rpow]
        calc ((1 - σ) / 4) ^ ((1 : ℝ) / 8) * mθ ^ ((3 : ℝ) / 4)
            = (((1 - σ) / 4) ^ ((1 : ℝ) / 4) * (mθ ^ 2) ^ ((3 : ℝ) / 4)) ^ ((1 : ℝ) / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul h1.le, ← Real.rpow_natCast mθ 2,
                ← Real.rpow_mul hmθ_pos.le, ← Real.rpow_mul hmθ_pos.le]
              norm_num
          _ ≤ (vE3 s - vU s θ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hamgm (by norm_num)
      have h4_18 : (1 : ℝ) / 4 ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / 8) := by
        calc (1 : ℝ) / 4 = ((1 : ℝ) / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / 8) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      unfold vKer
      rw [div_le_iff₀ (by positivity)]
      dsimp [g1, g2]
      have hcancel1 : (1 - σ) ^ (-(1 : ℝ) / 8) * (1 - σ) ^ ((1 : ℝ) / 8) = 1 := by
        rw [← Real.rpow_add (by linarith [hσ.2])]; norm_num
      have hcancel2 : mθ ^ (-(3 : ℝ) / 4) * mθ ^ ((3 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hmθ_pos]; norm_num
      have hsplit18 : ((1 - σ) / 4) ^ ((1 : ℝ) / 8) =
          (1 - σ) ^ ((1 : ℝ) / 8) * ((1 : ℝ) / 4) ^ ((1 : ℝ) / 8) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by linarith [hσ.2]) (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)];
        simp only [one_div]
      calc (1 : ℝ) ≤ 2 := by norm_num
        _ = 8 * ((1 : ℝ) / 4) * ((1 - σ) ^ (-(1 : ℝ) / 8) * (1 - σ) ^ ((1 : ℝ) / 8)) *
              (mθ ^ (-(3 : ℝ) / 4) * mθ ^ ((3 : ℝ) / 4)) := by
              rw [hcancel1, hcancel2]; ring
        _ ≤ 8 * ((1 : ℝ) / 4) ^ ((1 : ℝ) / 8) *
              ((1 - σ) ^ (-(1 : ℝ) / 8) * (1 - σ) ^ ((1 : ℝ) / 8)) *
              (mθ ^ (-(3 : ℝ) / 4) * mθ ^ ((3 : ℝ) / 4)) := by
              have : 0 ≤ ((1 - σ) ^ (-(1 : ℝ) / 8) * (1 - σ) ^ ((1 : ℝ) / 8)) *
                  (mθ ^ (-(3 : ℝ) / 4) * mθ ^ ((3 : ℝ) / 4)) := by positivity
              nlinarith
        _ = 4 * (1 - σ) ^ (-(1 : ℝ) / 8) * mθ ^ (-(3 : ℝ) / 4) *
              (2 * (((1 - σ) / 4) ^ ((1 : ℝ) / 8) * mθ ^ ((3 : ℝ) / 4))) := by
              rw [hsplit18]; ring
        _ ≤ 4 * (1 - σ) ^ (-(1 : ℝ) / 8) * mθ ^ (-(3 : ℝ) / 4) *
              (2 * sqrt (vE3 s - vU s θ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hp_bd

private lemma vKer_integrable :
    IntegrableOn (Function.uncurry vKer)
      (Icc 0 1 ×ˢ Icc 0 (2 * pi)) volume := by
  let U0 := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * pi)
  have hU0_open : IsOpen U0 := isOpen_Ioo.prod isOpen_Ioo
  have hcont : ContinuousOn (Function.uncurry vKer) U0 := by
    have hphi : Continuous (fun p : ℝ × ℝ => vPhi (2 * p.1 - 1)) := by
      unfold vPhi; fun_prop
    have he1 : Continuous (fun p : ℝ × ℝ => vE1 (2 * p.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp (hphi.add continuous_const))
    have he2 : Continuous (fun p : ℝ × ℝ => vE2 (2 * p.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp (hphi.sub continuous_const))
    have he3 : Continuous (fun p : ℝ × ℝ => vE3 (2 * p.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp hphi)
    have hu : Continuous (fun p : ℝ × ℝ => vU (2 * p.1 - 1) p.2) :=
      ((he1.add he2).div_const 2).add
        (((he2.sub he1).div_const 2).mul (Real.continuous_cos.comp continuous_snd))
    refine continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_sqrt.comp (he3.sub hu)).continuousOn)
      fun ⟨σ, θ⟩ ⟨hσ, _⟩ => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr ?_))
    have h1 : 2 * σ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h2 : 2 * σ - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact (vE3_sub_vU_bounds h1 θ).2.2 h2
  let g1 : ℝ → ℝ := fun σ => 4 * (1 - σ) ^ (-(1 : ℝ) / 8)
  let g2 : ℝ → ℝ := fun θ => (min (θ / 4) ((2 * pi - θ) / 4)) ^ (-(3 : ℝ) / 4)
  have hp_bd : ∀ p ∈ U0, ‖Function.uncurry vKer p‖ ≤ g1 p.1 * g2 p.2 := vKer_dom_bound
  have hg1_int : IntegrableOn g1 (Ioo 0 1) volume := by
    have hi : IntervalIntegrable (fun σ : ℝ => (1 - σ) ^ (-(1 : ℝ) / 8))
        volume 0 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 8))
          volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (h1.comp_sub_left (c := (1 : ℝ))).symm
    exact (hi.const_mul 4).1.mono_set Set.Ioo_subset_Ioc_self
  have hg2_int : IntegrableOn g2 (Ioo 0 (2 * pi)) volume := by
    have hhalf1 : IntervalIntegrable (fun θ : ℝ => (θ / 4) ^ (-(3 : ℝ) / 4))
        volume 0 pi := by
      have hr : IntervalIntegrable (fun u : ℝ => ((4 : ℝ) ^ ((3 : ℝ) / 4)) * u ^ (-(3 : ℝ) / 4))
          volume 0 pi :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
      refine hr.congr fun x hx => ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hx
      have h4 : (x / 4) ^ (-(3 : ℝ) / 4) = x ^ (-(3 : ℝ) / 4) * ((4 : ℝ)⁻¹) ^ (-(3 : ℝ) / 4) := by
        rw [div_eq_mul_inv]; exact Real.mul_rpow hx.1.le (by norm_num)
      change (4 : ℝ) ^ ((3 : ℝ) / 4) * x ^ (-(3 : ℝ) / 4) = (x / 4) ^ (-(3 : ℝ) / 4)
      rw [h4, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring, mul_comm]
    have hhalf2 : IntervalIntegrable (fun θ : ℝ => ((2 * pi - θ) / 4) ^ (-(3 : ℝ) / 4))
        volume pi (2 * pi) := by
      have h4 := (hhalf1.comp_sub_left (c := 2 * pi)).symm
      simpa [show 2 * pi - pi = pi by ring] using h4
    have hmin_eq : ∀ θ ∈ Ioo (0 : ℝ) (2 * pi),
        g2 θ = if θ ≤ pi then (θ / 4) ^ (-(3 : ℝ) / 4)
               else ((2 * pi - θ) / 4) ^ (-(3 : ℝ) / 4) := fun θ _ => by
      dsimp [g2]; split_ifs with h
      · rw [min_eq_left (by linarith)]
      · rw [min_eq_right (by linarith)]
    have hi1 : IntervalIntegrable g2 volume 0 pi :=
      hhalf1.congr fun θ hθ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        rw [hmin_eq θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩, if_pos hθ.2]
    have hi2 : IntervalIntegrable g2 volume pi (2 * pi) :=
      hhalf2.congr fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        have hlt : θ < 2 * pi ∨ θ = 2 * pi := lt_or_eq_of_le hθ.2
        rcases hlt with hlt | rfl
        · rw [hmin_eq θ ⟨by linarith [hθ.1, Real.pi_pos], hlt⟩, if_neg (not_le.mpr hθ.1)]
        · dsimp [g2]; rw [min_eq_right (by linarith [Real.pi_pos])]
    exact (hi1.trans hi2).1.mono_set Set.Ioo_subset_Ioc_self
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => g1 p.1 * g2 p.2)
      U0 volume := by
    rw [IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
    exact hg1_int.mul_prod hg2_int
  have hint_U0 : IntegrableOn (Function.uncurry vKer) U0 volume :=
    hprod_int.mono' (hcont.aestronglyMeasurable hU0_open.measurableSet)
      ((ae_restrict_mem hU0_open.measurableSet).mono hp_bd)
  have hnull_bd : volume ((Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)) \ U0) = 0 := by
    have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)) \ U0 ⊆
        (({0, 1} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0, 2 * pi} : Set ℝ)) := by
      rintro ⟨σ, θ⟩ ⟨⟨hσ, hθ⟩, hn⟩
      by_cases h1 : σ ∈ Ioo 0 1
      · right; refine ⟨trivial, ?_⟩
        rcases eq_or_lt_of_le hθ.1 with rfl | a
        · simp
        · rcases eq_or_lt_of_le hθ.2 with rfl | b
          · simp
          · exact absurd ⟨h1, ⟨a, b⟩⟩ hn
      · left; refine ⟨?_, trivial⟩
        rcases eq_or_lt_of_le hσ.1 with rfl | a
        · simp
        · rcases eq_or_lt_of_le hσ.2 with rfl | b
          · simp
          · exact absurd ⟨a, b⟩ h1
    refine measure_mono_null hsub (MeasureTheory.measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      rw [((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      rw [((Set.finite_singleton (2 * pi)).insert 0).measure_zero volume, mul_zero]
  have hae_set : (U0 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)) :=
    ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr
            (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self),
            measure_empty],
       hnull_bd⟩
  exact hint_U0.congr_set_ae hae_set.symm

private lemma vWeight_props :
    IntervalIntegrable vWt volume 0 1 ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1, 1 ≤ vWt σ) := by
  have hint_prod : Integrable (Function.uncurry vKer)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod
        (volume.restrict (Icc (0 : ℝ) (2 * pi)))) := by
    simpa [IntegrableOn, Measure.volume_eq_prod,
      Measure.prod_restrict] using vKer_integrable
  have h1 := hint_prod.integral_prod_left
  have heq : ∀ σ : ℝ, vWt σ =
      ∫ θ, vKer σ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * pi))) := by
    intro σ; unfold vWt
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  refine ⟨⟨?_, by rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩, ?_⟩
  · exact (IntegrableOn.mono_set h1 Set.Ioc_subset_Icc_self).congr_fun (fun σ _ =>
      (heq σ).symm) measurableSet_Ioc
  · intro σ hσ
    have hs : 2 * σ - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hσ.1, hσ.2], by
      linarith [hσ.1, hσ.2]⟩
    have hsI : 2 * σ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hcont : Continuous (vKer σ) := by
      unfold vKer vU
      refine continuous_const.div (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.add
          (continuous_const.mul Real.continuous_cos))))) fun θ =>
        mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr
          ((vE3_sub_vU_bounds hsI θ).2.2 hs)))
    have hlb : ∀ θ ∈ Icc (0 : ℝ) (2 * pi), (1 : ℝ) / 4 ≤ vKer σ θ := fun θ _ => by
      have hb := vE3_sub_vU_bounds hsI θ
      have hsq : sqrt (vE3 (2 * σ - 1) - vU (2 * σ - 1) θ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hb.2.1]
      have hpos : 0 < sqrt (vE3 (2 * σ - 1) - vU (2 * σ - 1) θ) :=
        Real.sqrt_pos.mpr (hb.2.2 hs)
      unfold vKer; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hint := integral_mono_on (μ := volume) Real.two_pi_pos.le
      intervalIntegrable_const (hcont.intervalIntegrable _ _) hlb
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    unfold vWt; linarith [Real.pi_gt_three]

private noncomputable def cyB (b : ℂ) (σ : ℝ) : ℂ :=
  (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ ((1 : ℂ) / 12)

private noncomputable def cyF (b : ℂ) (σ θ : ℝ) : ℂ × ℂ :=
  (b ^ ((1 : ℂ) / 2) * ((vU (2 * σ - 1) θ : ℝ) : ℂ),
   b ^ ((3 : ℂ) / 4) * ((vV (2 * σ - 1) θ : ℝ) : ℂ))

private def rHD (r₁ : ℝ) : Set ℂ :=
  {b : ℂ | ‖b‖ < r₁ ∧ 0 < b.re}

private lemma cylBase_inner_near_one {r₁ : ℝ} (hr₁ : r₁ ≤ bR0 / 4)
    {b : ℂ} (hb : b ∈ rHD r₁) {σ : ℝ} (hσ : |2 * σ - 1| ≤ 2) :
    ‖2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)‖ ≤ (1 : ℝ) / 100 ∧
    (99 : ℝ) / 100 ≤ (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)).re ∧
    (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ∈ slitPlane ∧
    (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ≠ 0 := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr fun h0 => by
    have := hb.2; rw [h0, Complex.zero_re] at this; linarith
  have hb_lt1 : ‖b‖ ≤ (1 : ℝ) / 1000 :=
    le_trans hb.1.le (le_trans hr₁ (by unfold bR0; norm_num))
  have hpow : ‖b ^ ((3 : ℂ) / 2)‖ ≤ (1 : ℝ) / 1000 := by
    rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hb_pos), Complex.norm_exp,
      show (Complex.log b * ((3 : ℂ) / 2)).re = Real.log ‖b‖ * (3 / 2) by
        rw [show ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, mul_comm,
          Complex.re_ofReal_mul, Complex.log_re, mul_comm], ← Real.rpow_def_of_pos hb_pos]
    calc ‖b‖ ^ ((3 : ℝ) / 2) ≤ ‖b‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hb_pos (le_trans hb_lt1 (by norm_num)) (by norm_num)
      _ = ‖b‖ := Real.rpow_one _
      _ ≤ (1 : ℝ) / 1000 := hb_lt1
  have hn : ‖2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)‖ ≤ (1 : ℝ) / 100 := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [norm_nonneg (b ^ ((3 : ℂ) / 2)), abs_nonneg (2 * σ - 1)]
  have hre : (99 : ℝ) / 100 ≤ (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)).re := by
    have := le_trans (Complex.abs_re_le_norm _) hn
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp this).1]
  have hsl : (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  exact ⟨hn, hre, hsl, Complex.slitPlane_ne_zero hsl⟩

private lemma cpow_rhd_rules {b : ℂ} (hre : 0 < b.re) :
    b ∈ slitPlane ∧ b ≠ 0 ∧
    (b ^ ((1 : ℂ) / 2)) ^ 2 = b ∧
    (b ^ ((3 : ℂ) / 4)) ^ 2 = b ^ ((3 : ℂ) / 2) ∧
    (b ^ ((1 : ℂ) / 2)) ^ 3 = b ^ ((3 : ℂ) / 2) ∧
    (b ^ ((3 : ℂ) / 2)) ^ 2 = b ^ 3 ∧
    (b ^ ((1 : ℂ) / 2)) / (b ^ ((3 : ℂ) / 4)) * (b ^ ((3 : ℂ) / 2)) = b ^ ((5 : ℂ) / 4) := by
  have hsl : b ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hne : b ≠ 0 := Complex.slitPlane_ne_zero hsl
  refine ⟨hsl, hne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Complex.cpow_nat_mul, show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring,
      Complex.cpow_one]
  · rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  · rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  · rw [← Complex.cpow_nat_mul, show (2 : ℕ) * ((3 : ℂ) / 2) = (3 : ℕ) by push_cast; ring,
      Complex.cpow_natCast]
  · rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hne,
      ← Complex.cpow_add _ _ hne]
    congr 1; ring

private lemma cylBase_pow12 {b : ℂ} (σ : ℝ) :
    (cyB b σ) ^ 12 = 1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ) := by
  unfold cyB
  rw [← Complex.cpow_nat_mul, show (12 : ℕ) * ((1 : ℂ) / 12) = 1 by push_cast; ring,
    Complex.cpow_one]

private lemma cylBase_hasDerivAt {r₁ : ℝ} (hr₁ : r₁ ≤ bR0 / 4)
    {b : ℂ} (hb : b ∈ rHD r₁) {σ : ℝ} (hσ : |2 * σ - 1| ≤ 2) :
    HasDerivAt (cyB b)
      (((1 : ℂ) / 3) * b ^ ((3 : ℂ) / 2) *
        (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12)) σ := by
  rcases cylBase_inner_near_one hr₁ hb hσ with ⟨_, _, hsl, _⟩
  have hlin : HasDerivAt (fun x : ℝ =>
      (1 : ℂ) + 2 * b ^ ((3 : ℂ) / 2) * ((2 * x - 1 : ℝ) : ℂ))
      (4 * b ^ ((3 : ℂ) / 2)) σ := by
    have h1 := ((hasDerivAt_id' σ).const_mul 2).sub_const 1
    exact (((hasDerivAt_ofReal_comp h1).const_mul
      (2 * b ^ ((3 : ℂ) / 2))).const_add 1).congr_deriv (by push_cast; ring)
  refine (((Complex.hasStrictDerivAt_cpow_const hsl).hasDerivAt).comp σ hlin).congr_deriv ?_
  rw [show ((1 : ℂ) / 12) - 1 = -(11 : ℂ) / 12 by ring]; ring

private lemma cyl_holoFormPullback {r₁ : ℝ} (hr₁ : r₁ ≤ bR0 / 4)
    {b : ℂ} (hb : b ∈ rHD r₁) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    holoFormPullback (k3S b) (cyB b) (cyF b) σ θ =
      ((1 : ℂ) / 3) * b ^ ((5 : ℂ) / 4) *
        (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12) *
        ((vKer σ θ : ℝ) : ℂ) := by
  have hb0 : ‖b‖ < bR0 := lt_of_lt_of_le hb.1 (le_trans hr₁ (by linarith [baseRad0_pos]))
  rcases cpow_rhd_rules hb.2 with ⟨_, hb_ne, hb12_sq, _, _, _, hprod54⟩
  have hb12_ne : b ^ ((1 : ℂ) / 2) ≠ 0 := fun h0 => by
    rw [Complex.cpow_def_of_ne_zero hb_ne] at h0; exact Complex.exp_ne_zero _ h0
  have hb34_ne : b ^ ((3 : ℂ) / 4) ≠ 0 := fun h0 => by
    rw [Complex.cpow_def_of_ne_zero hb_ne] at h0; exact Complex.exp_ne_zero _ h0
  set s := 2 * σ - 1
  have hs : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hσ.1, hσ.2], by
    linarith [hσ.1, hσ.2]⟩
  have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have he3u : 0 < vE3 s - vU s θ := (vE3_sub_vU_bounds hsI θ).2.2 hs
  have hsq_pos : 0 < sqrt (vE3 s - vU s θ) := Real.sqrt_pos.mpr he3u
  have he12_pos : 0 < vE2 s - vE1 s := by linarith [((vRoots_order hsI).2.2.2.2 hs).1]
  have hdu : HasDerivAt (vU s) (-((vE2 s - vE1 s) / 2) * Real.sin θ) θ := by
    unfold vU
    exact (((Real.hasDerivAt_cos θ).const_mul ((vE2 s - vE1 s) / 2)).const_add
      ((vE1 s + vE2 s) / 2)).congr_deriv (by ring)
  have hsq_d : DifferentiableAt ℝ (fun u => sqrt (vE3 s - vU s u)) θ :=
    (hdu.differentiableAt.const_sub (vE3 s)).sqrt (ne_of_gt he3u)
  have hdv : HasDerivAt (vV s)
      ((-(vE2 s - vE1 s) / 2 * Real.cos θ) * sqrt (vE3 s - vU s θ) +
        (-(vE2 s - vE1 s) / 2 * Real.sin θ) * deriv (fun u => sqrt (vE3 s - vU s u)) θ) θ := by
    unfold vV
    have h1 := ((Real.hasDerivAt_sin θ).const_mul (-(vE2 s - vE1 s) / 2)).mul hsq_d.hasDerivAt
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => by
      dsimp [vV]; ring)).congr_deriv (by ring)
  have hdf : HasDerivAt (cyF b σ)
      (b ^ ((1 : ℂ) / 2) * ((-((vE2 s - vE1 s) / 2) * Real.sin θ : ℝ) : ℂ),
       b ^ ((3 : ℂ) / 4) * ((deriv (vV s) θ : ℝ) : ℂ)) θ :=
    ((hasDerivAt_ofReal_comp hdu).const_mul _).prodMk
      ((hasDerivAt_ofReal_comp hdv.differentiableAt.hasDerivAt).const_mul _)
  have hfc : fiberFormCoeff (k3S b) (cyB b σ) (cyF b σ θ)
      (deriv (cyF b σ) θ) =
      (b ^ ((1 : ℂ) / 2) / b ^ ((3 : ℂ) / 4)) * ((vKer σ θ : ℝ) : ℂ) := by
    rw [hdf.deriv]
    unfold fiberFormCoeff cyF
    dsimp only
    by_cases hsn : Real.sin θ ≠ 0
    · have hy_ne : b ^ ((3 : ℂ) / 4) * ((vV s θ : ℝ) : ℂ) ≠ 0 := by
        refine mul_ne_zero hb34_ne ?_
        unfold vV
        exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by
          linarith) hsn) (ne_of_gt hsq_pos))
      rw [if_pos hy_ne]
      unfold vV vKer
      have hsqc : ((sqrt (vE3 s - vU s θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hsq_pos
      have hsnc : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsn
      have hec : ((vE2 s - vE1 s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt he12_pos
      have hb34c : b ^ ((3 : ℂ) / 4) ≠ 0 := hb34_ne
      set d : ℂ := ((vE2 s - vE1 s : ℝ) : ℂ)
      set sn : ℂ := (Real.sin θ : ℂ)
      set q : ℂ := ((sqrt (vE3 s - vU s θ) : ℝ) : ℂ)
      have hn1 : ((-((vE2 s - vE1 s) / 2) * Real.sin θ : ℝ) : ℂ) = -(d * sn) / 2 := by
        dsimp [d, sn]; push_cast; ring
      have hn2 : ((-((vE2 s - vE1 s) / 2) * Real.sin θ * sqrt (vE3 s - vU s θ) : ℝ) : ℂ) =
          -(d * sn * q) / 2 := by dsimp [d, sn, q]; push_cast; ring
      have hn3 : ((1 / (2 * sqrt (vE3 s - vU s θ)) : ℝ) : ℂ) = 1 / (2 * q) := by
        dsimp [q]; push_cast; ring
      rw [hn1, hn2, hn3]; field_simp [hsqc, hsnc, hec, hb34c]
    · replace hsn := not_not.mp hsn
      have hy0 : ¬(b ^ ((3 : ℂ) / 4) * ((vV s θ : ℝ) : ℂ) ≠ 0) := by
        unfold vV; simp [hsn]
      rw [if_neg hy0, hdv.deriv, hsn]
      have hcsq : Real.cos θ ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq θ; rw [hsn] at this; linarith
      have hc_ne : (Real.cos θ : ℂ) ≠ 0 := fun h0 => by
        have : Real.cos θ = 0 := by exact_mod_cast h0
        rw [this] at hcsq; norm_num at hcsq
      have hg2 : (k3S b).g2.eval (cyB b σ) = -3 * b := by
        simp [k3S, k3G2, clampBase_eq hb0]
      have h3u : 3 * (vU s θ) ^ 2 - 3 =
          -(vE2 s - vE1 s) * Real.cos θ * (vE3 s - vU s θ) := by
        have c0 := vRoots_cubic hsI (vU s θ)
        have c1 := vRoots_cubic hsI (vU s θ + 1)
        have c2 := vRoots_cubic hsI (vU s θ - 1)
        have hder : 3 * (vU s θ) ^ 2 - 3 =
            (vU s θ - vE1 s) * (vU s θ - vE2 s) + (vU s θ - vE1 s) * (vU s θ - vE3 s) +
              (vU s θ - vE2 s) * (vU s θ - vE3 s) := by linarith
        rw [hder]
        have u1 : vU s θ - vE1 s = (vE2 s - vE1 s) / 2 * (1 + Real.cos θ) := by unfold vU; ring
        have u2 : vU s θ - vE2 s = (vE2 s - vE1 s) / 2 * (Real.cos θ - 1) := by unfold vU; ring
        have hcs1 : Real.cos θ = 1 ∨ Real.cos θ = -1 := sq_eq_one_iff.mp hcsq
        rcases hcs1 with hc1 | hc1 <;> rw [u1, u2, hc1] <;> nlinarith
      have hden : 3 * (b ^ ((1 : ℂ) / 2) * ((vU s θ : ℝ) : ℂ)) ^ 2 + -3 * b =
          b * (((-(vE2 s - vE1 s) * Real.cos θ * (sqrt (vE3 s - vU s θ)) ^ 2 : ℝ) : ℂ)) := by
        rw [mul_pow, hb12_sq, Real.sq_sqrt he3u.le, ← h3u]; push_cast; ring
      have hsqc : ((sqrt (vE3 s - vU s θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hsq_pos
      have hec : ((vE2 s - vE1 s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt he12_pos
      have hb_eq : b = (b ^ ((1 : ℂ) / 2)) ^ 2 := hb12_sq.symm
      rw [hg2, hden]; unfold vKer
      simp only [mul_zero, zero_mul, add_zero]
      have hb34_2 : (b ^ ((3 : ℂ) / 4)) ^ 2 = b ^ ((3 : ℂ) / 2) := by
        rw [← Complex.cpow_nat_mul, show (2 : ℕ) * ((3 : ℂ) / 4) = (3 : ℂ) / 2 by push_cast; ring]
      have hb12_3 : (b ^ ((1 : ℂ) / 2)) ^ 3 = b ^ ((3 : ℂ) / 2) := by
        rw [← Complex.cpow_nat_mul, show (3 : ℕ) * ((1 : ℂ) / 2) = (3 : ℂ) / 2 by push_cast; ring]
      have hbc : b ^ ((3 : ℂ) / 4) / b = b ^ ((1 : ℂ) / 2) / b ^ ((3 : ℂ) / 4) := by
        rw [div_eq_div_iff hb_ne hb34_ne]
        calc b ^ ((3 : ℂ) / 4) * b ^ ((3 : ℂ) / 4) = (b ^ ((3 : ℂ) / 4)) ^ 2 := (sq _).symm
          _ = (b ^ ((1 : ℂ) / 2)) ^ 3 := by rw [hb34_2, hb12_3]
          _ = b ^ ((1 : ℂ) / 2) * (b ^ ((1 : ℂ) / 2)) ^ 2 := by ring
          _ = b ^ ((1 : ℂ) / 2) * b := by rw [hb12_sq]
      have hc_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun hc0 => by
        rw [hc0] at hcsq; norm_num at hcsq
      have hd_ne : ((vE2 s - vE1 s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hsq_c : (sqrt (vE3 s - vU s θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
      have hsc : ((deriv (vV s) θ : ℝ) : ℂ) /
            (((-(vE2 s - vE1 s) * Real.cos θ * (sqrt (vE3 s - vU s θ)) ^ 2 : ℝ) : ℂ)) =
          ((1 : ℂ) / (2 * (sqrt (vE3 s - vU s θ) : ℂ))) := by
        have hdv_val : deriv (vV s) θ =
            (-(vE2 s - vE1 s) / 2) * Real.cos θ * sqrt (vE3 s - vU s θ) := by
          rw [hdv.deriv]; simp [hsn]
        rw [hdv_val]
        set d : ℂ := ((vE2 s - vE1 s : ℝ) : ℂ)
        set c : ℂ := (Real.cos θ : ℂ)
        set q : ℂ := (sqrt (vE3 s - vU s θ) : ℂ)
        have hnum : (((-(vE2 s - vE1 s) / 2) * Real.cos θ * sqrt (vE3 s - vU s θ) : ℝ) : ℂ) =
            -(d * c * q) / 2 := by dsimp [d, c, q]; push_cast; ring
        have hdn : ((-(vE2 s - vE1 s) * Real.cos θ * sqrt (vE3 s - vU s θ) ^ 2 : ℝ) : ℂ) =
            -(d * c * q ^ 2) := by dsimp [d, c, q]; push_cast; ring
        rw [hnum, hdn]; field_simp [hd_ne, hc_ne, hsq_c]
      have hdv_v : deriv (vV s) θ = -(vE2 s - vE1 s) / 2 * Real.cos θ * sqrt (vE3 s - vU s θ) := by
        rw [hdv.deriv]; simp [hsn]
      rw [mul_div_mul_comm, hbc, ← hdv_v, hsc]; push_cast; ring
  have hσ2 : |2 * σ - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hdb := (cylBase_hasDerivAt hr₁ hb hσ2).deriv
  unfold holoFormPullback
  rw [hfc, hdb]
  calc (b ^ ((1 : ℂ) / 2) / b ^ ((3 : ℂ) / 4)) * (vKer σ θ : ℂ) *
        (1 / 3 * b ^ ((3 : ℂ) / 2) *
          (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12))
      = 1 / 3 * (b ^ ((1 : ℂ) / 2) / b ^ ((3 : ℂ) / 4) * b ^ ((3 : ℂ) / 2)) *
          (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12) *
          (vKer σ θ : ℂ) := by ring
    _ = _ := by rw [hprod54]

private noncomputable def mkCyl {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hr₁ : r₁ ≤ bR0 / 4) (b : ℂ) : SingularFiberCylinder (k3S b) :=
  have build : ∀ w : ℂ, w ∈ rHD r₁ → SingularFiberCylinder (k3S w) := by
    intro w hw
    have hw0 : ‖w‖ < bR0 := lt_of_lt_of_le hw.1 (le_trans hr₁ (by linarith [baseRad0_pos]))
    have hci := cpow_rhd_rules hw.2
    have hw_ne := hci.2.1
    have hw12_sq := hci.2.2.1
    have hw34_sq := hci.2.2.2.1
    have hw12_cu := hci.2.2.2.2.1
    have hw32_sq := hci.2.2.2.2.2.1
    have hw32_ne : w ^ ((3 : ℂ) / 2) ≠ 0 := fun h0 => by
      rw [Complex.cpow_def_of_ne_zero hw_ne] at h0; exact Complex.exp_ne_zero _ h0
    refine
      { basePath := cyB w
        fiberMap := cyF w
        base_c1 := fun σ hσ => by
          have hlin : ContDiffAt ℝ 1 (fun x : ℝ =>
              (1 : ℂ) + 2 * w ^ ((3 : ℂ) / 2) * ((2 * x - 1 : ℝ) : ℂ)) σ :=
            contDiffAt_const.add (contDiffAt_const.mul
              (Complex.ofRealCLM.contDiff.contDiffAt.comp σ
                ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)))
          have hσ2 : |2 * σ - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
          rcases cylBase_inner_near_one hr₁ hw hσ2 with ⟨_, _, hsl, hne⟩
          have heq : cyB w =ᶠ[nhds σ] fun x =>
              Complex.exp (Complex.log (1 + 2 * w ^ ((3 : ℂ) / 2) * ((2 * x - 1 : ℝ) : ℂ)) *
                ((1 : ℂ) / 12)) := by
            filter_upwards [hlin.continuousAt.eventually_ne hne] with x hx
            exact Complex.cpow_def_of_ne_zero hx ((1 : ℂ) / 12)
          exact ((((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).contDiffAt.comp σ
            ((contDiffAt_real_clog hlin hsl).mul contDiffAt_const)).congr_of_eventuallyEq
              heq).contDiffWithinAt
        base_inj := fun σ₁ hσ₁ σ₂ hσ₂ heq => by
          have h12 := congrArg (· ^ 12) heq
          rw [cylBase_pow12, cylBase_pow12] at h12
          have h1 : ((2 * σ₁ - 1 : ℝ) : ℂ) = ((2 * σ₂ - 1 : ℝ) : ℂ) :=
            mul_left_cancel₀ (mul_ne_zero two_ne_zero hw32_ne) (add_left_cancel h12)
          have h2 : 2 * σ₁ - 1 = 2 * σ₂ - 1 := Complex.ofReal_injective h1
          linarith
        start_singular := by
          rw [k3Surface_singular_iff hw0, cylBase_pow12]
          norm_num; linear_combination 4 * hw32_sq
        end_singular := by
          rw [k3Surface_singular_iff hw0, cylBase_pow12]
          norm_num; linear_combination 4 * hw32_sq
        interior_smooth := fun σ hσ hsing => by
          rw [k3Surface_singular_iff hw0, cylBase_pow12] at hsing
          have h1 : (4 * (w ^ ((3 : ℂ) / 2)) ^ 2) * (((2 * σ - 1 : ℝ) : ℂ) ^ 2 - 1) = 0 := by
            linear_combination hsing - 4 * hw32_sq
          have h2 := (mul_eq_zero.mp h1).resolve_left
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw32_ne))
          have h3 : (2 * σ - 1) ^ 2 = 1 := by
            exact_mod_cast sub_eq_zero.mp h2
          nlinarith [hσ.1, hσ.2]
        fiber_cont := by
          have hphi : Continuous (fun p : ℝ × ℝ => vPhi (2 * p.1 - 1)) := by
            unfold vPhi; fun_prop
          have he1 : Continuous (fun p : ℝ × ℝ => vE1 (2 * p.1 - 1)) :=
            continuous_const.mul (Real.continuous_cos.comp (hphi.add continuous_const))
          have he2 : Continuous (fun p : ℝ × ℝ => vE2 (2 * p.1 - 1)) :=
            continuous_const.mul (Real.continuous_cos.comp (hphi.sub continuous_const))
          have he3 : Continuous (fun p : ℝ × ℝ => vE3 (2 * p.1 - 1)) :=
            continuous_const.mul (Real.continuous_cos.comp hphi)
          have hu : Continuous (fun p : ℝ × ℝ => vU (2 * p.1 - 1) p.2) :=
            ((he1.add he2).div_const 2).add
              (((he2.sub he1).div_const 2).mul (Real.continuous_cos.comp continuous_snd))
          have hv : Continuous (fun p : ℝ × ℝ => vV (2 * p.1 - 1) p.2) :=
            (((he2.sub he1).div_const 2).neg.mul (Real.continuous_sin.comp continuous_snd)).mul
              (Real.continuous_sqrt.comp (he3.sub hu))
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp hu)).prodMk
            (continuous_const.mul (Complex.continuous_ofReal.comp hv))).continuousOn
        fiber_closed := fun σ _ => by
          simp [cyF, vU, vV, Real.cos_two_pi, Real.sin_two_pi]
        on_fiber := fun σ hσ θ _ => by
          rw [k3Surface_onFiber_iff hw0, cylBase_pow12]
          dsimp [cyF]
          have hsI : 2 * σ - 1 ∈ Icc (-1 : ℝ) 1 :=
            ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.1, hσ.2]⟩
          have hcub := congrArg (Complex.ofReal : ℝ → ℂ) (vUV_on_cubic hsI θ)
          push_cast at hcub
          rw [mul_pow, hw34_sq, hcub, mul_pow, hw12_cu]
          have hbw : w * w ^ ((1 : ℂ) / 2) = w ^ ((3 : ℂ) / 2) := by
            calc w * w ^ ((1 : ℂ) / 2)
                = (w ^ ((1 : ℂ) / 2)) ^ 2 * w ^ ((1 : ℂ) / 2) := by rw [hw12_sq]
              _ = (w ^ ((1 : ℂ) / 2)) ^ 3 := by ring
              _ = w ^ ((3 : ℂ) / 2) := hw12_cu
          push_cast; linear_combination 3 * (vU (2 * σ - 1) θ : ℂ) * hbw
        fiber_c1 := fun ⟨σ, θ⟩ ⟨hσ, _⟩ => by
          have hs : -(2 * σ - 1) ∈ Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
          have hphi : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vPhi (2 * p.1 - 1)) (σ, θ) := by
            unfold vPhi
            exact (ContDiffAt.comp (σ,
              θ) (Real.contDiffAt_arccos hs.1.ne' hs.2.ne) (((contDiffAt_const.mul
                contDiffAt_fst).sub contDiffAt_const).neg)).div_const 3
          have he1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vE1 (2 * p.1 - 1)) (σ, θ) :=
            contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp (σ, θ)
              (hphi.add contDiffAt_const))
          have he2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vE2 (2 * p.1 - 1)) (σ, θ) :=
            contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp (σ, θ)
              (hphi.sub contDiffAt_const))
          have he3 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vE3 (2 * p.1 - 1)) (σ, θ) :=
            contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp (σ, θ) hphi)
          have hu : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vU (2 * p.1 - 1) p.2) (σ, θ) :=
            (((he1.add he2).div_const 2).add ((((he2.sub he1).div_const 2).mul
              (Real.contDiff_cos.contDiffAt.comp (σ, θ) contDiffAt_snd))))
          have hpos : 0 < vE3 (2 * σ - 1) - vU (2 * σ - 1) θ :=
            (vE3_sub_vU_bounds (s := 2 * σ - 1)
              ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ θ).2.2
              ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
          have hv : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => vV (2 * p.1 - 1) p.2) (σ, θ) :=
            ((((he2.sub he1).div_const 2).neg.mul
              (Real.contDiff_sin.contDiffAt.comp (σ, θ) contDiffAt_snd)).mul
              (ContDiffAt.sqrt (he3.sub hu) hpos.ne'))
          exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (σ,
            θ) hu)).prodMk
            (contDiffAt_const.mul
              (Complex.ofRealCLM.contDiff.contDiffAt.comp (σ, θ) hv))).contDiffWithinAt
        pullback_integrable := by
          let D := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)
          let U0 := Ioo (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi)
          let fac : ℝ → ℂ := fun σ =>
            ((1 : ℂ) / 3) * w ^ ((5 : ℂ) / 4) *
              (1 + 2 * w ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12)
          have hfac_cont : ContinuousOn fac (Icc 0 1) :=
            continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul
              (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
                continuous_const)).continuousOn)).cpow_const fun σ hσ =>
              (cylBase_inner_near_one (σ := σ) hr₁ hw (by
                rw [abs_le]; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)).2.2.1)
          obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfac_cont
          have hprod : IntegrableOn
              (fun p : ℝ × ℝ => fac p.1 * ((vKer p.1 p.2 : ℝ) : ℂ)) D volume := by
            have hvk_c : IntegrableOn
                (fun p : ℝ × ℝ => ((vKer p.1 p.2 : ℝ) : ℂ)) D volume :=
              Complex.ofRealCLM.integrable_comp vKer_integrable
            refine (vKer_integrable.const_mul (max Mf 0)).mono' ?_ ?_
            · exact ((hfac_cont.comp continuousOn_fst fun p hp => hp.1).aestronglyMeasurable
                (measurableSet_Icc.prod measurableSet_Icc)).mul hvk_c.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem
                (measurableSet_Icc.prod measurableSet_Icc)] with ⟨σ, θ⟩ ⟨hσ, _⟩
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold vKer; positivity)]
              exact mul_le_mul_of_nonneg_right
                (le_trans (hMf σ hσ) (le_max_left _ _)) (by unfold vKer; positivity)
          have hae : (fun p : ℝ × ℝ => fac p.1 * ((vKer p.1 p.2 : ℝ) : ℂ)) =ᵐ[
              volume.restrict D]
              Function.uncurry (holoFormPullback (k3S w) (cyB w) (cyF w)) := by
            have hnull : volume (({0, 1} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
              rw [Measure.volume_eq_prod, Measure.prod_prod]
              rw [((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume, zero_mul]
            exact eventuallyEq_iff_exists_mem.mpr (⟨(Icc 0 1 ×ˢ Icc 0 (2 * pi)) \ ({0, 1} ×ˢ univ),
              inter_mem (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
                (ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)), fun ⟨σ, θ⟩ ⟨⟨hσ, _⟩, hn⟩ => by
                  have hσo : σ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hσ.1 fun h => hn ⟨by simp [← h],
                    trivial⟩, lt_of_le_of_ne hσ.2 fun h => hn ⟨by simp [h], trivial⟩⟩
                  exact (cyl_holoFormPullback hr₁ hw hσo θ).symm⟩)
          exact hprod.congr_fun_ae hae }
  @dite _ (b ∈ rHD r₁) (Classical.propDecidable _) (fun h => build b h) fun _ =>
    if hcb0 : clB b = 0 then
      let bp : ℝ → ℂ := fun s => Complex.exp (I * ((pi * s / 6 : ℝ) : ℂ))
      let fy : ℝ → ℂ := fun s =>
        (sqrt (2 * Real.sin (pi * s)) : ℂ) *
          Complex.exp (I * ((pi * s / 2 + pi / 4 : ℝ) : ℂ))
      have hbp12 : ∀ s : ℝ, (bp s) ^ 12 =
          Complex.exp (I * ((2 * pi * s : ℝ) : ℂ)) := fun s => by
        simp only [bp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hdisc : ∀ t : ℂ, IsSingularAffineFiber (k3S b) t ↔ t ^ 12 = 1 := fun t => by
        simp only [IsSingularAffineFiber, k3S, k3G2, k3G3, hcb0, mul_zero,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        constructor
        · intro h
          have : (t ^ 12 - 1) ^ 2 = 0 := by linear_combination (1 / 27 : ℂ) * h
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero this)
        · intro h; rw [h]; ring
      { basePath := bp
        fiberMap := fun s _ => (0, fy s)
        base_c1 := ((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).comp_contDiffOn
          (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
            ((contDiffOn_const.mul contDiffOn_id).div_const 6)))
        base_inj := fun s₁ hs₁ s₂ hs₂ heq => by
          have he := Complex.exp_eq_exp_iff_exists_int.mp heq
          rcases he with ⟨n, hn⟩
          have him := congrArg Complex.im hn
          simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, add_zero,
            show (2 * ↑pi * I).im = 2 * pi by simp,
            show (2 * ↑pi * I).re = 0 by simp,
            Complex.intCast_re, Complex.intCast_im] at him
          have hpi : 0 < pi := Real.pi_pos
          have hn0 : (n : ℝ) = 0 := by
            have h1 : -(1 : ℝ) < n := by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
            have h2 : (n : ℝ) < 1 := by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
            exact_mod_cast (show n = 0 by
              have : -1 < n := by exact_mod_cast h1
              have : n < 1 := by exact_mod_cast h2
              omega)
          rw [hn0] at him; nlinarith
        start_singular := (hdisc _).mpr (by rw [hbp12]; simp)
        end_singular := (hdisc _).mpr (by
          rw [hbp12]; simpa [mul_comm, mul_left_comm] using Complex.exp_two_pi_mul_I)
        interior_smooth := fun s hs hsing => by
          have h1 := (hdisc _).mp hsing
          rw [hbp12] at h1
          have hsin : 0 < Real.sin (pi * s) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
              (by nlinarith [Real.pi_pos, hs.2])
          rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
          have him := congrArg Complex.im hn
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, one_mul, zero_mul, add_zero,
            show (2 * ↑pi * I).im = 2 * pi by simp,
            show (2 * ↑pi * I).re = 0 by simp,
            Complex.intCast_re, Complex.intCast_im] at him
          have hns : s = (n : ℝ) := by nlinarith [Real.pi_pos]
          have : (0 : ℝ) < n := hns ▸ hs.1
          have : (n : ℝ) < 1 := hns ▸ hs.2
          have : 0 < n := by exact_mod_cast ‹(0 : ℝ) < n›
          have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
          omega
        fiber_cont := continuousOn_const.prodMk
          ((Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
              (continuousOn_const.mul continuousOn_fst))).sqrt)).mul
            (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
              (Complex.continuous_ofReal.comp_continuousOn
                (((continuousOn_const.mul continuousOn_fst).div_const 2).add continuousOn_const)))))
        fiber_closed := fun _ _ => rfl
        on_fiber := fun s hs _ _ => by
          have hsin_nn : 0 ≤ 2 * Real.sin (pi * s) := mul_nonneg (by norm_num)
            (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
              (by nlinarith [Real.pi_pos, hs.2]))
          simp only [OnAffineFiber, k3S, k3G2, k3G3, hcb0, mul_zero,
            Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, zero_pow (by norm_num : 3 ≠ 0), zero_add, hbp12, fy, mul_pow,
            ← Complex.ofReal_pow, Real.sq_sqrt hsin_nn, ← Complex.exp_nat_mul]
          have he1 : Complex.exp ((2 : ℕ) * (I * ((pi * s / 2 + pi / 4 : ℝ) : ℂ))) =
              I * Complex.exp (I * ((pi * s : ℝ) : ℂ)) := by
            rw [show (2 : ℕ) * (I * ((pi * s / 2 + pi / 4 : ℝ) : ℂ)) =
                (pi : ℂ) / 2 * I + I * ((pi * s : ℝ) : ℂ) by
                push_cast; ring,
              Complex.exp_add, Complex.exp_pi_div_two_mul_I]
          rw [he1, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
          set z : ℂ := ((pi * s : ℝ) : ℂ)
          have hneg : Complex.exp (-(z * I)) * Complex.exp (I * z) = 1 := by
            rw [← Complex.exp_add, show -(z * I) + I * z = 0 by ring,
              Complex.exp_zero]
          have hpos : Complex.exp (z * I) * Complex.exp (I * z) =
              Complex.exp (I * ((2 * pi * s : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; dsimp [z]; push_cast; ring
          rw [show -z * I = -(z * I) by ring]
          calc (2 : ℂ) * (((Complex.exp (-(z * I)) - Complex.exp (z * I)) *
                  I) / 2) * (I * Complex.exp (I * z))
              = -(I * I) *
                  (Complex.exp (z * I) * Complex.exp (I * z) -
                    Complex.exp (-(z * I)) * Complex.exp (I * z)) := by ring
            _ = _ := by rw [Complex.I_mul_I, hpos, hneg]; ring
        fiber_c1 := fun p hp => by
          have hpos : 0 < 2 * Real.sin (pi * p.1) := mul_pos (by norm_num)
            (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.1.1)
              (by nlinarith [Real.pi_pos, hp.1.2]))
          have hsin_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => 2 * Real.sin (pi * q.1)) p :=
            contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp p
              (contDiffAt_const.mul contDiffAt_fst))
          have hsq : ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
              ((sqrt (2 * Real.sin (pi * q.1)) : ℝ) : ℂ)) p :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp p (hsin_cd.sqrt hpos.ne')
          have hex : ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
              Complex.exp (I * ((pi * q.1 / 2 + pi / 4 : ℝ) : ℂ))) p :=
            ((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).contDiffAt.comp p
              (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
                (((contDiffAt_const.mul contDiffAt_fst).div_const 2).add contDiffAt_const)))
          exact ((contDiffAt_const.prodMk (hsq.mul hex)).congr_of_eventuallyEq (Eventually.of_forall
            fun _ => rfl)).contDiffWithinAt
        pullback_integrable := by
          refine (integrableOn_zero).congr_fun (fun p _ => ?_)
            (measurableSet_Icc.prod measurableSet_Icc)
          simp [Function.uncurry, holoFormPullback, fiberFormCoeff, deriv_const] }
    else
      let cb : ℂ := clB b
      let δ : ℂ := (4 * cb ^ 3) ^ ((1 : ℂ) / 2)
      let bp : ℝ → ℂ := fun s =>
        (1 + δ * Complex.exp (I * ((pi * s : ℝ) : ℂ))) ^ ((1 : ℂ) / 12)
      let fy : ℝ → ℂ := fun s =>
        δ ^ ((1 : ℂ) / 2) * Complex.exp (I * ((pi * s / 2 : ℝ) : ℂ))
      have hcb_ne : 4 * cb ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hcb0)
      have hδ_sq : δ ^ 2 = 4 * cb ^ 3 := by
        simp only [δ, ← Complex.cpow_nat_mul,
          show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring, Complex.cpow_one]
      have hδ_ne : δ ≠ 0 := fun h0 => hcb_ne (by rw [← hδ_sq, h0, zero_pow (by norm_num)])
      have hδ_n : ‖δ‖ ≤ (1 : ℝ) / 10 := by
        have hpos4 : 0 < ‖4 * cb ^ 3‖ := norm_pos_iff.mpr hcb_ne
        have heq_d : ‖δ‖ = sqrt ‖4 * cb ^ 3‖ := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos4]
          dsimp [δ]; rw [Complex.cpow_def_of_ne_zero hcb_ne, Complex.norm_exp,
            show (Complex.log (4 * cb ^ 3) * ((1 : ℂ) / 2)).re = Real.log ‖4 * cb ^ 3‖ * (1 / 2) by
              rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
                mul_comm, Complex.re_ofReal_mul, Complex.log_re]; ring]
        rw [heq_d, Real.sqrt_le_left (by norm_num)]
        linarith [norm_four_b_cube_lt_one cb (norm_clampBase_lt b)]
      have hsl : ∀ s : ℝ,
          1 + δ * Complex.exp (I * ((pi * s : ℝ) : ℂ)) ∈ slitPlane :=
        fun s => Complex.mem_slitPlane_iff.mpr (Or.inl (by
          have hn : ‖δ * Complex.exp (I * ((pi * s : ℝ) : ℂ))‖ ≤ 1 / 10 := by
            rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hδ_n
          have hr := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hn)).1
          simp only [Complex.add_re, Complex.one_re]; linarith))
      have hbp12 : ∀ s : ℝ, (bp s) ^ 12 =
          1 + δ * Complex.exp (I * ((pi * s : ℝ) : ℂ)) := fun s => by
        simp only [bp, ← Complex.cpow_nat_mul,
          show (12 : ℕ) * ((1 : ℂ) / 12) = 1 by push_cast; ring, Complex.cpow_one]
      have hdisc : ∀ t : ℂ, IsSingularAffineFiber (k3S b) t ↔
          (t ^ 12 - 1) ^ 2 = δ ^ 2 := fun t => by
        simp only [IsSingularAffineFiber, k3S, k3G2, k3G3, hδ_sq,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        change 4 * (-3 * cb) ^ 3 + 27 * (t ^ 12 - 1) ^ 2 = 0 ↔ (t ^ 12 - 1) ^ 2 = 4 * cb ^ 3
        constructor
        · intro h; linear_combination (1 / 27 : ℂ) * h
        · intro h; linear_combination 27 * h
      { basePath := bp
        fiberMap := fun s _ => (0, fy s)
        base_c1 := fun s _ => by
          have hg : ContDiffAt ℝ 1 (fun x : ℝ =>
              1 + δ * Complex.exp (I * ((pi * x : ℝ) : ℂ))) s :=
            contDiffAt_const.add (contDiffAt_const.mul
              (((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).contDiffAt.comp s
                (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s
                  (contDiffAt_const.mul contDiffAt_id)))))
          have hcp : ContDiffAt ℝ 1 bp s :=
            ((((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).contDiffAt.comp s
              (((contDiffAt_real_clog hg (hsl s)).mul
                contDiffAt_const))).congr_of_eventuallyEq
              (Eventually.of_forall fun x => by
                have hne : 1 + δ * Complex.exp (I * ((pi * x : ℝ) : ℂ)) ≠ 0 :=
                  Complex.slitPlane_ne_zero (hsl x)
                exact Complex.cpow_def_of_ne_zero hne ((1 : ℂ) / 12)))
          exact hcp.contDiffWithinAt
        base_inj := fun s₁ hs₁ s₂ hs₂ heq => by
          have h12 : (bp s₁) ^ 12 = (bp s₂) ^ 12 := by rw [heq]
          rw [hbp12, hbp12] at h12
          have hexp : Complex.exp (I * ((pi * s₁ : ℝ) : ℂ)) =
              Complex.exp (I * ((pi * s₂ : ℝ) : ℂ)) :=
            mul_left_cancel₀ hδ_ne (add_left_cancel h12)
          rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨n, hn⟩
          have him := congrArg Complex.im hn
          simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, add_zero,
            show (2 * ↑pi * I).im = 2 * pi by simp,
            show (2 * ↑pi * I).re = 0 by simp,
            Complex.intCast_re, Complex.intCast_im] at him
          have hn0 : (n : ℝ) = 0 := by
            have h1 : -(1 : ℝ) < n := by nlinarith [Real.pi_pos, hs₁.1, hs₁.2, hs₂.1, hs₂.2]
            have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hs₁.1, hs₁.2, hs₂.1, hs₂.2]
            have : -1 < n := by exact_mod_cast h1
            have : n < 1 := by exact_mod_cast h2
            exact_mod_cast (show n = 0 by omega)
          rw [hn0] at him; nlinarith [Real.pi_pos]
        start_singular := (hdisc _).mpr (by rw [hbp12]; simp)
        end_singular := (hdisc _).mpr (by
          rw [hbp12]; simp only [mul_one, add_sub_cancel_left,
            show I * (pi : ℂ) = (pi : ℂ) * I by ring,
            Complex.exp_pi_mul_I, mul_neg, mul_one, neg_sq])
        interior_smooth := fun s hs hsing => by
          have h1 := (hdisc _).mp hsing
          rw [hbp12, add_sub_cancel_left, mul_pow, ← Complex.exp_nat_mul] at h1
          have hexp : Complex.exp ((2 : ℕ) * (I * ((pi * s : ℝ) : ℂ))) = 1 :=
            mul_left_cancel₀ (pow_ne_zero 2 hδ_ne) (by simpa using h1)
          rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
          have him := congrArg Complex.im hn
          simp only [Nat.cast_ofNat, show (2 : ℂ) * (I * ↑(pi * s)) =
              I * ((2 * pi * s : ℝ) : ℂ) by push_cast; ring,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            one_mul, zero_mul, add_zero,
            show (2 * ↑pi * I).im = 2 * pi by simp,
            show (2 * ↑pi * I).re = 0 by simp,
            Complex.intCast_re, Complex.intCast_im] at him
          have hns : s = (n : ℝ) := by nlinarith [Real.pi_pos]
          have : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from hns ▸ hs.1)
          have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 from hns ▸ hs.2)
          omega
        fiber_cont := continuousOn_const.prodMk (continuousOn_const.mul
          (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.mul continuousOn_fst).div_const 2)))))
        fiber_closed := fun _ _ => rfl
        on_fiber := fun s _ _ _ => by
          have hδh : (δ ^ ((1 : ℂ) / 2)) ^ 2 = δ := by
            rw [← Complex.cpow_nat_mul,
              show (2 : ℕ) * ((1 : ℂ) / 2) = 1 by push_cast; ring, Complex.cpow_one]
          simp only [OnAffineFiber, k3S, k3G2, k3G3, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
            mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_add, hbp12, add_sub_cancel_left,
            fy, mul_pow, hδh, ← Complex.exp_nat_mul]
          congr 2; push_cast; ring
        fiber_c1 := (contDiff_const.prodMk (contDiff_const.mul
          (((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).cexp).comp
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
              ((contDiff_const.mul contDiff_fst).div_const 2)))))).contDiffOn
        pullback_integrable := by
          refine (integrableOn_zero).congr_fun (fun p _ => ?_)
            (measurableSet_Icc.prod measurableSet_Icc)
          simp [Function.uncurry, holoFormPullback, fiberFormCoeff, deriv_const] }

private noncomputable def oPhi (b : ℂ) : ℂ :=
  ((1 : ℂ) / 3) * b ^ ((5 : ℂ) / 4) *
    ∫ σ in (0 : ℝ)..1,
      (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12) *
        ((vWt σ : ℝ) : ℂ)

private lemma openCylinder_period_eq {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ bR0 / 4)
    {b : ℂ} (hb : b ∈ rHD r₁) :
    cylinderPeriod (k3S b) (mkCyl hr₁_pos hr₁ b) = oPhi b := by
  have heqC : (mkCyl hr₁_pos hr₁ b).basePath = cyB b ∧
      (mkCyl hr₁_pos hr₁ b).fiberMap = cyF b := by
    unfold mkCyl; rw [dif_pos hb]; exact ⟨rfl, rfl⟩
  unfold cylinderPeriod oPhi
  rw [heqC.1, heqC.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
    ((Set.finite_singleton (1 : ℝ)).measure_zero volume)] with σ hσ1 hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hσ1⟩
  simp_rw [cyl_holoFormPullback hr₁ hb hσ, intervalIntegral.integral_const_mul]
  unfold vWt
  rw [integral_ofReal, mul_assoc]

private lemma openPhi_differentiableOn {r₁ : ℝ} (hr₁ : r₁ ≤ bR0 / 4) :
    DifferentiableOn ℂ oPhi (rHD r₁) := by
  have hopen : IsOpen (rHD r₁) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  let G : ℂ → ℝ → ℂ := fun b σ =>
    (1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12)
  have hG_diff : ∀ b ∈ rHD r₁, ∀ σ ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (fun w => G w σ) b := by
    intro b hb σ hσ
    have hsl_b : b ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hb.2)
    have hsl_i := (cylBase_inner_near_one (σ := σ) hr₁ hb (by rw [abs_le]; exact ⟨by
      linarith [hσ.1], by linarith [hσ.2]⟩)).2.2.1
    have hin : DifferentiableAt ℂ (fun w =>
        (1 : ℂ) + 2 * w ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) b :=
      (differentiableAt_const 1).add
        (((differentiableAt_id.cpow_const hsl_b).const_mul 2).mul_const _)
    exact hin.cpow_const hsl_i
  have hG_bd : ∀ b ∈ rHD r₁, ∀ σ ∈ Icc (0 : ℝ) 1, ‖G b σ‖ ≤ 2 := by
    intro b hb σ hσ
    rcases cylBase_inner_near_one (σ := σ) hr₁ hb (by rw [abs_le]; exact ⟨by linarith [hσ.1], by
      linarith [hσ.2]⟩) with ⟨_, hre, _, _⟩
    have hn : (99 : ℝ) / 100 ≤ ‖(1 : ℂ) + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)‖ :=
      le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    set z : ℂ := 1 + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)
    have hzp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hn
    have hzn : ‖z ^ (-(11 : ℂ) / 12)‖ = ‖z‖ ^ (-(11 : ℝ) / 12) := by
      rw [Real.rpow_def_of_pos hzp, Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hzp),
        Complex.norm_exp, show (Complex.log z * (-(11 : ℂ) / 12)).re =
          Real.log ‖z‖ * (-(11 : ℝ) / 12) by
          rw [show (-(11 : ℂ) / 12) = ((-(11 / 12) : ℝ) : ℂ) by push_cast; ring,
            mul_comm, Complex.re_ofReal_mul, Complex.log_re]; ring]
    change ‖z ^ (-(11 : ℂ) / 12)‖ ≤ 2; rw [hzn]
    calc ‖(1 : ℂ) + 2 * b ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)‖ ^ (-(11 : ℝ) / 12)
        ≤ ((99 : ℝ) / 100) ^ (-(11 : ℝ) / 12) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by norm_num)
      _ ≤ ((99 : ℝ) / 100) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 2 := by rw [Real.rpow_neg_one]; norm_num
  have hG_cont : ∀ b ∈ rHD r₁, ContinuousOn (G b) (Icc 0 1) := fun b hb =>
    ((continuousOn_const.add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        continuous_const)).continuousOn))).cpow_const fun σ hσ =>
      (cylBase_inner_near_one (σ := σ) hr₁ hb (by rw [abs_le]; exact ⟨by linarith [hσ.1], by
        linarith [hσ.2]⟩)).2.2.1
  have hW_int : IntervalIntegrable vWt volume 0 1 := vWeight_props.1
  have hW_ae_nn : ∀ᵐ σ ∂volume.restrict (uIoc (0 : ℝ) 1),
      σ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ vWt σ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr
      ((Set.finite_singleton (1 : ℝ)).measure_zero volume)] with σ hσ1 hm
    rw [Set.uIoc_of_le zero_le_one] at hm
    have ho : σ ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 hσ1⟩
    exact ⟨ho, le_trans zero_le_one (vWeight_props.2 σ ho)⟩
  have hint_diff : DifferentiableOn ℂ
      (fun b => ∫ σ in (0 : ℝ)..1, G b σ * ((vWt σ : ℝ) : ℂ)) (rHD r₁) := by
    intro b₀ hb₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen b₀ hb₀
    let R := δ / 3
    have hR : 0 < R := by dsimp [R]; linarith
    have hcauchy : ∀ w ∈ Metric.ball b₀ R, ∀ σ ∈ Icc (0 : ℝ) 1,
        ‖deriv (fun z => G z σ * ((vWt σ : ℝ) : ℂ)) w‖ ≤ (2 / R) * |vWt σ| := by
      intro w hw σ hσ
      have hsub : Metric.closedBall w R ⊆ rHD r₁ := fun z hz => hball (by
        calc dist z b₀ ≤ dist z w + dist w b₀ := dist_triangle _ _ _
          _ < R + R := by linarith [Metric.mem_closedBall.mp hz, Metric.mem_ball.mp hw]
          _ < δ := by dsimp [R]; linarith)
      have hdc : DiffContOnCl ℂ (fun z => G z σ) (Metric.ball w R) :=
        (show DifferentiableOn ℂ (fun z => G z σ) (Metric.closedBall w R) from
          fun z hz =>
            (hG_diff z (hsub hz) σ hσ).differentiableWithinAt).diffContOnCl_ball Set.Subset.rfl
      have hd1 : ‖deriv (fun z => G z σ) w‖ ≤ 2 / R :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc fun z hz =>
          hG_bd z (hsub (Metric.sphere_subset_closedBall hz)) σ hσ
      rw [deriv_mul_const_field, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
    have hmeas_gw : ∀ w ∈ rHD r₁,
        AEStronglyMeasurable (fun σ => G w σ * ((vWt σ : ℝ) : ℂ))
          (volume.restrict (uIoc (0 : ℝ) 1)) := fun w hw =>
      (((hG_cont w hw).mono (by
        rw [Set.uIoc_of_le zero_le_one]
        exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc).mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (by simpa [Set.uIoc_of_le zero_le_one] using hW_int.1.aestronglyMeasurable)))
    have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w σ => deriv (fun y => G y σ) w * ((vWt σ : ℝ) : ℂ))
      (Metric.ball_mem_nhds b₀ hR)
      (eventually_of_mem (Metric.ball_mem_nhds b₀ hR) fun w hw =>
        hmeas_gw w (hball (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hw) (by
          dsimp [R]; linarith)))))
      ⟨(hW_int.norm.const_mul 2).1.mono'
          (by simpa [Set.uIoc_of_le zero_le_one] using hmeas_gw b₀ hb₀)
          (by have hae1 : ∀ᵐ σ ∂volume.restrict (Ioc (0 : ℝ) 1),
                  σ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ vWt σ := by
                simpa [Set.uIoc_of_le zero_le_one] using hW_ae_nn
              filter_upwards [hae1] with σ ⟨hσ, _⟩
              rw [norm_mul, Complex.norm_real]
              exact mul_le_mul_of_nonneg_right
                (hG_bd b₀ hb₀ σ ⟨hσ.1.le, hσ.2.le⟩) (norm_nonneg _)),
       by rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩
      (aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n : ℕ => fun σ : ℝ =>
          ((R / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
            (G (b₀ + ((R / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)) σ * ((vWt σ : ℝ) : ℂ) -
              G b₀ σ * ((vWt σ : ℝ) : ℂ)))
        (fun n => by
          have hmem : b₀ + ((R / 2 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ rHD r₁ := by
            refine hball ?_
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            have : R / 2 / ((n : ℝ) + 1) ≤ R / 2 :=
              div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
            dsimp [R] at this; linarith
          exact ((hmeas_gw _ hmem).sub (hmeas_gw b₀ hb₀)).const_mul _)
        (by filter_upwards [hW_ae_nn] with σ ⟨hσ, _⟩
            have hd := ((hG_diff b₀ hb₀ σ ⟨hσ.1.le, hσ.2.le⟩).hasDerivAt).mul_const
              ((vWt σ : ℝ) : ℂ)
            have ht : Tendsto (fun n : ℕ => ((R / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))
                atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
                (Eventually.of_forall fun n => Set.mem_compl_singleton_iff.mpr
                  (Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))))
              have h1 : Tendsto (fun n : ℕ => R / 2 / ((n : ℝ) + 1)) atTop (nhds 0) := by
                simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R /
                  2)
              exact ((Complex.continuous_ofReal.tendsto 0).comp h1).congr fun n => by
                simp [Function.comp]
            exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ht).congr fun n => by
              simp [Function.comp, smul_eq_mul]))
      (by have hae0 : ∀ᵐ σ ∂volume, σ ∈ uIoc (0 : ℝ) 1 → σ ∈ Ioo 0 1 ∧ 0 ≤ vWt σ :=
            ae_imp_of_ae_restrict hW_ae_nn
          filter_upwards [hae0] with σ hσ hm w hw
          have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨(hσ hm).1.1.le, (hσ hm).1.2.le⟩
          rw [← deriv_mul_const (hG_diff w (hball (Metric.mem_ball.mpr
            (lt_trans (Metric.mem_ball.mp hw) (by dsimp [R]; linarith)))) σ hσI)]
          exact hcauchy w hw σ hσI)
      (hW_int.norm.const_mul (2 / R))
      (by have hae0 : ∀ᵐ σ ∂volume, σ ∈ uIoc (0 : ℝ) 1 → σ ∈ Ioo 0 1 ∧ 0 ≤ vWt σ :=
            ae_imp_of_ae_restrict hW_ae_nn
          filter_upwards [hae0] with σ hσ hm w hw
          have hσI : σ ∈ Icc (0 : ℝ) 1 := ⟨(hσ hm).1.1.le, (hσ hm).1.2.le⟩
          exact ((hG_diff w (hball (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hw) (by
            dsimp [R]; linarith)))) σ hσI).hasDerivAt).mul_const _)).2
    exact hhd.differentiableAt.differentiableWithinAt
  have hpow54 : DifferentiableOn ℂ (fun b : ℂ => ((1 : ℂ) / 3) * b ^ ((5 : ℂ) / 4))
      (rHD r₁) := fun b hb =>
    ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hb.2))).const_mul _).differentiableWithinAt
  exact hpow54.mul hint_diff

private lemma openPhi_real_bounds {r₁ : ℝ} (hr₁ : r₁ ≤ bR0 / 4)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < r₁) :
    (1 : ℝ) / 6 * ε ^ ((5 : ℝ) / 4) ≤ ‖oPhi (ε : ℂ)‖ ∧
    ‖oPhi (ε : ℂ)‖ ≤ (1 + ∫ σ in (0 : ℝ)..1, |vWt σ|) * ε ^ ((5 : ℝ) / 4) := by
  have hb : (ε : ℂ) ∈ rHD r₁ :=
    ⟨by rwa [Complex.norm_real, Real.norm_of_nonneg hε0.le], by simpa using hε0⟩
  have hε_lt : ε ≤ (1 : ℝ) / 1000 :=
    le_trans hε1.le (le_trans hr₁ (by unfold bR0; norm_num))
  have h54 : (ε : ℂ) ^ ((5 : ℂ) / 4) = ((ε ^ ((5 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [show ((5 : ℂ) / 4) = (((5 : ℝ) / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hε0.le]
  have h32 : (ε : ℂ) ^ ((3 : ℂ) / 2) = ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show ((3 : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hε0.le]
  have h32_small : ε ^ ((3 : ℝ) / 2) ≤ (1 : ℝ) / 1000 :=
    le_trans (Real.rpow_le_rpow_of_exponent_ge hε0 (le_trans hε_lt (by norm_num)) (by
      norm_num : (1 : ℝ) ≤ 3 / 2))
      (by rwa [Real.rpow_one])
  have hker_real : ∀ σ ∈ Ioo (0 : ℝ) 1,
      (1 + 2 * (ε : ℂ) ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12) =
        (((1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) : ℝ) : ℂ) ∧
      (1 : ℝ) / 2 ≤ (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) ∧
      (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) ≤ 2 := by
    intro σ hσ
    set a : ℝ := 1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)
    have ha : (99 : ℝ) / 100 ≤ a ∧ a ≤ 2 := by
      have h1 : |2 * σ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hσ.1, hσ.2], by
        linarith [hσ.1, hσ.2]⟩
      have h2 : |2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)| ≤ 2 / 1000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.rpow_pos_of_pos hε0 _)]
        nlinarith [abs_nonneg (2 * σ - 1), Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2)]
      dsimp [a]; exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h32, show ((1 : ℂ) + 2 * ((ε ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((2 * σ - 1 : ℝ) : ℂ) =
        (a : ℂ)) by
          dsimp [a]; push_cast; ring,
        show (-(11 : ℂ) / 12) = ((-(11 / 12) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by linarith [ha.1])]
      congr 2; ring
    · calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ (2 : ℝ) ^ (-(11 : ℝ) / 12) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ a ^ (-(11 : ℝ) / 12) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) ha.2 (by norm_num)
    · calc a ^ (-(11 : ℝ) / 12) ≤ ((99 : ℝ) / 100) ^ (-(11 : ℝ) / 12) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ha.1 (by norm_num)
        _ ≤ ((99 : ℝ) / 100) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ 2 := by rw [Real.rpow_neg_one]; norm_num
  have hreal_int : (∫ σ in (0 : ℝ)..1,
      (1 + 2 * (ε : ℂ) ^ ((3 : ℂ) / 2) * ((2 * σ - 1 : ℝ) : ℂ)) ^ (-(11 : ℂ) / 12) *
        ((vWt σ : ℝ) : ℂ)) =
      ((∫ σ in (0 : ℝ)..1,
        (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) * vWt σ : ℝ) : ℂ) := by
    rw [← integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr
      ((Set.finite_singleton (1 : ℝ)).measure_zero volume)] with σ hσ1 hm
    rw [Set.uIoc_of_le zero_le_one] at hm
    have ho : σ ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 hσ1⟩
    rw [(hker_real σ ho).1, Complex.ofReal_mul]
  set Iε : ℝ := ∫ σ in (0 : ℝ)..1,
    (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) * vWt σ
  have hIε_int : IntervalIntegrable
      (fun σ => (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12) * vWt σ)
      volume 0 1 := by
    have hc : ContinuousOn
        (fun σ : ℝ => (1 + 2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)) ^ (-(11 : ℝ) / 12))
        (Icc 0 1) := by
      refine ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn))
        fun σ hσ => Or.inl (ne_of_gt ?_)
      have h1 : |2 * σ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hσ.1, hσ.2], by
        linarith [hσ.1, hσ.2]⟩
      have h2 : |2 * ε ^ ((3 : ℝ) / 2) * (2 * σ - 1)| ≤ 2 / 1000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.rpow_pos_of_pos hε0 _)]
        nlinarith [abs_nonneg (2 * σ - 1), Real.rpow_pos_of_pos hε0 ((3 : ℝ) / 2)]
      linarith [(abs_le.mp h2).1]
    refine ⟨(vWeight_props.1.norm.const_mul 2).1.mono'
      (AEStronglyMeasurable.mul
        ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        vWeight_props.1.1.aestronglyMeasurable) ?_,
      by rw [Set.Ioc_eq_empty (by norm_num)]; exact MeasureTheory.integrableOn_empty⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr
        ((Set.finite_singleton (1 : ℝ)).measure_zero volume))] with σ hm hσ1
    have ho : σ ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 hσ1⟩
    rw [norm_mul, Real.norm_of_nonneg (le_trans (by norm_num) (hker_real σ ho).2.1)]
    exact mul_le_mul_of_nonneg_right (hker_real σ ho).2.2 (norm_nonneg _)
  have hIε_lb : (1 : ℝ) / 2 ≤ Iε := by
    have h1 : (∫ _ in (0 : ℝ)..1, ((1 : ℝ) / 2)) ≤ Iε := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        intervalIntegrable_const hIε_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume))]
        with σ hm hσ01
      have ho : σ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hm.1 fun h => hσ01 (by simp [← h]),
         lt_of_le_of_ne hm.2 fun h => hσ01 (by simp [h])⟩
      have hw := vWeight_props.2 σ ho
      have hk := (hker_real σ ho).2.1
      nlinarith
    simpa using h1
  have hIε_ub : Iε ≤ 2 * ∫ σ in (0 : ℝ)..1, |vWt σ| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hIε_int
      (vWeight_props.1.abs.const_mul 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume))]
      with σ hm hσ01
    have ho : σ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hm.1 fun h => hσ01 (by simp [← h]),
       lt_of_le_of_ne hm.2 fun h => hσ01 (by simp [h])⟩
    exact mul_le_mul (hker_real σ ho).2.2 (le_abs_self _)
      (le_trans zero_le_one (vWeight_props.2 σ ho)) (by norm_num)
  have hnorm : ‖oPhi (ε : ℂ)‖ = (1 / 3 : ℝ) * ε ^ ((5 : ℝ) / 4) * Iε := by
    unfold oPhi
    rw [h54, hreal_int, show (((1 : ℂ) / 3) * ((ε ^ ((5 : ℝ) / 4) : ℝ) : ℂ) * (Iε : ℂ) =
        (((1 / 3 : ℝ) * ε ^ ((5 : ℝ) / 4) * Iε : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by
        have := Real.rpow_pos_of_pos hε0 ((5 : ℝ) / 4); nlinarith)]
  have hp54 : 0 < ε ^ ((5 : ℝ) / 4) := Real.rpow_pos_of_pos hε0 _
  have hW_nn : 0 ≤ ∫ σ in (0 : ℝ)..1, |vWt σ| :=
    integral_nonneg zero_le_one fun σ _ => abs_nonneg _
  rw [hnorm]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma no_holomorphic_eq_openPhi {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ bR0 / 4)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 r₁))
    {U₁ : Set ℂ} (hU₁_open : IsOpen U₁) (hU₁_sub : U₁ ⊆ rHD r₁)
    {b₀ : ℂ} (hb₀ : b₀ ∈ U₁) (heq : ∀ b ∈ U₁, oPhi b = g b) : False := by
  have hrhd_open : IsOpen (rHD r₁) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hrhd_pre : IsPreconnected (rHD r₁) := by
    have hconv : Convex ℝ (rHD r₁) := by
      have h1 : Convex ℝ (Metric.ball (0 : ℂ) r₁) := convex_ball 0 r₁
      have h2 : Convex ℝ {b : ℂ | 0 < b.re} := by
        intro x hx y hy a b ha hb hab
        change 0 < x.re at hx; change 0 < y.re at hy
        change 0 < (a • x + b • y).re
        rw [Complex.add_re, Complex.real_smul, Complex.real_smul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_add] at hab; subst hab; linarith
        · nlinarith
      exact (show rHD r₁ = Metric.ball 0 r₁ ∩ {b : ℂ | 0 < b.re} by
        ext z; simp [rHD, Metric.mem_ball]) ▸ h1.inter h2
    exact hconv.isPreconnected
  have hphi_an : AnalyticOnNhd ℂ oPhi (rHD r₁) :=
    (openPhi_differentiableOn hr₁).analyticOnNhd hrhd_open
  have hg_an_ball : AnalyticOnNhd ℂ g (Metric.ball 0 r₁) :=
    hg.analyticOnNhd Metric.isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (rHD r₁) :=
    hg_an_ball.mono fun z hz => by simpa [Metric.mem_ball] using hz.1
  have hall : Set.EqOn oPhi g (rHD r₁) :=
    hphi_an.eqOn_of_preconnected_of_eventuallyEq hg_an hrhd_pre (hU₁_sub hb₀)
      (eventually_of_mem (hU₁_open.mem_nhds hb₀) heq)
  have hreal : ∀ ε : ℝ, 0 < ε → ε < r₁ → g (ε : ℂ) = oPhi (ε : ℂ) := fun ε h0 h1 =>
    (hall ⟨by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le], by simpa using h0⟩).symm
  let K : ℝ := 1 + ∫ σ in (0 : ℝ)..1, |vWt σ|
  have hK_pos : 0 < K := by
    dsimp [K]
    linarith [integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
      fun σ _ => abs_nonneg (vWt σ)]
  have hg0_an : AnalyticAt ℂ g 0 := hg_an_ball 0 (Metric.mem_ball_self hr₁_pos)
  have hg0 : g 0 = 0 := by
    have ht_seq : Tendsto (fun n : ℕ => r₁ / 2 / ((n : ℝ) + 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r₁ / 2)
    have hpos_seq : ∀ n : ℕ, 0 < r₁ / 2 / ((n : ℝ) + 1) ∧ r₁ / 2 / ((n : ℝ) + 1) < r₁ :=
      fun n => ⟨by positivity, lt_of_le_of_lt
        (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by linarith)⟩
    have h1 : Tendsto (fun n : ℕ => g ((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (nhds (g 0)) :=
      hg0_an.continuousAt.tendsto.comp (((Complex.continuous_ofReal.tendsto 0).comp ht_seq).congr
        fun _ => by simp [Function.comp])
    have h2 : Tendsto (fun n : ℕ => ‖g ((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)‖)
        atTop (nhds 0) := by
      refine squeeze_zero (g := fun n : ℕ => K * (r₁ / 2 / ((n : ℝ) + 1)) ^ ((5 : ℝ) / 4)) (fun _ =>
        norm_nonneg _) (fun n => ?_) ?_
      · rw [hreal _ (hpos_seq n).1 (hpos_seq n).2]
        exact (openPhi_real_bounds hr₁ (hpos_seq n).1 (hpos_seq n).2).2
      · simpa using (((Real.continuous_rpow_const
          (show (0 : ℝ) ≤ 5 / 4 by norm_num)).tendsto 0).comp ht_seq).const_mul K
    exact norm_eq_zero.mp (tendsto_nhds_unique h1.norm h2)
  have hdg0 : deriv g 0 = 0 := by
    have ht_seq : Tendsto (fun n : ℕ => r₁ / 2 / ((n : ℝ) + 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r₁ / 2)
    have hpos_seq : ∀ n : ℕ, 0 < r₁ / 2 / ((n : ℝ) + 1) ∧ r₁ / 2 / ((n : ℝ) + 1) < r₁ :=
      fun n => ⟨by positivity, lt_of_le_of_lt
        (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by linarith)⟩
    have htc : Tendsto (fun n : ℕ => ((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((Complex.continuous_ofReal.tendsto 0).comp ht_seq).congr fun _ => by simp [Function.comp])
        (Eventually.of_forall fun n =>
          Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos_seq n).1)))
    have h1 : Tendsto
        (fun n : ℕ => (((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹ *
          g ((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (nhds (deriv g 0)) := by
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp hg0_an.differentiableAt.hasDerivAt).comp
        htc).congr
        fun _ => by simp only [Function.comp, hg0, sub_zero, zero_add, smul_eq_mul]
    have h2 : Tendsto
        (fun n : ℕ => ‖(((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ))⁻¹ *
          g ((r₁ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)‖)
        atTop (nhds 0) := by
      refine squeeze_zero (g := fun n : ℕ => K * (r₁ / 2 / ((n : ℝ) + 1)) ^ ((1 : ℝ) / 4)) (fun _ =>
        norm_nonneg _) (fun n => ?_) ?_
      · set ε := r₁ / 2 / ((n : ℝ) + 1)
        have hε := hpos_seq n
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε.1.le,
          hreal ε hε.1 hε.2]
        calc ε⁻¹ * ‖oPhi (ε : ℂ)‖
            ≤ ε⁻¹ * (K * ε ^ ((5 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left (openPhi_real_bounds hr₁ hε.1 hε.2).2 (by positivity)
          _ = K * (ε ^ (-(1 : ℝ)) * ε ^ ((5 : ℝ) / 4)) := by rw [Real.rpow_neg_one]; ring
          _ = K * ε ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hε.1]; norm_num; exact Or.inl rfl
      · simpa using (((Real.continuous_rpow_const
          (show (0 : ℝ) ≤ 1 / 4 by norm_num)).tendsto 0).comp ht_seq).const_mul K
    exact norm_eq_zero.mp (tendsto_nhds_unique h1.norm h2)
  have hdg_an : AnalyticAt ℂ (deriv g) 0 := hg0_an.deriv
  have hdg_hd : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hdg_an.differentiableAt.hasDerivAt
  let C₂ : ℝ := ‖deriv (deriv g) 0‖ + 1
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hbound := (hasDerivAt_iff_isLittleO.mp hdg_hd).bound zero_lt_one
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp hbound
  let ρ : ℝ := min (r₁ / 2) (δ / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
  have hdg_le : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖deriv g z‖ ≤ C₂ * ‖z‖ := by
    intro z hz
    have hzd : dist z 0 < δ := lt_of_lt_of_le (Metric.mem_ball.mp hz)
      (le_trans (min_le_right _ _) (by linarith))
    have h := hδ_bd hzd
    simp only [hdg0, sub_zero, one_mul, smul_eq_mul, mul_comm z] at h
    have htri := norm_add_le (deriv (deriv g) 0 * z) (deriv g z - deriv (deriv g) 0 * z)
    simp only [add_sub_cancel, norm_mul] at htri
    dsimp [C₂]; linarith
  have hquad : ∀ ε : ℝ, 0 < ε → ε < ρ → (1 : ℝ) / 6 ≤ C₂ * ε ^ ((3 : ℝ) / 4) := by
    intro ε hε0 hερ
    have hεr : ε < r₁ := lt_trans hερ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hmvt : ‖g (ε : ℂ) - g 0‖ ≤ (C₂ * ε) * ‖(ε : ℂ) - 0‖ := by
      refine (convex_closedBall (0 : ℂ) ε).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hg_an_ball.differentiableOn.differentiableAt
          (Metric.isOpen_ball.mem_nhds (by
            simpa [Metric.mem_ball] using lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hεr)))
        (fun z hz => ?_) (by simp [hε0.le]) (by simp [Complex.norm_real, abs_of_pos hε0])
      have hzn : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall] using hz
      exact le_trans (hdg_le z (by simpa [Metric.mem_ball] using lt_of_le_of_lt hzn hερ))
        (mul_le_mul_of_nonneg_left hzn hC₂_pos.le)
    simp only [hg0, sub_zero, Complex.norm_real, Real.norm_of_nonneg hε0.le] at hmvt
    rw [hreal ε hε0 hεr] at hmvt
    have hlb := (openPhi_real_bounds hr₁ hε0 hεr).1
    have hineq : (1 : ℝ) / 6 * ε ^ ((5 : ℝ) / 4) ≤ C₂ * ε ^ 2 := by nlinarith
    have h2 : ε ^ (2 : ℕ) = ε ^ ((3 : ℝ) / 4) * ε ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_add hε0, show ((3 : ℝ) / 4) + 5 / 4 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    rw [h2, ← mul_assoc] at hineq
    exact le_of_mul_le_mul_right hineq (Real.rpow_pos_of_pos hε0 _)
  let ε₀ : ℝ := min (ρ / 2) ((1 / (12 * C₂)) ^ ((4 : ℝ) / 3))
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  have hε₀_lt : ε₀ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h16 := hquad ε₀ hε₀_pos hε₀_lt
  have hub : C₂ * ε₀ ^ ((3 : ℝ) / 4) ≤ (1 : ℝ) / 12 := by
    have hle : ε₀ ^ ((3 : ℝ) / 4) ≤ 1 / (12 * C₂) := by
      calc ε₀ ^ ((3 : ℝ) / 4)
          ≤ ((1 / (12 * C₂)) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hε₀_pos.le (min_le_right _ _) (by norm_num)
        _ = 1 / (12 * C₂) := by
            rw [← Real.rpow_mul (by positivity),
              show ((4 : ℝ) / 3) * (3 / 4) = 1 by norm_num, Real.rpow_one]
    calc C₂ * ε₀ ^ ((3 : ℝ) / 4) ≤ C₂ * (1 / (12 * C₂)) :=
          mul_le_mul_of_nonneg_left hle hC₂_pos.le
      _ = (1 : ℝ) / 12 := by field_simp
  linarith

private lemma openCylinder_contFamily {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁ : r₁ ≤ bR0 / 4)
    (hmem : ∀ b ∈ Metric.ball (0 : ℂ) r₁,
      lPer (pBase 0 b) (pBase 1 b) ∈ periodDomain k3Q fVec)
    (hinj : ∀ b₁ ∈ Metric.ball (0 : ℂ) r₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) r₁, ∀ c : ℂ,
      (lPer (pBase 0 b₁) (pBase 1 b₁)).1 =
        c • (lPer (pBase 0 b₂) (pBase 1 b₂)).1 → b₁ = b₂) :
    IsContinuousCylinderFamily (buildMarkedFamily r₁ hr₁_pos hr₁ hmem hinj)
      (rHD r₁) (mkCyl hr₁_pos hr₁) := by
  have hb_sl : ∀ b ∈ rHD r₁, b ∈ slitPlane := fun _ hb =>
    Complex.mem_slitPlane_iff.mpr (Or.inl hb.2)
  have hbase_cont : ContinuousOn (fun p : ℂ × ℝ => cyB p.1 p.2)
      (rHD r₁ ×ˢ Icc 0 1) := by
    have hb32 : ContinuousOn (fun p : ℂ × ℝ => p.1 ^ ((3 : ℂ) / 2))
        (rHD r₁ ×ˢ Icc 0 1) :=
      continuousOn_fst.cpow_const fun p hp => hb_sl p.1 hp.1
    have hinner : ContinuousOn (fun p : ℂ × ℝ =>
        1 + 2 * p.1 ^ ((3 : ℂ) / 2) * ((2 * p.2 - 1 : ℝ) : ℂ))
        (rHD r₁ ×ˢ Icc 0 1) :=
      continuousOn_const.add ((continuousOn_const.mul hb32).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul continuousOn_snd).sub continuousOn_const)))
    exact hinner.cpow_const fun p hp =>
      (cylBase_inner_near_one hr₁ hp.1 (by
        rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2])).2.2.1
  have hfib_cont : ContinuousOn (fun p : ℂ × ℝ × ℝ => cyF p.1 p.2.1 p.2.2)
      (rHD r₁ ×ˢ (Icc 0 1 ×ˢ Icc 0 (2 * pi))) := by
    let E := rHD r₁ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * pi))
    have hb12 : ContinuousOn (fun p : ℂ × ℝ × ℝ => p.1 ^ ((1 : ℂ) / 2)) E :=
      continuousOn_fst.cpow_const fun p hp => hb_sl p.1 hp.1
    have hb34 : ContinuousOn (fun p : ℂ × ℝ × ℝ => p.1 ^ ((3 : ℂ) / 4)) E :=
      continuousOn_fst.cpow_const fun p hp => hb_sl p.1 hp.1
    have hs1 : Continuous (fun p : ℂ × ℝ × ℝ => 2 * p.2.1 - 1) :=
      (continuous_const.mul (continuous_fst.comp continuous_snd)).sub continuous_const
    have hs2 : Continuous (fun p : ℂ × ℝ × ℝ => p.2.2) :=
      continuous_snd.comp continuous_snd
    have hphi : Continuous (fun p : ℂ × ℝ × ℝ => vPhi (2 * p.2.1 - 1)) :=
      (Real.continuous_arccos.comp hs1.neg).div_const 3
    have he1 : Continuous (fun p : ℂ × ℝ × ℝ => vE1 (2 * p.2.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp (hphi.add continuous_const))
    have he2 : Continuous (fun p : ℂ × ℝ × ℝ => vE2 (2 * p.2.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp (hphi.sub continuous_const))
    have he3 : Continuous (fun p : ℂ × ℝ × ℝ => vE3 (2 * p.2.1 - 1)) :=
      continuous_const.mul (Real.continuous_cos.comp hphi)
    have hu_c : Continuous (fun p : ℂ × ℝ × ℝ => vU (2 * p.2.1 - 1) p.2.2) :=
      ((he1.add he2).div_const 2).add (((he2.sub he1).div_const 2).mul
        (Real.continuous_cos.comp hs2))
    have hv_c : Continuous (fun p : ℂ × ℝ × ℝ => vV (2 * p.2.1 - 1) p.2.2) :=
      ((((he2.sub he1).neg.div_const 2).mul (Real.continuous_sin.comp hs2)).mul
        (Real.continuous_sqrt.comp (he3.sub hu_c))).congr fun _ => by dsimp [vV]; ring
    have hvU : ContinuousOn (fun p : ℂ × ℝ × ℝ => ((vU (2 * p.2.1 - 1) p.2.2 : ℝ) : ℂ)) E :=
      (Complex.continuous_ofReal.comp hu_c).continuousOn
    have hvV : ContinuousOn (fun p : ℂ × ℝ × ℝ => ((vV (2 * p.2.1 - 1) p.2.2 : ℝ) : ℂ)) E :=
      (Complex.continuous_ofReal.comp hv_c).continuousOn
    exact (hb12.mul hvU).prodMk (hb34.mul hvV)
  refine ⟨hbase_cont.congr fun p hp => ?_, hfib_cont.congr fun p hp => ?_⟩
  · change (mkCyl hr₁_pos hr₁ p.1).basePath p.2 = cyB p.1 p.2
    unfold mkCyl; rw [dif_pos hp.1]
  · change (mkCyl hr₁_pos hr₁ p.1).fiberMap p.2.1 p.2.2 = cyF p.1 p.2.1 p.2.2
    unfold mkCyl; rw [dif_pos hp.1]

private lemma liftPeriod_linear_decomp (L : fPerpC k3Q fVec →ₗ[ℂ] ℂ) (z0 z1 : ℂ) :
    L (lPer z0 z1) = z0 * L (lPer 1 0) + z1 * L (lPer 0 1) := by
  have heq : lPer z0 z1 = z0 • lPer 1 0 + z1 • lPer 0 1 := by
    apply Subtype.ext; ext i
    change liftVec z0 z1 i = z0 * liftVec 1 0 i + z1 * liftVec 0 1 i
    simp only [liftVec]; split_ifs <;> ring
  rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end Mo239426Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239426.main) := by
  intro hmain
  obtain ⟨r₁, hr₁_pos, hr₁, hmem, hinj⟩ := Mo239426Proof.exists_baseRad1
  let F : OMA.S_mo_239426.MarkedEllipticK3Family :=
    Mo239426Proof.buildMarkedFamily r₁ hr₁_pos hr₁ hmem hinj
  let U : Set ℂ := Mo239426Proof.rHD r₁
  let b₀ : ℂ := ((r₁ / 2 : ℝ) : ℂ)
  let C : ∀ b : ℂ, OMA.S_mo_239426.SingularFiberCylinder (F.surface b) :=
    Mo239426Proof.mkCyl hr₁_pos hr₁
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hU_sub : U ⊆ F.base := fun z hz => by simpa [F, Mo239426Proof.buildMarkedFamily] using hz.1
  have hb₀ : b₀ ∈ U := ⟨by
    simp only [b₀, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r₁ / 2)]
    linarith, by simp [b₀, hr₁_pos]⟩
  have hC_cont : OMA.S_mo_239426.IsContinuousCylinderFamily F U C :=
    Mo239426Proof.openCylinder_contFamily hr₁_pos hr₁ hmem hinj
  obtain ⟨V, f_C, L, U₁, _, _, hU₁_open, hU₁_sub, hb₀₁, hfC, hL⟩ :=
    hmain F U b₀ C hU_open hU_sub hb₀ hC_cont
  let g : ℂ → ℂ := fun b => L (F.period b)
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r₁) := by
    have hlt : ∀ b ∈ Metric.ball (0 : ℂ) r₁, ‖b‖ < Mo239426Proof.bR0 / 3 := fun b hb =>
      lt_trans (by simpa using hb) (by linarith [Mo239426Proof.baseRad0_pos])
    have hd0 : DifferentiableOn ℂ (Mo239426Proof.pBase 0) (Metric.ball 0 r₁) := fun b hb =>
      (Mo239426Proof.pBase_hasDerivAt 0 (hlt b hb)).differentiableAt.differentiableWithinAt
    have hd1 : DifferentiableOn ℂ (Mo239426Proof.pBase 1) (Metric.ball 0 r₁) := fun b hb =>
      (Mo239426Proof.pBase_hasDerivAt 1 (hlt b hb)).differentiableAt.differentiableWithinAt
    exact ((hd0.mul_const (L (Mo239426Proof.lPer 1 0))).add
      (hd1.mul_const (L (Mo239426Proof.lPer 0 1)))).congr fun b _ =>
        Mo239426Proof.liftPeriod_linear_decomp L _ _
  have heq : ∀ b ∈ U₁, Mo239426Proof.oPhi b = g b := by
    intro b hb₁
    have hbU : b ∈ U := hU₁_sub hb₁
    have h1 := hfC b hb₁
    have h2 := hL (F.period b) ⟨h1.1, F.period_mem b (hU_sub hbU)⟩
    calc Mo239426Proof.oPhi b
        = OMA.S_mo_239426.cylinderPeriod (F.surface b) (C b) :=
            (Mo239426Proof.openCylinder_period_eq hr₁_pos hr₁ hbU).symm
      _ = f_C (F.period b) := h1.2.symm
      _ = g b := h2
  exact Mo239426Proof.no_holomorphic_eq_openPhi hr₁_pos hr₁ hg hU₁_open hU₁_sub hb₀₁ heq
