import OMAStatements.S_mo_242404
import Mathlib

namespace OMA.W299
open OMA.S_mo_242404

theorem hnf_int (a b c e : ℤ) (h : a * e - b * c ≠ 0) : ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    |a * p + b * r| + |c * p + e * r| ≤ |a * e - b * c| ∧
    |a * q + b * s| + |c * q + e * s| ≤ |a * e - b * c| := by
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  have hbez := Int.gcd_eq_gcd_ab a b
  generalize (Int.gcd a b : ℤ) = g at *
  generalize Int.gcdA a b = x at *
  generalize Int.gcdB a b = y at *
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply h
    rw [ha', hb']
    ring
  have h1 : a' * x + b' * y = 1 := by
    apply mul_left_cancel₀ hg0
    linear_combination (-1 : ℤ) * hbez - x * ha' - y * hb'
  obtain ⟨q0, hq0def⟩ : ∃ q0, q0 = e * a' - c * b' := ⟨_, rfl⟩
  have hdet : a * e - b * c = g * q0 := by
    rw [hq0def, ha', hb']
    ring
  have hq0 : q0 ≠ 0 := by
    rintro hq
    apply h
    rw [hdet, hq, mul_zero]
  obtain ⟨r0, hr0def⟩ : ∃ r0, r0 = c * x + e * y := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = -(r0 / q0) := ⟨_, rfl⟩
  have hg1 : 1 ≤ |g| := Int.one_le_abs hg0
  have hq1 : 1 ≤ |q0| := Int.one_le_abs hq0
  refine ⟨x - b' * t, -b', y + a' * t, a', ?_, ?_, ?_⟩
  · linear_combination h1
  · have e1 : a * (x - b' * t) + b * (y + a' * t) = g := by
      linear_combination (-1 : ℤ) * hbez - (b' * t) * ha' + (a' * t) * hb'
    have e2 : c * (x - b' * t) + e * (y + a' * t) = r0 % q0 := by
      rw [Int.emod_def, htdef, hr0def, hq0def]
      ring
    rw [e1, e2]
    have hr0 : 0 ≤ r0 % q0 := Int.emod_nonneg _ hq0
    have hr1 : r0 % q0 < |q0| := Int.emod_lt_abs _ hq0
    rw [hdet, abs_mul, abs_of_nonneg hr0]
    nlinarith
  · have e3 : a * (-b') + b * a' = 0 := by
      linear_combination (-b') * ha' + a' * hb'
    have e4 : c * (-b') + e * a' = q0 := by
      rw [hq0def]; ring
    rw [e3, e4, hdet, abs_mul, abs_zero, zero_add]
    nlinarith [abs_nonneg q0]

theorem hnf (N : Mat) (hN : N.det ≠ 0) : ∃ V : Matˣ,
    |(N * (V : Mat)) 0 0| + |(N * (V : Mat)) 1 0| ≤ |N.det| ∧
    |(N * (V : Mat)) 0 1| + |(N * (V : Mat)) 1 1| ≤ |N.det| := by
  rw [Matrix.det_fin_two] at hN ⊢
  obtain ⟨p, q, r, s, hdet, h0, h1⟩ := hnf_int (N 0 0) (N 0 1) (N 1 0) (N 1 1) hN
  have hu : IsUnit (!![p, q; r, s] : Mat) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [hdet]
  refine ⟨hu.unit, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1

theorem factor (l0 l1 : ℂ) (m0 m1 : ℤ) (D : ℝ) (h : ((|m0| + |m1| : ℤ) : ℝ) ≤ D) :
    ‖l0 * m0 + l1 * m1‖ ≤ D * max ‖l0‖ ‖l1‖ := by
  have h0 := norm_add_le (l0 * m0) (l1 * m1)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast] at h0
  push_cast at h
  have a0 := le_max_left ‖l0‖ ‖l1‖
  have a1 := le_max_right ‖l0‖ ‖l1‖
  have hm : 0 ≤ max ‖l0‖ ‖l1‖ := le_trans (norm_nonneg l0) a0
  calc ‖l0 * m0 + l1 * m1‖ ≤ ‖l0‖ * |(m0 : ℝ)| + ‖l1‖ * |(m1 : ℝ)| := h0
    _ ≤ max ‖l0‖ ‖l1‖ * |(m0 : ℝ)| + max ‖l0‖ ‖l1‖ * |(m1 : ℝ)| :=
        add_le_add (mul_le_mul_of_nonneg_right a0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right a1 (abs_nonneg _))
    _ = max ‖l0‖ ‖l1‖ * (|(m0 : ℝ)| + |(m1 : ℝ)|) := by ring
    _ ≤ max ‖l0‖ ‖l1‖ * D := mul_le_mul_of_nonneg_left h hm
    _ = D * max ‖l0‖ ‖l1‖ := by ring

theorem meas_le {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (U M : Mat) (D : ℝ)
    (h0 : ((|M 0 0| + |M 1 0| : ℤ) : ℝ) ≤ D) (h1 : ((|M 0 1| + |M 1 1| : ℤ) : ℝ) ≤ D) :
    measure a z (U * M) ≤ D ^ d * measure a z U := by
  unfold OMA.S_mo_242404.measure
  have key : ∏ i, max ‖((U * M) 0 0 : ℂ) - z i * ((U * M) 1 0 : ℂ)‖
        ‖((U * M) 0 1 : ℂ) - z i * ((U * M) 1 1 : ℂ)‖ ≤
      ∏ i : Fin d, D * max ‖(U 0 0 : ℂ) - z i * (U 1 0 : ℂ)‖
        ‖(U 0 1 : ℂ) - z i * (U 1 1 : ℂ)‖ := by
    apply Finset.prod_le_prod
    · intro i _
      exact le_max_of_le_left (norm_nonneg _)
    · intro i _
      apply max_le
      · have e : ((U * M) 0 0 : ℂ) - z i * ((U * M) 1 0 : ℂ) =
            ((U 0 0 : ℂ) - z i * (U 1 0 : ℂ)) * (M 0 0 : ℂ) +
            ((U 0 1 : ℂ) - z i * (U 1 1 : ℂ)) * (M 1 0 : ℂ) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [e]
        exact factor _ _ _ _ D h0
      · have e : ((U * M) 0 1 : ℂ) - z i * ((U * M) 1 1 : ℂ) =
            ((U 0 0 : ℂ) - z i * (U 1 0 : ℂ)) * (M 0 1 : ℂ) +
            ((U 0 1 : ℂ) - z i * (U 1 1 : ℂ)) * (M 1 1 : ℂ) := by
          simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [e]
        exact factor _ _ _ _ D h1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  calc ‖a‖ * ∏ i, max ‖((U * M) 0 0 : ℂ) - z i * ((U * M) 1 0 : ℂ)‖
        ‖((U * M) 0 1 : ℂ) - z i * ((U * M) 1 1 : ℂ)‖
      ≤ ‖a‖ * (D ^ d * ∏ i : Fin d, max ‖(U 0 0 : ℂ) - z i * (U 1 0 : ℂ)‖
        ‖(U 0 1 : ℂ) - z i * (U 1 1 : ℂ)‖) := mul_le_mul_of_nonneg_left key (norm_nonneg a)
    _ = _ := by ring

end OMA.W299

open OMA.S_mo_242404 in
theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d hd a ha z hz B hB
  have hDpos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by
    have : (0 : ℤ) < |B.det| := by omega
    exact_mod_cast this
  have hbdd : ∀ C : Mat, BddBelow (Set.range fun U : Unimod => measure a z (C * (U : Mat))) := by
    intro C
    refine ⟨0, ?_⟩
    rintro _ ⟨U, rfl⟩
    exact mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => le_max_of_le_left (norm_nonneg _))
  have key : ∀ U : Unimod, reduced a z B ≤
      ((|B.det| : ℤ) : ℝ) ^ d * measure a z (1 * (U : Mat)) := by
    intro U
    have hU1 : |((↑U⁻¹ : Mat)).det| = 1 :=
      Int.isUnit_iff_abs_eq.1 ((Matrix.isUnit_iff_isUnit_det _).1 (U⁻¹).isUnit)
    have hdet : |((↑U⁻¹ : Mat) * B).det| = |B.det| := by
      rw [Matrix.det_mul, abs_mul, hU1, one_mul]
    have hne : ((↑U⁻¹ : Mat) * B).det ≠ 0 := by
      intro h0
      rw [h0] at hdet
      simp at hdet
      omega
    obtain ⟨V, h0, h1⟩ := OMA.W299.hnf ((↑U⁻¹ : Mat) * B) hne
    have eq : B * (V : Mat) = (U : Mat) * ((↑U⁻¹ : Mat) * B * (V : Mat)) := by
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hdet] at h0 h1
    calc reduced a z B ≤ measure a z (B * (V : Mat)) := ciInf_le (hbdd B) V
      _ = measure a z ((U : Mat) * ((↑U⁻¹ : Mat) * B * (V : Mat))) := by rw [eq]
      _ ≤ ((|B.det| : ℤ) : ℝ) ^ d * measure a z (U : Mat) :=
          OMA.W299.meas_le a z _ _ _ (by exact_mod_cast h0) (by exact_mod_cast h1)
      _ = _ := by rw [one_mul]
  have h2 : reduced a z B / ((|B.det| : ℤ) : ℝ) ^ d ≤ reduced a z 1 :=
    le_ciInf (fun U => by
      rw [div_le_iff₀' (pow_pos hDpos d)]
      exact key U)
  exact (div_le_iff₀' (pow_pos hDpos d)).1 h2
