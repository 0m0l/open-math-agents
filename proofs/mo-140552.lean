import OMAStatements.S_mo_140552
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

open MeasureTheory

namespace KornRotation

private def cube (N : ℕ) (R : ℝ) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioo (-R) R)

private theorem square_integral (N : ℕ) {R : ℝ} (hR : 0 < R) (i : Fin N) :
    (∫ x in cube N R, (x i) ^ 2) =
      (R ^ 2 / 3) * (∫ _ in cube N R, (1 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (-R) R)
  have hμ : volume.restrict (cube N R) = Measure.pi (fun _ : Fin N => μ) := by
    rw [cube, volume_pi, Measure.restrict_pi_pi]
  have hinterval (f : ℝ → ℝ) :
      (∫ x, f x ∂μ) = ∫ x in (-R)..R, f x := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      integral_Ioc_eq_integral_Ioo]
  have hsq : (∫ x, x ^ 2 ∂μ) = (R ^ 2 / 3) * (∫ _, (1 : ℝ) ∂μ) := by
    rw [hinterval, hinterval, integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    push_cast
    ring
  let f (j : Fin N) (t : ℝ) : ℝ := if j = i then t ^ 2 else 1
  have hf (x : Fin N → ℝ) : (∏ j, f j (x j)) = (x i) ^ 2 := by
    simp [f, Finset.prod_ite_eq']
  rw [hμ]
  calc
    (∫ x, (x i) ^ 2 ∂Measure.pi (fun _ : Fin N => μ)) =
        ∏ j, ∫ t, f j t ∂μ := by
      simpa only [hf] using (integral_fintype_prod_eq_prod (μ := fun _ => μ) f)
    _ = ∏ j : Fin N, (if j = i then R ^ 2 / 3 else 1) * (∫ _, (1 : ℝ) ∂μ) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [f, hj, hsq]
    _ = (R ^ 2 / 3) * (∫ _ : Fin N → ℝ, (1 : ℝ) ∂Measure.pi (fun _ : Fin N => μ)) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
      congr 1
      simpa only [Finset.prod_const_one] using
        (integral_fintype_prod_eq_prod (μ := fun _ => μ)
          (fun (_ : Fin N) (_ : ℝ) => (1 : ℝ))).symm

private theorem square_integrable (N : ℕ) (R : ℝ) (i : Fin N) :
    IntegrableOn (fun x : Fin N → ℝ => (x i) ^ 2) (cube N R) := by
  have h : Continuous (fun x : Fin N → ℝ => (x i) ^ 2) := by fun_prop
  exact (h.continuousOn.integrableOn_compact
    (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := -R) (b := R)))).mono_set
    (fun _ hx j hj => Set.Ioo_subset_Icc_self (hx j hj))

private theorem cube_positive (N : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < (∫ _ in cube N R, (1 : ℝ)) := by
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, cube, volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : 0 < R - -R := by linarith
  rw [← ENNReal.ofReal_pow h.le, ENNReal.toReal_ofReal (pow_nonneg h.le _)]
  exact pow_pos h _

private def rotation {N : ℕ} (a b : Fin N) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i = a then x b else if i = b then -x a else 0

private def matrix {N : ℕ} (a b i j : Fin N) : ℝ :=
  if i = a then (if j = b then 1 else 0)
  else if i = b then (if j = a then -1 else 0) else 0

private theorem rotation_deriv {N : ℕ} (a b : Fin N) (x : Fin N → ℝ) (i j : Fin N) :
    deriv (fun t => rotation a b (Function.update x j t) i) (x j) = matrix a b i j := by
  by_cases ha : i = a
  · by_cases hb : j = b
    · subst j
      simp [rotation, matrix, ha]
    · simp [rotation, matrix, ha, hb, Function.update_of_ne (Ne.symm hb)]
  · by_cases hb : i = b
    · subst i
      by_cases hj : j = a
      · subst j
        simp [rotation, matrix, ha, deriv_neg]
      · simp [rotation, matrix, ha, hj, Function.update_of_ne (Ne.symm hj)]
    · simp [rotation, matrix, ha, hb]

private theorem matrix_skew {N : ℕ} {a b : Fin N} (hab : a ≠ b) (i j : Fin N) :
    matrix a b i j + matrix a b j i = 0 := by
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [matrix]

end KornRotation

open KornRotation

theorem OMA.solution : type_of% @OMA.S_mo_140552.main := by
  intro N R c hN hR Ω hK
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 1 at hv
    omega
  have hd : Differentiable ℝ (rotation a b) := by
    rw [differentiable_pi]
    intro i
    unfold rotation
    split_ifs <;> fun_prop
  have h := hK (rotation a b) hd
  change c * ((∫ x in cube N R, ∑ i, (rotation a b x i) ^ 2) +
      (∫ x in cube N R, ∑ i, ∑ j,
        (deriv (fun t => rotation a b (Function.update x j t) i) (x j)) ^ 2)) ≤
      (∫ x in cube N R, ∑ i, ∑ j,
        ((deriv (fun t => rotation a b (Function.update x j t) i) (x j) +
          deriv (fun t => rotation a b (Function.update x i t) j) (x i)) / 2) ^ 2) +
      (∫ x in cube N R, ∑ i, (rotation a b x i) ^ 2) at h
  have hval (x : Fin N → ℝ) :
      (∑ i, (rotation a b x i) ^ 2) = (x b) ^ 2 + (x a) ^ 2 := by
    calc
      _ = ∑ i, ((if i = a then (x b) ^ 2 else 0) +
          (if i = b then (x a) ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all [rotation]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hgrad : (∑ i, ∑ j, (matrix a b i j) ^ 2) = 2 := by
    have hrow (i : Fin N) :
        (∑ j, (matrix a b i j) ^ 2) = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all [matrix, apply_ite, Finset.sum_ite_eq']
    simp [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
    norm_num
  simp only [rotation_deriv, matrix_skew hab, zero_div, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, integral_zero, zero_add, hgrad, hval] at h
  rw [integral_add (square_integrable N R b) (square_integrable N R a),
    square_integral N hR b, square_integral N hR a] at h
  have htwo : (∫ _ in cube N R, (2 : ℝ)) = 2 * (∫ _ in cube N R, (1 : ℝ)) := by
    simp [setIntegral_const, smul_eq_mul, mul_comm]
  rw [htwo] at h
  let V : ℝ := ∫ _ in cube N R, (1 : ℝ)
  have hV : 0 < V := cube_positive N hR
  change c * ((R ^ 2 / 3) * V + (R ^ 2 / 3) * V + 2 * V) ≤
    (R ^ 2 / 3) * V + (R ^ 2 / 3) * V at h
  have hc : c * (R ^ 2 + 3) * (2 * V / 3) ≤ R ^ 2 * (2 * V / 3) := by
    convert h using 1 <;> ring
  exact (le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_right hc (by positivity))
