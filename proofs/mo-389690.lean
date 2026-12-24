import OMAStatements.S_mo_389690

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_389690_Proof

private noncomputable def Bmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2 then
      1 / (((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ))
    else if i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 then
      1 / (((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ))
    else 0

private noncomputable def Lmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then Bmat n i j else 0

private lemma Bmat_isSymm (n : ℕ) : (Bmat n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Bmat]
  by_cases h1 : j.val % 2 = 0 ∧ i.val % 2 = 1 ∧ j.val / 2 ≠ i.val / 2
  · have h2 : ¬ (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2) := by omega
    have h3 : i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 :=
      ⟨h1.2.1, h1.1, h1.2.2.symm⟩
    rw [if_pos h1, if_neg h2, if_pos h3]
  · by_cases h2 : j.val % 2 = 1 ∧ i.val % 2 = 0 ∧ j.val / 2 ≠ i.val / 2
    · have h3 : i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2 :=
        ⟨h2.2.1, h2.1, h2.2.2.symm⟩
      rw [if_neg h1, if_pos h2, if_pos h3]
    · have h3 : ¬ (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2) := by
        intro h; exact h2 ⟨h.2.1, h.1, h.2.2.symm⟩
      have h4 : ¬ (i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2) := by
        intro h; exact h1 ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

private lemma sin_int_mul_two_pi (d : ℤ) : Real.sin ((d : ℝ) * (2 * Real.pi)) = 0 := by
  have h := Real.sin_add_int_mul_two_pi 0 d
  simpa using h

private lemma integral_sawtooth_sin (d : ℤ) (hd : d ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * Real.sin ((d : ℝ) * θ) =
      2 * Real.pi / (d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let F : ℝ → ℝ := fun θ =>
    -((Real.pi - θ) * Real.cos ((d : ℝ) * θ) / (d : ℝ)) -
      Real.sin ((d : ℝ) * θ) / (d : ℝ) ^ 2
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((Real.pi - θ) * Real.sin ((d : ℝ) * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun s : ℝ => (d : ℝ) * s) (d : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
    have hcos : HasDerivAt (fun s : ℝ => Real.cos ((d : ℝ) * s))
        (-Real.sin ((d : ℝ) * θ) * (d : ℝ)) θ :=
      (Real.hasDerivAt_cos ((d : ℝ) * θ)).comp θ hlin
    have hsin : HasDerivAt (fun s : ℝ => Real.sin ((d : ℝ) * s))
        (Real.cos ((d : ℝ) * θ) * (d : ℝ)) θ :=
      (Real.hasDerivAt_sin ((d : ℝ) * θ)).comp θ hlin
    have hpi : HasDerivAt (fun s : ℝ => Real.pi - s) (-1 : ℝ) θ :=
      (hasDerivAt_id θ).const_sub Real.pi
    have h1 := ((hpi.mul hcos).div_const (d : ℝ)).neg
    have h2 := hsin.div_const ((d : ℝ) ^ 2)
    have h3 := h1.sub h2
    have heq :
        -((-1 * Real.cos ((d : ℝ) * θ) + (Real.pi - θ) * (-Real.sin ((d : ℝ) * θ) * (d : ℝ))) /
            (d : ℝ)) -
          Real.cos ((d : ℝ) * θ) * (d : ℝ) / (d : ℝ) ^ 2 =
          (Real.pi - θ) * Real.sin ((d : ℝ) * θ) := by
      field_simp [hdR]
      ring
    rwa [heq] at h3
  have hcont : Continuous (fun θ : ℝ => (Real.pi - θ) * Real.sin ((d : ℝ) * θ)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, zero_div]
  have hcos2pi : Real.cos ((d : ℝ) * (2 * Real.pi)) = 1 := by
    have h := Real.cos_int_mul_two_pi d
    simpa [mul_comm] using h
  rw [hcos2pi, sin_int_mul_two_pi]
  ring

private lemma integral_cos_int (d : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  split_ifs with hd
  · simp [hd]
  · have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Real.sin ((d : ℝ) * s) / (d : ℝ)) (Real.cos ((d : ℝ) * θ)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun s : ℝ => (d : ℝ) * s) (d : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
      have hsin := ((Real.hasDerivAt_sin ((d : ℝ) * θ)).comp θ hlin).div_const (d : ℝ)
      have heq : Real.cos ((d : ℝ) * θ) * (d : ℝ) / (d : ℝ) = Real.cos ((d : ℝ) * θ) :=
        mul_div_cancel_right₀ _ hdR
      rwa [heq] at hsin
    have hcont : Continuous (fun θ : ℝ => Real.cos ((d : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [sin_int_mul_two_pi]

private lemma parseval_trig {m : ℕ} (x : Fin m → ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j : Fin m, (x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∑ j : Fin m, x j ^ 2 := by
  have hexpand : ∀ θ : ℝ,
      ‖∑ j : Fin m, (x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)‖ ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, x j * x k * Real.cos ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ) := by
    intro θ
    set z : ℂ := ∑ j : Fin m, (x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)
    have hnorm : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm]
    dsimp only [z]
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconj : starRingEnd ℂ ((x k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * Complex.I)) =
        (x k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * -Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    have hmul : ((x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)) *
        ((x k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * -Complex.I)) =
        ((x j * x k : ℝ) : ℂ) * Complex.exp (((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
      have harg : (((j.val : ℝ) * θ : ℝ) : ℂ) * Complex.I + (((k.val : ℝ) * θ : ℝ) : ℂ) * -Complex.I =
          ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ : ℝ) * Complex.I := by
        push_cast; ring
      rw [mul_mul_mul_comm, ← Complex.exp_add, harg, ← Complex.ofReal_mul]
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      have hcos_jk : ∀ k : Fin m,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ) =
            if (j.val : ℤ) - (k.val : ℤ) = 0 then 2 * Real.pi else 0 := fun k => by
        have h := integral_cos_int ((j.val : ℤ) - (k.val : ℤ))
        simpa [Int.cast_sub] using h
      simp_rw [hcos_jk]
      rw [Finset.sum_eq_single j]
      · rw [sub_self, if_pos rfl]; ring
      · intro k _ hkj
        have hne : (j.val : ℤ) - (k.val : ℤ) ≠ 0 := by
          intro h0; exact hkj (Fin.ext (by omega)).symm
        rw [if_neg hne, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _
      exact (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · intro j _
    exact Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _ _

private lemma hilbert_bilinear_bound {m : ℕ} (x y : Fin m → ℝ) :
    |∑ j : Fin m, ∑ k : Fin m,
      if j ≠ k then x j * y k / ((j.val : ℝ) - (k.val : ℝ)) else 0| ≤
      Real.pi * Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2) := by
  let f : ℝ → ℂ := fun θ => ∑ j : Fin m, (x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)
  let g : ℝ → ℂ := fun θ => ∑ k : Fin m, (y k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * Complex.I)
  have hrepr : ∑ j : Fin m, ∑ k : Fin m,
      (if j ≠ k then x j * y k / ((j.val : ℝ) - (k.val : ℝ)) else 0) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (f θ * starRingEnd ℂ (g θ)).im := by
    have him : ∀ θ : ℝ, (f θ * starRingEnd ℂ (g θ)).im =
        ∑ j : Fin m, ∑ k : Fin m, x j * y k * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ) := by
      intro θ
      dsimp only [f, g]
      rw [Finset.sum_mul, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, Finset.mul_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconj : starRingEnd ℂ ((y k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * Complex.I)) =
          (y k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * -Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj]
      have hmul : ((x j : ℂ) * Complex.exp (((j.val : ℝ) * θ : ℝ) * Complex.I)) *
          ((y k : ℂ) * Complex.exp (((k.val : ℝ) * θ : ℝ) * -Complex.I)) =
          ((x j * y k : ℝ) : ℂ) * Complex.exp (((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ : ℝ) * Complex.I) := by
        have harg : (((j.val : ℝ) * θ : ℝ) : ℂ) * Complex.I + (((k.val : ℝ) * θ : ℝ) : ℂ) * -Complex.I =
            ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ : ℝ) * Complex.I := by
          push_cast; ring
        rw [mul_mul_mul_comm, ← Complex.exp_add, harg, ← Complex.ofReal_mul]
      rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    simp_rw [him, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hrew : (fun θ : ℝ => (Real.pi - θ) * (x j * y k * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ))) =
            fun θ : ℝ => (x j * y k) * ((Real.pi - θ) * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ)) := by
          ext θ; ring
        rw [hrew, intervalIntegral.integral_const_mul]
        by_cases hjk : j ≠ k
        · rw [if_pos hjk]
          have hd : (j.val : ℤ) - (k.val : ℤ) ≠ 0 := by
            intro h0; exact hjk (Fin.ext (by omega))
          have hsaw := integral_sawtooth_sin ((j.val : ℤ) - (k.val : ℤ)) hd
          have hrew_s : (fun θ : ℝ => (Real.pi - θ) * Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * θ)) =
              fun θ : ℝ => (Real.pi - θ) * Real.sin (((((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ)) * θ) := by
            ext θ; push_cast; rfl
          rw [hrew_s, hsaw]
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          push_cast
          field_simp [h2pi]
        · push Not at hjk
          subst hjk
          simp
      · intro k _
        exact Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))) _ _
    · intro j _
      exact Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ =>
        (continuous_const.sub continuous_id).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))) _ _
  rw [hrepr, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))]
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hg_cont : Continuous g :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hbound_int : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (f θ * starRingEnd ℂ (g θ)).im| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.pi * (‖f θ‖ * ‖g θ‖) := by
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (f θ * starRingEnd ℂ (g θ)).im|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Real.pi - θ) * (f θ * starRingEnd ℂ (g θ)).im| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.pi * (‖f θ‖ * ‖g θ‖) := by
          refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ ?_
          · exact (((continuous_const.sub continuous_id).mul
              (Complex.continuous_im.comp (hf_cont.mul (Complex.conjCLE.continuous.comp hg_cont)))).abs).intervalIntegrable _ _
          · exact (continuous_const.mul (hf_cont.norm.mul hg_cont.norm)).intervalIntegrable _ _
          · intro θ hθ
            rw [abs_mul]
            have h1 : |Real.pi - θ| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
            have h2 : |(f θ * starRingEnd ℂ (g θ)).im| ≤ ‖f θ‖ * ‖g θ‖ := by
              calc |(f θ * starRingEnd ℂ (g θ)).im| ≤ ‖f θ * starRingEnd ℂ (g θ)‖ := Complex.abs_im_le_norm _
                _ = ‖f θ‖ * ‖g θ‖ := by rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt Real.pi_pos)
  have hcs : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖ ≤
      Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2) *
      Real.sqrt (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2) := by
    set A := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2
    set B := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    by_cases hA0 : A = 0
    · have hf0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f θ‖ = 0 := by
        have hx0 : ∑ j : Fin m, x j ^ 2 = 0 := by
          have hp := parseval_trig x
          have hA_eq : A = 2 * Real.pi * ∑ j : Fin m, x j ^ 2 := hp
          rw [hA0] at hA_eq
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          exact (mul_eq_zero.mp hA_eq.symm).resolve_left h2pi
        have hxj : ∀ j : Fin m, x j = 0 := fun j =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hx0 j (Finset.mem_univ j))
        intro θ _
        simp [f, hxj]
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro θ hθ
          rw [Set.uIcc_of_le (by positivity)] at hθ
          dsimp only
          rw [hf0 θ hθ, zero_mul]
      rw [hzero, hA0, Real.sqrt_zero, zero_mul]
    · by_cases hB0 : B = 0
      · have hg0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g θ‖ = 0 := by
          have hy0 : ∑ k : Fin m, y k ^ 2 = 0 := by
            have hp := parseval_trig y
            have hB_eq : B = 2 * Real.pi * ∑ k : Fin m, y k ^ 2 := hp
            rw [hB0] at hB_eq
            have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            exact (mul_eq_zero.mp hB_eq.symm).resolve_left h2pi
          have hyk : ∀ k : Fin m, y k = 0 := fun k =>
            sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp hy0 k (Finset.mem_univ k))
          intro θ _
          simp [g, hyk]
        have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖ = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
          · simp
          · intro θ hθ
            rw [Set.uIcc_of_le (by positivity)] at hθ
            dsimp only
            rw [hg0 θ hθ, mul_zero]
        rw [hzero, hB0, Real.sqrt_zero, mul_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hsqA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
        have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ‖f θ‖ * ‖g θ‖ ≤ (1 / 2 : ℝ) * (Real.sqrt B / Real.sqrt A * ‖f θ‖ ^ 2 +
              Real.sqrt A / Real.sqrt B * ‖g θ‖ ^ 2) := by
          intro θ _
          have hsq : 0 ≤ (Real.sqrt (Real.sqrt B / Real.sqrt A) * ‖f θ‖ -
              Real.sqrt (Real.sqrt A / Real.sqrt B) * ‖g θ‖) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt (Real.sqrt B / Real.sqrt A) ^ 2 = Real.sqrt B / Real.sqrt A :=
            Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt (Real.sqrt A / Real.sqrt B) ^ 2 = Real.sqrt A / Real.sqrt B :=
            Real.sq_sqrt (by positivity)
          have h3 : Real.sqrt (Real.sqrt B / Real.sqrt A) * Real.sqrt (Real.sqrt A / Real.sqrt B) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : (Real.sqrt B / Real.sqrt A) * (Real.sqrt A / Real.sqrt B) = 1 := by
              field_simp [ne_of_gt hsqA, ne_of_gt hsqB]
            rw [this, Real.sqrt_one]
          have hexp_sq : (Real.sqrt (Real.sqrt B / Real.sqrt A) * ‖f θ‖ -
              Real.sqrt (Real.sqrt A / Real.sqrt B) * ‖g θ‖) ^ 2 =
              Real.sqrt B / Real.sqrt A * ‖f θ‖ ^ 2 + Real.sqrt A / Real.sqrt B * ‖g θ‖ ^ 2 -
                2 * ‖f θ‖ * ‖g θ‖ := by
            calc (Real.sqrt (Real.sqrt B / Real.sqrt A) * ‖f θ‖ -
                    Real.sqrt (Real.sqrt A / Real.sqrt B) * ‖g θ‖) ^ 2
                = Real.sqrt (Real.sqrt B / Real.sqrt A) ^ 2 * ‖f θ‖ ^ 2 +
                  Real.sqrt (Real.sqrt A / Real.sqrt B) ^ 2 * ‖g θ‖ ^ 2 -
                  2 * (Real.sqrt (Real.sqrt B / Real.sqrt A) * Real.sqrt (Real.sqrt A / Real.sqrt B)) *
                    (‖f θ‖ * ‖g θ‖) := by ring
              _ = Real.sqrt B / Real.sqrt A * ‖f θ‖ ^ 2 + Real.sqrt A / Real.sqrt B * ‖g θ‖ ^ 2 -
                    2 * ‖f θ‖ * ‖g θ‖ := by rw [h1, h2, h3]; ring
          linarith
        have hle := intervalIntegral.integral_mono_on (μ := volume) (by positivity)
          ((hf_cont.norm.mul hg_cont.norm).intervalIntegrable _ _)
          ((continuous_const.mul ((continuous_const.mul (hf_cont.norm.pow 2)).add
            (continuous_const.mul (hg_cont.norm.pow 2)))).intervalIntegrable _ _) hpt
        dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at hle
        have hif : IntervalIntegrable (fun x : ℝ => Real.sqrt B / Real.sqrt A * ‖f x‖ ^ 2)
            volume 0 (2 * Real.pi) :=
          (Continuous.mul continuous_const (hf_cont.norm.pow 2)).intervalIntegrable _ _
        have hig : IntervalIntegrable (fun x : ℝ => Real.sqrt A / Real.sqrt B * ‖g x‖ ^ 2)
            volume 0 (2 * Real.pi) :=
          (Continuous.mul continuous_const (hg_cont.norm.pow 2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hif hig,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
        have hsimp : (1 / 2 : ℝ) * (Real.sqrt B / Real.sqrt A * A + Real.sqrt A / Real.sqrt B * B) =
            Real.sqrt A * Real.sqrt B := by
          field_simp [ne_of_gt hsqA, ne_of_gt hsqB]
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          ring
        linarith
  have hcs' : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ * ‖g θ‖ ≤
      (2 * Real.pi) * (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2)) := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2 = 2 * Real.pi * ∑ j : Fin m, x j ^ 2 :=
      parseval_trig x
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 = 2 * Real.pi * ∑ k : Fin m, y k ^ 2 :=
      parseval_trig y
    rw [h1, h2] at hcs
    have hprod : Real.sqrt (2 * Real.pi * ∑ j : Fin m, x j ^ 2) *
        Real.sqrt (2 * Real.pi * ∑ k : Fin m, y k ^ 2) =
        (2 * Real.pi) * (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2)) := by
      have hs1 : Real.sqrt (2 * Real.pi * ∑ j : Fin m, x j ^ 2) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (∑ j : Fin m, x j ^ 2) :=
        Real.sqrt_mul (by positivity) _
      have hs2 : Real.sqrt (2 * Real.pi * ∑ k : Fin m, y k ^ 2) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (∑ k : Fin m, y k ^ 2) :=
        Real.sqrt_mul (by positivity) _
      rw [hs1, hs2]
      have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt (2 * Real.pi) * Real.sqrt (∑ j : Fin m, x j ^ 2) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt (∑ k : Fin m, y k ^ 2))
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2)) := by ring
        _ = (2 * Real.pi) * (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2)) := by
            rw [hsq2pi]
    rwa [hprod] at hcs
  rw [intervalIntegral.integral_const_mul] at hbound_int
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcomb : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (f θ * starRingEnd ℂ (g θ)).im| ≤
      Real.pi * ((2 * Real.pi) *
        (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2))) :=
    hbound_int.trans (mul_le_mul_of_nonneg_left hcs' (by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt h2pi_pos))
  have hsimp_rhs : (2 * Real.pi)⁻¹ * (Real.pi * ((2 * Real.pi) *
      (Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2)))) =
      Real.pi * Real.sqrt (∑ j : Fin m, x j ^ 2) * Real.sqrt (∑ k : Fin m, y k ^ 2) := by
    field_simp [ne_of_gt h2pi_pos]
  rwa [hsimp_rhs] at hfinal

private lemma l2_opNorm_le_of_bilinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ x y : Fin n → ℝ,
      |∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j| ≤
        K * Real.sqrt (∑ i : Fin n, x i ^ 2) * Real.sqrt (∑ j : Fin n, y j ^ 2)) :
    ‖M‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin M v
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w i * M i j * v j := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwi : w i = ∑ j : Fin n, M i j * v j := by
      simp [w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, sq, hwi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hwi]; ring
  have hnorm_w : Real.sqrt (∑ i : Fin n, w i ^ 2) = ‖w‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hnorm_v : Real.sqrt (∑ j : Fin n, v j ^ 2) = ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hle := hbil w v
  rw [← hw_sq, abs_of_nonneg (sq_nonneg ‖w‖), hnorm_w, hnorm_v] at hle
  by_cases hw0 : ‖w‖ = 0
  · show ‖w‖ ≤ K * ‖v‖
    rw [hw0]; exact mul_nonneg hK (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    show ‖w‖ ≤ K * ‖v‖
    nlinarith

private lemma sum_fin_split_parity {n : ℕ} (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ a : Fin (n / 2 + 1), if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) +
      (∑ a : Fin (n / 2 + 1), if h : 2 * a.val + 1 < n then f ⟨2 * a.val + 1, h⟩ else 0) := by
  let ev : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val % 2 = 0)
  let od : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val % 2 = 1)
  have hunion : ev ∪ od = Finset.univ := by
    ext i
    simp only [ev, od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hdisj : Disjoint ev od := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [ev, od, Finset.mem_filter] at hi1 hi2; omega
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · let A : Finset (Fin (n / 2 + 1)) := Finset.univ.filter (fun a : Fin (n / 2 + 1) => 2 * a.val < n)
    have hA : ∑ a : Fin (n / 2 + 1), (if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) =
        ∑ a ∈ A, (if h : 2 * a.val < n then f ⟨2 * a.val, h⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun a _ ha => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [dif_neg ha]
    rw [hA]
    refine Finset.sum_bij (fun i _ => ⟨i.val / 2, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [ev, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := i.isLt
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      have hv : i1.val / 2 = i2.val / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨2 * a.val, ha⟩, ?_, ?_⟩
      · simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Fin.ext (by simp)
    · intro i hi
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : 2 * (i.val / 2) < n := by omega
      dsimp only
      rw [dif_pos hlt]
      congr 1; exact Fin.ext (by simp; omega)
  · let B : Finset (Fin (n / 2 + 1)) := Finset.univ.filter (fun a : Fin (n / 2 + 1) => 2 * a.val + 1 < n)
    have hB : ∑ a : Fin (n / 2 + 1), (if h : 2 * a.val + 1 < n then f ⟨2 * a.val + 1, h⟩ else 0) =
        ∑ a ∈ B, (if h : 2 * a.val + 1 < n then f ⟨2 * a.val + 1, h⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) fun a _ ha => ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [dif_neg ha]
    rw [hB]
    refine Finset.sum_bij (fun i _ => ⟨i.val / 2, by have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [od, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := i.isLt
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [od, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      have hv : i1.val / 2 = i2.val / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro a ha
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨2 * a.val + 1, ha⟩, ?_, ?_⟩
      · simp only [od, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Fin.ext (by simp; omega)
    · intro i hi
      simp only [od, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : 2 * (i.val / 2) + 1 < n := by omega
      dsimp only
      rw [dif_pos hlt]
      congr 1; exact Fin.ext (by simp; omega)

private lemma Bmat_norm_le_pi (n : ℕ) : ‖Bmat n‖ ≤ Real.pi := by
  refine l2_opNorm_le_of_bilinear (Bmat n) (le_of_lt Real.pi_pos) fun x y => ?_
  let m : ℕ := n / 2 + 1
  let xe : Fin m → ℝ := fun a => if h : 2 * a.val < n then x ⟨2 * a.val, h⟩ else 0
  let xo : Fin m → ℝ := fun a => if h : 2 * a.val + 1 < n then x ⟨2 * a.val + 1, h⟩ else 0
  let ye : Fin m → ℝ := fun a => if h : 2 * a.val < n then y ⟨2 * a.val, h⟩ else 0
  let yo : Fin m → ℝ := fun a => if h : 2 * a.val + 1 < n then y ⟨2 * a.val + 1, h⟩ else 0
  have hsum_split : ∑ i : Fin n, ∑ j : Fin n, x i * Bmat n i j * y j =
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then xe a * yo b / ((a.val : ℝ) - (b.val : ℝ)) else 0) +
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ye a * xo b / ((a.val : ℝ) - (b.val : ℝ)) else 0) := by
    rw [sum_fin_split_parity]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : 2 * a.val < n
      · rw [dif_pos ha, sum_fin_split_parity]
        have hzero_ev : ∑ b : Fin m,
            (if hb : 2 * b.val < n then x ⟨2 * a.val, ha⟩ * Bmat n ⟨2 * a.val, ha⟩ ⟨2 * b.val, hb⟩ * y ⟨2 * b.val, hb⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with hb
          · simp only [Bmat]
            have h1 : ¬ ((2 * a.val) % 2 = 0 ∧ (2 * b.val) % 2 = 1 ∧ 2 * a.val / 2 ≠ 2 * b.val / 2) := by omega
            have h2 : ¬ ((2 * a.val) % 2 = 1 ∧ (2 * b.val) % 2 = 0 ∧ 2 * a.val / 2 ≠ 2 * b.val / 2) := by omega
            rw [if_neg h1, if_neg h2, mul_zero, zero_mul]
          · rfl
        rw [hzero_ev, zero_add]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : 2 * b.val + 1 < n
        · rw [dif_pos hb]
          simp only [xe, yo, dif_pos ha, dif_pos hb, Bmat]
          by_cases hab : a ≠ b
          · rw [if_pos hab]
            have hcond : (2 * a.val) % 2 = 0 ∧ (2 * b.val + 1) % 2 = 1 ∧ 2 * a.val / 2 ≠ (2 * b.val + 1) / 2 := by
              refine ⟨by omega, by omega, ?_⟩
              have : a.val ≠ b.val := fun h => hab (Fin.ext h)
              omega
            rw [if_pos hcond]
            have hda : (2 * a.val / 2 : ℕ) = a.val := by omega
            have hdb : ((2 * b.val + 1) / 2 : ℕ) = b.val := by omega
            rw [hda, hdb]; ring
          · rw [if_neg hab]
            have h1 : ¬ ((2 * a.val) % 2 = 0 ∧ (2 * b.val + 1) % 2 = 1 ∧ 2 * a.val / 2 ≠ (2 * b.val + 1) / 2) := by
              have : a.val = b.val := congrArg Fin.val (not_ne_iff.mp hab); omega
            have h2 : ¬ ((2 * a.val) % 2 = 1 ∧ (2 * b.val + 1) % 2 = 0 ∧ 2 * a.val / 2 ≠ (2 * b.val + 1) / 2) := by omega
            rw [if_neg h1, if_neg h2, mul_zero, zero_mul]
        · rw [dif_neg hb]
          simp [yo, dif_neg hb]
      · rw [dif_neg ha]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [xe, dif_neg ha]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : 2 * b.val + 1 < n
      · rw [dif_pos hb, sum_fin_split_parity]
        have hzero_od : ∑ a : Fin m,
            (if ha : 2 * a.val + 1 < n then x ⟨2 * b.val + 1, hb⟩ * Bmat n ⟨2 * b.val + 1, hb⟩ ⟨2 * a.val + 1, ha⟩ * y ⟨2 * a.val + 1, ha⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · simp only [Bmat]
            have h1 : ¬ ((2 * b.val + 1) % 2 = 0 ∧ (2 * a.val + 1) % 2 = 1 ∧ (2 * b.val + 1) / 2 ≠ (2 * a.val + 1) / 2) := by omega
            have h2 : ¬ ((2 * b.val + 1) % 2 = 1 ∧ (2 * a.val + 1) % 2 = 0 ∧ (2 * b.val + 1) / 2 ≠ (2 * a.val + 1) / 2) := by omega
            rw [if_neg h1, if_neg h2, mul_zero, zero_mul]
          · rfl
        rw [hzero_od, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 2 * a.val < n
        · rw [dif_pos ha]
          simp only [ye, xo, dif_pos ha, dif_pos hb, Bmat]
          by_cases hab : a ≠ b
          · rw [if_pos hab]
            have h1 : ¬ ((2 * b.val + 1) % 2 = 0 ∧ (2 * a.val) % 2 = 1 ∧ (2 * b.val + 1) / 2 ≠ 2 * a.val / 2) := by omega
            have h2 : (2 * b.val + 1) % 2 = 1 ∧ (2 * a.val) % 2 = 0 ∧ (2 * b.val + 1) / 2 ≠ 2 * a.val / 2 := by
              refine ⟨by omega, by omega, ?_⟩
              have : a.val ≠ b.val := fun h => hab (Fin.ext h)
              omega
            rw [if_neg h1, if_pos h2]
            have hda : (2 * a.val / 2 : ℕ) = a.val := by omega
            have hdb : ((2 * b.val + 1) / 2 : ℕ) = b.val := by omega
            rw [hda, hdb]; ring
          · rw [if_neg hab]
            have h1 : ¬ ((2 * b.val + 1) % 2 = 0 ∧ (2 * a.val) % 2 = 1 ∧ (2 * b.val + 1) / 2 ≠ 2 * a.val / 2) := by omega
            have h2 : ¬ ((2 * b.val + 1) % 2 = 1 ∧ (2 * a.val) % 2 = 0 ∧ (2 * b.val + 1) / 2 ≠ 2 * a.val / 2) := by
              have : a.val = b.val := congrArg Fin.val (not_ne_iff.mp hab); omega
            rw [if_neg h1, if_neg h2, mul_zero, zero_mul]
        · rw [dif_neg ha]
          simp [ye, dif_neg ha]
      · rw [dif_neg hb]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [xo, dif_neg hb]
  have hx_sq : (∑ a : Fin m, xe a ^ 2) + (∑ a : Fin m, xo a ^ 2) = ∑ i : Fin n, x i ^ 2 := by
    rw [sum_fin_split_parity (fun i => x i ^ 2)]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> (dsimp only [xe, xo]; split_ifs <;> simp)
  have hy_sq : (∑ a : Fin m, ye a ^ 2) + (∑ a : Fin m, yo a ^ 2) = ∑ j : Fin n, y j ^ 2 := by
    rw [sum_fin_split_parity (fun j => y j ^ 2)]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> (dsimp only [ye, yo]; split_ifs <;> simp)
  have hb1 := hilbert_bilinear_bound xe yo
  have hb2 := hilbert_bilinear_bound ye xo
  have h2cs : Real.sqrt (∑ a : Fin m, xe a ^ 2) * Real.sqrt (∑ b : Fin m, yo b ^ 2) +
      Real.sqrt (∑ a : Fin m, ye a ^ 2) * Real.sqrt (∑ b : Fin m, xo b ^ 2) ≤
      Real.sqrt (∑ i : Fin n, x i ^ 2) * Real.sqrt (∑ j : Fin n, y j ^ 2) := by
    set A1 := ∑ a : Fin m, xe a ^ 2
    set A2 := ∑ a : Fin m, xo a ^ 2
    set B1 := ∑ a : Fin m, ye a ^ 2
    set B2 := ∑ a : Fin m, yo a ^ 2
    have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB2 : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← hx_sq, ← hy_sq]
    have hsq_le : (Real.sqrt A1 * Real.sqrt B2 + Real.sqrt B1 * Real.sqrt A2) ^ 2 ≤
        (Real.sqrt (A1 + A2) * Real.sqrt (B1 + B2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      have h1 : (Real.sqrt A1 * Real.sqrt B2) ^ 2 = A1 * B2 := by
        rw [mul_pow, Real.sq_sqrt hA1, Real.sq_sqrt hB2]
      have h2 : (Real.sqrt B1 * Real.sqrt A2) ^ 2 = B1 * A2 := by
        rw [mul_pow, Real.sq_sqrt hB1, Real.sq_sqrt hA2]
      have hcross : 0 ≤ (Real.sqrt A1 * Real.sqrt B1 - Real.sqrt A2 * Real.sqrt B2) ^ 2 := sq_nonneg _
      have h3 : (Real.sqrt A1 * Real.sqrt B1) ^ 2 = A1 * B1 := by
        rw [mul_pow, Real.sq_sqrt hA1, Real.sq_sqrt hB1]
      have h4 : (Real.sqrt A2 * Real.sqrt B2) ^ 2 = A2 * B2 := by
        rw [mul_pow, Real.sq_sqrt hA2, Real.sq_sqrt hB2]
      nlinarith
    have hnn1 : 0 ≤ Real.sqrt A1 * Real.sqrt B2 + Real.sqrt B1 * Real.sqrt A2 := by positivity
    have hnn2 : 0 ≤ Real.sqrt (A1 + A2) * Real.sqrt (B1 + B2) := by positivity
    nlinarith [sq_nonneg (Real.sqrt (A1 + A2) * Real.sqrt (B1 + B2) -
      (Real.sqrt A1 * Real.sqrt B2 + Real.sqrt B1 * Real.sqrt A2))]
  rw [hsum_split]
  calc |(∑ a : Fin m, ∑ b : Fin m, if a ≠ b then xe a * yo b / ((a.val : ℝ) - (b.val : ℝ)) else 0) +
        (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ye a * xo b / ((a.val : ℝ) - (b.val : ℝ)) else 0)|
      ≤ |∑ a : Fin m, ∑ b : Fin m, if a ≠ b then xe a * yo b / ((a.val : ℝ) - (b.val : ℝ)) else 0| +
        |∑ a : Fin m, ∑ b : Fin m, if a ≠ b then ye a * xo b / ((a.val : ℝ) - (b.val : ℝ)) else 0| :=
          abs_add_le _ _
    _ ≤ Real.pi * Real.sqrt (∑ a : Fin m, xe a ^ 2) * Real.sqrt (∑ b : Fin m, yo b ^ 2) +
        Real.pi * Real.sqrt (∑ a : Fin m, ye a ^ 2) * Real.sqrt (∑ b : Fin m, xo b ^ 2) :=
          add_le_add hb1 hb2
    _ = Real.pi * (Real.sqrt (∑ a : Fin m, xe a ^ 2) * Real.sqrt (∑ b : Fin m, yo b ^ 2) +
        Real.sqrt (∑ a : Fin m, ye a ^ 2) * Real.sqrt (∑ b : Fin m, xo b ^ 2)) := by ring
    _ ≤ Real.pi * (Real.sqrt (∑ i : Fin n, x i ^ 2) * Real.sqrt (∑ j : Fin n, y j ^ 2)) :=
          mul_le_mul_of_nonneg_left h2cs (le_of_lt Real.pi_pos)
    _ = Real.pi * Real.sqrt (∑ i : Fin n, x i ^ 2) * Real.sqrt (∑ j : Fin n, y j ^ 2) := by ring

private lemma Bmat_norm_ge_one {n : ℕ} (hn : 4 ≤ n) : 1 ≤ ‖Bmat n‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n => if j.val = 1 then (1 : ℝ) else 0)
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin n, ‖v j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp [v]
      · intro j _ hj
        have : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp [v, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.sqrt_one]
  have hmv : ‖Matrix.toEuclideanLin (Bmat n) v‖ ≤ ‖Bmat n‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (Bmat n)).toContinuousLinearMap v
  rw [hv_norm, mul_one] at hmv
  have h2 : (Matrix.toEuclideanLin (Bmat n) v) ⟨2, by omega⟩ = 1 := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp only [v, ite_true, mul_one, Bmat]
      norm_num
    · intro j _ hj
      have : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp [v, this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hle : |(Matrix.toEuclideanLin (Bmat n) v) ⟨2, by omega⟩| ≤ ‖Matrix.toEuclideanLin (Bmat n) v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanLin (Bmat n) v) ⟨2, by omega⟩
  rw [h2, abs_one] at hle
  exact hle.trans hmv

private lemma log_le_harmonic (k : ℕ) :
    Real.log ((k : ℝ) + 1) ≤ ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1)⁻¹ := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [← Real.log_div (ne_of_gt hm2) (ne_of_gt hm1)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      have heq : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = ((m : ℝ) + 1)⁻¹ := by
        field_simp [ne_of_gt hm1]; ring
      rwa [heq] at hle
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma harmonic_le_one_add_log (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log (k : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_range_succ]
      have hih := ih hm
      have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hle := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
        rw [Real.log_div (ne_of_gt hm0) (ne_of_gt hm1)] at hle
        have heq : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) + 1)⁻¹ := by
          field_simp [ne_of_gt hm1]; ring
        linarith
      push_cast
      linarith

private lemma Lmat_norm_ge {n : ℕ} (hn : 16 ≤ n) :
    (1 / 5 : ℝ) * Real.log (n : ℝ) ≤ ‖Lmat n‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n => if j.val % 2 = 1 then (1 : ℝ) else 0)
  have hv_sq : ‖v‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            simp only [v]; split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  have hmv : ‖Matrix.toEuclideanLin (Lmat n) v‖ ≤ ‖Lmat n‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin (Lmat n)).toContinuousLinearMap v
  let m : ℕ := n / 2
  let m₀ : ℕ := m / 2
  have hm_ge : 8 ≤ m := by omega
  have hm₀_ge : 4 ≤ m₀ := by omega
  have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((m₀ : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : Real.sqrt (n : ℝ) ≤ (m₀ : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h4 : n ≤ 4 * (m₀ + 1) := by omega
      have hmul : 4 * (m₀ + 1) ≤ (m₀ + 1) * (m₀ + 1) :=
        Nat.mul_le_mul_right (m₀ + 1) (by omega)
      have hnat : n ≤ (m₀ + 1) ^ 2 := by nlinarith
      exact_mod_cast hnat
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.log ((m₀ : ℝ) + 1) :=
      Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsq
    rw [Real.log_sqrt (le_of_lt hn_pos)] at h1
    linarith
  have hcoord : ∀ (a : ℕ) (ha : a < m),
      Real.log ((a : ℝ) + 1) ≤ (Matrix.toEuclideanLin (Lmat n) v) ⟨2 * a, by dsimp [m] at ha; omega⟩ := by
    intro a ha
    have ha_lt : 2 * a < n := by dsimp [m] at ha; omega
    have hval : (Matrix.toEuclideanLin (Lmat n) v) ⟨2 * a, ha_lt⟩ =
        ∑ k ∈ Finset.range a, ((k : ℝ) + 1)⁻¹ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val % 2 = 1 ∧ j.val / 2 < a)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_bij (fun j _ => a - 1 - j.val / 2) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j1 hj1 j2 hj2 heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          let b := a - 1 - k
          refine ⟨⟨2 * b + 1, by omega⟩, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · dsimp only [b]; omega
        · intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hle : j ≤ ⟨2 * a, ha_lt⟩ := Fin.mk_le_mk.mpr (by omega)
          have hcond : (2 * a) % 2 = 0 ∧ j.val % 2 = 1 ∧ (2 * a) / 2 ≠ j.val / 2 := by omega
          simp only [Lmat, if_pos hle, Bmat, if_pos hcond, v,
            if_pos hj.1, mul_one]
          have hda : (2 * a / 2 : ℕ) = a := by omega
          rw [hda, one_div]
          congr 1
          have hnat : a = (a - 1 - j.val / 2) + 1 + j.val / 2 := by omega
          have hcast : (a : ℝ) = ((a - 1 - j.val / 2 : ℕ) : ℝ) + 1 + (j.val / 2 : ℕ) := by
            exact_mod_cast hnat
          linarith
      · intro j _ hjS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjS
        by_cases hodd : j.val % 2 = 1
        · have hge : a ≤ j.val / 2 := hjS hodd
          have hnotle : ¬ (j ≤ ⟨2 * a, ha_lt⟩) := by
            intro hle; have := Fin.mk_le_mk.mp hle; omega
          simp [Lmat, if_neg hnotle]
        · simp [v, if_neg hodd]
    rw [hval]
    exact log_le_harmonic a
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  let T : Finset (Fin n) := (Finset.Ico m₀ m).image (fun a => if h : 2 * a < n then ⟨2 * a, h⟩ else ⟨0, by omega⟩)
  have hT_card : T.card = m - m₀ := by
    rw [Finset.card_image_of_injOn]
    · exact Nat.card_Ico m₀ m
    · intro a1 ha1 a2 ha2 heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha1 ha2
      have hlt1 : 2 * a1 < n := by omega
      have hlt2 : 2 * a2 < n := by omega
      dsimp only at heq
      rw [dif_pos hlt1, dif_pos hlt2] at heq
      have hv : 2 * a1 = 2 * a2 := congrArg Fin.val heq
      omega
  have hw_sq : ((1 / 5 : ℝ) * Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ ‖Matrix.toEuclideanLin (Lmat n) v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : ∑ i ∈ T, ‖(Matrix.toEuclideanLin (Lmat n) v) i‖ ^ 2 ≤
        ∑ i : Fin n, ‖(Matrix.toEuclideanLin (Lmat n) v) i‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hT_lb : ∑ _i ∈ T, ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤
        ∑ i ∈ T, ‖(Matrix.toEuclideanLin (Lmat n) v) i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
      rw [Finset.mem_Ico] at ha
      have hlta : 2 * a < n := by omega
      rw [dif_pos hlta]
      have ha_log : Real.log ((m₀ : ℝ) + 1) ≤ Real.log ((a : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m₀ + 1 ≤ a + 1))
      have hci : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (Matrix.toEuclideanLin (Lmat n) v) ⟨2 * a, hlta⟩ :=
        hlog_ge.trans (ha_log.trans (hcoord a ha.2))
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul, hT_card] at hT_lb
    have hcard_ge : (n : ℝ) / 5 ≤ ((m - m₀ : ℕ) : ℝ) := by
      have : n ≤ 5 * (m - m₀) := by omega
      have hcast : (n : ℝ) ≤ 5 * ((m - m₀ : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hstep : ((1 / 5 : ℝ) * Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤
        ((m - m₀ : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2 := by
      have hsq_nn : 0 ≤ ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    exact hstep.trans (hT_lb.trans hsub)
  have hmv_sq : ((1 / 5 : ℝ) * Real.log (n : ℝ)) ^ 2 * (n : ℝ) ≤ ‖Lmat n‖ ^ 2 * (n : ℝ) := by
    have h1 : ‖Matrix.toEuclideanLin (Lmat n) v‖ ^ 2 ≤ (‖Lmat n‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmv 2
    have h2 : (‖Lmat n‖ * ‖v‖) ^ 2 = ‖Lmat n‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    have h3 : ‖Lmat n‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖Lmat n‖ ^ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq : ((1 / 5 : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ ‖Lmat n‖ ^ 2 :=
    le_of_mul_le_mul_right hmv_sq hn_pos
  have hL_nn : 0 ≤ ‖Lmat n‖ := norm_nonneg _
  nlinarith

private lemma Lmat_norm_le {n : ℕ} (hn : 16 ≤ n) :
    ‖Lmat n‖ ≤ 2 * Real.log (n : ℝ) := by
  have hH_le : ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ ≤ 2 * Real.log (n : ℝ) := by
    have h1 := harmonic_le_one_add_log n (by omega)
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hrow : ∀ i : Fin n, ∑ j : Fin n, |Lmat n i j| ≤ 2 * Real.log (n : ℝ) := by
    intro i
    have hsub : ∑ j : Fin n, |Lmat n i j| ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≤ i ∧ i.val % 2 ≠ j.val % 2 ∧ i.val / 2 ≠ j.val / 2)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hinj : Set.InjOn (fun j : Fin n => i.val / 2 - j.val / 2 - 1) (S : Set (Fin n)) := by
          intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have hle1 : j1.val ≤ i.val := Fin.mk_le_mk.mp hj1.1
          have hle2 : j2.val ≤ i.val := Fin.mk_le_mk.mp hj2.1
          have hlt1 : j1.val / 2 < i.val / 2 := by omega
          have hlt2 : j2.val / 2 < i.val / 2 := by omega
          have hpar : j1.val % 2 = j2.val % 2 := by omega
          have hdiv : i.val / 2 - j1.val / 2 - 1 = i.val / 2 - j2.val / 2 - 1 := heq
          exact Fin.ext (by omega)
        calc ∑ j ∈ S, |Lmat n i j|
            = ∑ j ∈ S, (((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1)⁻¹ := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hle : j.val ≤ i.val := Fin.mk_le_mk.mp hj.1
                have hlt : j.val / 2 < i.val / 2 := by omega
                have hdiff : ((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ) =
                    ((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1 := by
                  have hnat : i.val / 2 = (i.val / 2 - j.val / 2 - 1) + 1 + j.val / 2 := by omega
                  have hcast : ((i.val / 2 : ℕ) : ℝ) =
                      ((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1 + ((j.val / 2 : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  linarith
                simp only [Lmat, if_pos hj.1, Bmat]
                by_cases h1 : i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2
                · rw [if_pos h1, hdiff, one_div, abs_of_pos (by positivity)]
                · have h2 : i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 := by omega
                  rw [if_neg h1, if_pos h2, one_div, abs_inv]
                  have hneg : ((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ) =
                      -(((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1) := by linarith
                  rw [hneg, abs_neg, abs_of_pos (by positivity)]
          _ = ∑ k ∈ S.image (fun j : Fin n => i.val / 2 - j.val / 2 - 1), ((k : ℝ) + 1)⁻¹ :=
                (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) + 1)⁻¹) hinj).symm
          _ ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
                exact Finset.mem_range.mpr (by omega)
      · intro j _ hjS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hjS
        by_cases hji : j ≤ i
        · have hnot : ¬ (i.val % 2 ≠ j.val % 2 ∧ i.val / 2 ≠ j.val / 2) := fun h => hjS hji h.1 h.2
          simp only [Lmat, if_pos hji, Bmat]
          have h1 : ¬ (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2) := by omega
          have h2 : ¬ (i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2) := by omega
          rw [if_neg h1, if_neg h2, abs_zero]
        · simp [Lmat, if_neg hji]
    exact hsub.trans hH_le
  have hcol : ∀ j : Fin n, ∑ i : Fin n, |Lmat n i j| ≤ 2 * Real.log (n : ℝ) := by
    intro j
    have hsub : ∑ i : Fin n, |Lmat n i j| ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
      let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => j ≤ i ∧ i.val % 2 ≠ j.val % 2 ∧ i.val / 2 ≠ j.val / 2)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hinj : Set.InjOn (fun i : Fin n => i.val / 2 - j.val / 2 - 1) (S : Set (Fin n)) := by
          intro i1 hi1 i2 hi2 heq
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          have hle1 : j.val ≤ i1.val := Fin.mk_le_mk.mp hi1.1
          have hle2 : j.val ≤ i2.val := Fin.mk_le_mk.mp hi2.1
          have hlt1 : j.val / 2 < i1.val / 2 := by omega
          have hlt2 : j.val / 2 < i2.val / 2 := by omega
          have hpar : i1.val % 2 = i2.val % 2 := by omega
          have hdiv : i1.val / 2 - j.val / 2 - 1 = i2.val / 2 - j.val / 2 - 1 := heq
          exact Fin.ext (by omega)
        calc ∑ i ∈ S, |Lmat n i j|
            = ∑ i ∈ S, (((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1)⁻¹ := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hle : j.val ≤ i.val := Fin.mk_le_mk.mp hi.1
                have hlt : j.val / 2 < i.val / 2 := by omega
                have hdiff : ((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ) =
                    ((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1 := by
                  have hnat : i.val / 2 = (i.val / 2 - j.val / 2 - 1) + 1 + j.val / 2 := by omega
                  have hcast : ((i.val / 2 : ℕ) : ℝ) =
                      ((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1 + ((j.val / 2 : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  linarith
                simp only [Lmat, if_pos hi.1, Bmat]
                by_cases h1 : i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2
                · rw [if_pos h1, hdiff, one_div, abs_of_pos (by positivity)]
                · have h2 : i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2 := by omega
                  rw [if_neg h1, if_pos h2, one_div, abs_inv]
                  have hneg : ((j.val / 2 : ℕ) : ℝ) - ((i.val / 2 : ℕ) : ℝ) =
                      -(((i.val / 2 - j.val / 2 - 1 : ℕ) : ℝ) + 1) := by linarith
                  rw [hneg, abs_neg, abs_of_pos (by positivity)]
          _ = ∑ k ∈ S.image (fun i : Fin n => i.val / 2 - j.val / 2 - 1), ((k : ℝ) + 1)⁻¹ :=
                (Finset.sum_image (f := fun k : ℕ => ((k : ℝ) + 1)⁻¹) hinj).symm
          _ ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro k hk
                rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
                exact Finset.mem_range.mpr (by omega)
      · intro i _ hiS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hiS
        by_cases hji : j ≤ i
        · have hnot : ¬ (i.val % 2 ≠ j.val % 2 ∧ i.val / 2 ≠ j.val / 2) := fun h => hiS hji h.1 h.2
          simp only [Lmat, if_pos hji, Bmat]
          have h1 : ¬ (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 ≠ j.val / 2) := by omega
          have h2 : ¬ (i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≠ j.val / 2) := by omega
          rw [if_neg h1, if_neg h2, abs_zero]
        · simp [Lmat, if_neg hji]
    exact hsub.trans hH_le
  have hK_nn : 0 ≤ 2 * Real.log (n : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  refine l2_opNorm_le_of_bilinear (Lmat n) hK_nn fun x y => ?_
  have h1 : |∑ i : Fin n, ∑ j : Fin n, x i * Lmat n i j * y j| ≤
      ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * (|x i| * |y j|) := by
    calc |∑ i : Fin n, ∑ j : Fin n, x i * Lmat n i j * y j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, x i * Lmat n i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i * Lmat n i j * y j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * (|x i| * |y j|) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_mul]; ring
  set X := Real.sqrt (∑ i : Fin n, x i ^ 2)
  set Y := Real.sqrt (∑ j : Fin n, y j ^ 2)
  have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  by_cases hX0 : X = 0
  · have hx0 : ∀ i : Fin n, x i = 0 := by
      have hs_nn : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
      have hs0 : ∑ i : Fin n, x i ^ 2 = 0 := by
        have hsq := Real.sq_sqrt hs_nn
        change X ^ 2 = ∑ i : Fin n, x i ^ 2 at hsq
        rw [hX0] at hsq; linarith
      intro i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k))).mp hs0 i (Finset.mem_univ i))
    simp [hx0, hX0]
  · by_cases hY0 : Y = 0
    · have hy0 : ∀ j : Fin n, y j = 0 := by
        have hs_nn : 0 ≤ ∑ j : Fin n, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (y j)
        have hs0 : ∑ j : Fin n, y j ^ 2 = 0 := by
          have hsq := Real.sq_sqrt hs_nn
          change Y ^ 2 = ∑ j : Fin n, y j ^ 2 at hsq
          rw [hY0] at hsq; linarith
        intro j
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (y k))).mp hs0 j (Finset.mem_univ j))
      simp [hy0, hY0]
    · have hX_pos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
      have hY_pos : 0 < Y := lt_of_le_of_ne hY_nn (Ne.symm hY0)
      have hamgm : ∀ i j : Fin n, |x i| * |y j| ≤ (1 / 2 : ℝ) * (Y / X * x i ^ 2 + X / Y * y j ^ 2) := by
        intro i j
        have hsq : 0 ≤ (Real.sqrt (Y / X) * |x i| - Real.sqrt (X / Y) * |y j|) ^ 2 := sq_nonneg _
        have h1 : Real.sqrt (Y / X) ^ 2 = Y / X := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (X / Y) ^ 2 = X / Y := Real.sq_sqrt (by positivity)
        have h3 : Real.sqrt (Y / X) * Real.sqrt (X / Y) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (Y / X) * (X / Y) = 1 := by field_simp [ne_of_gt hX_pos, ne_of_gt hY_pos]
          rw [this, Real.sqrt_one]
        have hxsq : |x i| ^ 2 = x i ^ 2 := sq_abs _
        have hysq : |y j| ^ 2 = y j ^ 2 := sq_abs _
        have hexp : (Real.sqrt (Y / X) * |x i| - Real.sqrt (X / Y) * |y j|) ^ 2 =
            Y / X * x i ^ 2 + X / Y * y j ^ 2 - 2 * |x i| * |y j| := by
          calc (Real.sqrt (Y / X) * |x i| - Real.sqrt (X / Y) * |y j|) ^ 2
              = Real.sqrt (Y / X) ^ 2 * |x i| ^ 2 + Real.sqrt (X / Y) ^ 2 * |y j| ^ 2 -
                2 * (Real.sqrt (Y / X) * Real.sqrt (X / Y)) * (|x i| * |y j|) := by ring
            _ = Y / X * x i ^ 2 + X / Y * y j ^ 2 - 2 * |x i| * |y j| := by
                rw [h1, h2, h3, hxsq, hysq]; ring
        linarith
      have h2 : ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * (|x i| * |y j|) ≤
          (1 / 2 : ℝ) * (Y / X * ∑ i : Fin n, (∑ j : Fin n, |Lmat n i j|) * x i ^ 2 +
            X / Y * ∑ j : Fin n, (∑ i : Fin n, |Lmat n i j|) * y j ^ 2) := by
        have hstep : ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * (|x i| * |y j|) ≤
            ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * ((1 / 2 : ℝ) * (Y / X * x i ^ 2 + X / Y * y j ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hamgm i j) (abs_nonneg _)
        have hrew : ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * ((1 / 2 : ℝ) * (Y / X * x i ^ 2 + X / Y * y j ^ 2)) =
            (1 / 2 : ℝ) * (Y / X * ∑ i : Fin n, (∑ j : Fin n, |Lmat n i j|) * x i ^ 2 +
              X / Y * ∑ j : Fin n, (∑ i : Fin n, |Lmat n i j|) * y j ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hA : ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * ((1 / 2 : ℝ) * (Y / X * x i ^ 2)) =
              (1 / 2 : ℝ) * (Y / X * ∑ i : Fin n, (∑ j : Fin n, |Lmat n i j|) * x i ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hB : ∑ i : Fin n, ∑ j : Fin n, |Lmat n i j| * ((1 / 2 : ℝ) * (X / Y * y j ^ 2)) =
              (1 / 2 : ℝ) * (X / Y * ∑ j : Fin n, (∑ i : Fin n, |Lmat n i j|) * y j ^ 2) := by
            rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hA, hB]
        linarith
      have h3 : ∑ i : Fin n, (∑ j : Fin n, |Lmat n i j|) * x i ^ 2 ≤ 2 * Real.log (n : ℝ) * X ^ 2 := by
        calc ∑ i : Fin n, (∑ j : Fin n, |Lmat n i j|) * x i ^ 2
            ≤ ∑ i : Fin n, (2 * Real.log (n : ℝ)) * x i ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
          _ = 2 * Real.log (n : ℝ) * ∑ i : Fin n, x i ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = 2 * Real.log (n : ℝ) * X ^ 2 := by
              rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h4 : ∑ j : Fin n, (∑ i : Fin n, |Lmat n i j|) * y j ^ 2 ≤ 2 * Real.log (n : ℝ) * Y ^ 2 := by
        calc ∑ j : Fin n, (∑ i : Fin n, |Lmat n i j|) * y j ^ 2
            ≤ ∑ j : Fin n, (2 * Real.log (n : ℝ)) * y j ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
          _ = 2 * Real.log (n : ℝ) * ∑ j : Fin n, y j ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = 2 * Real.log (n : ℝ) * Y ^ 2 := by
              rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h5 : (1 / 2 : ℝ) * (Y / X * (2 * Real.log (n : ℝ) * X ^ 2) +
          X / Y * (2 * Real.log (n : ℝ) * Y ^ 2)) = 2 * Real.log (n : ℝ) * X * Y := by
        field_simp [ne_of_gt hX_pos, ne_of_gt hY_pos]; ring
      have hYX_nn : 0 ≤ Y / X := by positivity
      have hXY_nn : 0 ≤ X / Y := by positivity
      nlinarith

private theorem main_proof :
    ∃ B : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ n, (B n).IsSymm) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
        let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
          if j ≤ i then B n i j else 0
        0 < ‖B n‖ ∧ c * ‖B n‖ * Real.log (n : ℝ) ≤ ‖L‖ ∧
          ‖L‖ ≤ C * ‖B n‖ * Real.log (n : ℝ) := by
  refine ⟨Bmat, Bmat_isSymm, 1 / (5 * Real.pi), 2, by positivity, by norm_num, 16, fun n hn => ?_⟩
  have hB_ge : 1 ≤ ‖Bmat n‖ := Bmat_norm_ge_one (by omega)
  have hB_le : ‖Bmat n‖ ≤ Real.pi := Bmat_norm_le_pi n
  have hL_ge : (1 / 5 : ℝ) * Real.log (n : ℝ) ≤ ‖Lmat n‖ := Lmat_norm_ge hn
  have hL_le : ‖Lmat n‖ ≤ 2 * Real.log (n : ℝ) := Lmat_norm_le hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨by linarith, ?_, ?_⟩
  · have hmul : 1 / (5 * Real.pi) * ‖Bmat n‖ ≤ 1 / 5 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 1 / (5 * Real.pi) * ‖Bmat n‖ ≤ 1 / (5 * Real.pi) * Real.pi :=
            mul_le_mul_of_nonneg_left hB_le (by positivity)
        _ = 1 / 5 := by field_simp [ne_of_gt hpi]
    exact (mul_le_mul_of_nonneg_right hmul hlog_nn).trans hL_ge
  · have hmul : 2 * Real.log (n : ℝ) ≤ 2 * ‖Bmat n‖ * Real.log (n : ℝ) := by nlinarith
    exact hL_le.trans hmul

end OMA.S_mo_389690_Proof

theorem OMA.solution : type_of% @OMA.S_mo_389690.main :=
  OMA.S_mo_389690_Proof.main_proof
