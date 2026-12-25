import OMAStatements.S_mo_298352

open OMA.S_mo_298352

private theorem belt_cancel (s : ℝ) (q : ℂ) (hs : s ≠ 0) :
    (((s ^ 2)⁻¹ : ℝ) : ℂ) * harmBelt s q = star q := by
  have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [harmBelt, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_298352.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro y q q₁ q₂ μ hy
    have hpos : 0 < y ^ 2 := by positivity
    have hc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hn : ‖harmBelt y q‖ = y ^ 2 * ‖q‖ := by
      rw [harmBelt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, norm_star]
    refine ⟨?_, ?_, hn, ?_, ?_, ?_⟩
    · simp [beltToQuad, harmBelt, star_mul]
      field_simp
    · simp [beltToQuad, harmBelt, star_mul]
      field_simp
    · rw [hn, ← one_div, lt_div_iff₀ hpos, mul_comm]
    · simp [harmBelt, star_mul]
      field_simp
      <;> ring
    · have he : (fun s : ℝ => (((s ^ 2)⁻¹ : ℝ) : ℂ) * harmBelt s q)
          =ᶠ[nhds y] fun _ => star q := by
        filter_upwards [Ioi_mem_nhds hy] with s hs
        exact belt_cancel s q (ne_of_gt hs)
      rw [he.deriv_eq, deriv_const]
  · intro a b c d z q hdet hden
    dsimp only
    let v := (c : ℂ) * z + (d : ℂ)
    have hsq : Complex.normSq v = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm]
    have him : (((a : ℂ) * z + (b : ℂ)) / v).im =
        z.im / Complex.normSq v := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      dsimp [v]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination z.im * hdet
    change _ = _ ∧ (((a : ℂ) * z + (b : ℂ)) / v).im ^ 2 *
      ‖q / (v ^ (-2 : ℤ)) ^ 2‖ = _
    refine ⟨him, ?_⟩
    rw [him, hsq, norm_div, norm_pow, norm_zpow]
    have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hden
    rw [show (-2 : ℤ) = -(2 : ℕ) by decide, zpow_neg, zpow_natCast]
    field_simp
    <;> ring
  · intro m w μh ν hw horth
    let E : (Fin m → ℂ) → ℝ := fun x => (wpInner m w x x).re
    have energy (x : Fin m → ℂ) :
        E x = ∑ i, w i * ((x i).re ^ 2 + (x i).im ^ 2) := by
      simp only [E, wpInner, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hcross : ∑ i, w i * ((μh i).re * (ν i).re + (μh i).im * (ν i).im) = 0 := by
      have h := congrArg Complex.re horth
      simp only [wpInner, Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hadd : E (μh + ν) = E μh + E ν := by
      rw [energy, energy, energy, ← Finset.sum_add_distrib]
      have hp : ∀ i : Fin m, w i * (((μh + ν) i).re ^ 2 + ((μh + ν) i).im ^ 2) =
          (w i * ((μh i).re ^ 2 + (μh i).im ^ 2) + w i * ((ν i).re ^ 2 + (ν i).im ^ 2)) +
            2 * (w i * ((μh i).re * (ν i).re + (μh i).im * (ν i).im)) := by
        intro i
        simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
        ring
      simp_rw [hp]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    have hnon (i : Fin m) : 0 ≤ w i * ((ν i).re ^ 2 + (ν i).im ^ 2) :=
      mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change E (μh + ν) = E μh + E ν ∧ E μh ≤ E (μh + ν) ∧
      (E (μh + ν) = E μh ↔ ν = 0)
    refine ⟨hadd, ?_, ?_⟩
    · have hh : 0 ≤ E ν := by
        rw [energy]
        exact Finset.sum_nonneg fun i _ => hnon i
      linarith
    · rw [hadd, add_eq_left, energy, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)]
      constructor
      · intro h
        funext i
        have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hw i).ne'
        apply Complex.ext
        · simp only [Pi.zero_apply, Complex.zero_re]
          nlinarith [sq_nonneg (ν i).im]
        · simp only [Pi.zero_apply, Complex.zero_im]
          nlinarith [sq_nonneg (ν i).re]
      · rintro rfl
        simp
