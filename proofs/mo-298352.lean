import OMAStatements.S_mo_298352
import Mathlib

open OMA.S_mo_298352

theorem OMA.solution : type_of% @OMA.S_mo_298352.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Harmonic Beltrami bijection, norm, WP isometry, and harmonicity
    intro y q q₁ q₂ μ hy
    have hy2 : y ^ 2 ≠ 0 := by positivity
    have hinv1 : beltToQuad y (harmBelt y q) = q := by
      unfold beltToQuad harmBelt
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_left_comm,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hy2, Complex.ofReal_one, mul_one]
    have hinv2 : harmBelt y (beltToQuad y μ) = μ := by
      unfold harmBelt beltToQuad
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_left_comm,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hy2, Complex.ofReal_one, mul_one]
    have hnorm : ‖harmBelt y q‖ = y ^ 2 * ‖q‖ := by
      unfold harmBelt; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y), norm_star]
    have hlt1 : ‖harmBelt y q‖ < 1 ↔ ‖q‖ < (y ^ 2)⁻¹ := by
      rw [hnorm]
      constructor
      · intro h
        have h' : y ^ 2 * ‖q‖ < y ^ 2 * (y ^ 2)⁻¹ := by rwa [mul_inv_cancel₀ hy2]
        exact (mul_lt_mul_iff_right₀ (by positivity : 0 < y ^ 2)).mp h'
      · intro h
        have h' := mul_lt_mul_of_pos_left h (by positivity : 0 < y ^ 2)
        rwa [mul_inv_cancel₀ hy2] at h'
    have hisom : harmBelt y q₁ * star (harmBelt y q₂) * (((y ^ 2)⁻¹ : ℝ) : ℂ) =
        star q₁ * q₂ * ((y ^ 2 : ℝ) : ℂ) := by
      unfold harmBelt
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      have hc : ((y ^ 2 : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ) * (((y ^ 2)⁻¹ : ℝ) : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ hy2, mul_one]
      calc ((y ^ 2 : ℝ) : ℂ) * star q₁ * (q₂ * ((y ^ 2 : ℝ) : ℂ)) * (((y ^ 2)⁻¹ : ℝ) : ℂ)
          = star q₁ * q₂ * (((y ^ 2 : ℝ) : ℂ) * ((y ^ 2 : ℝ) : ℂ) * (((y ^ 2)⁻¹ : ℝ) : ℂ)) := by ring
        _ = star q₁ * q₂ * ((y ^ 2 : ℝ) : ℂ) := by rw [hc]
    have hharm : deriv (fun s : ℝ => (((s ^ 2)⁻¹ : ℝ) : ℂ) * harmBelt s q) y = 0 := by
      have hev : (fun s : ℝ => (((s ^ 2)⁻¹ : ℝ) : ℂ) * harmBelt s q) =ᶠ[nhds y] fun _ => star q := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
        unfold harmBelt
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), Complex.ofReal_one, one_mul]
      rw [hev.deriv_eq, deriv_const]
    exact ⟨hinv1, hinv2, hnorm, hlt1, hisom, hharm⟩
  · -- (2) PSL(2, ℝ) conformal invariance of y^2 ‖q‖
    intro a b c d z q hdet hne
    dsimp only
    set denom : ℂ := (c : ℂ) * z + (d : ℂ)
    have hns_pos : 0 < Complex.normSq denom := Complex.normSq_pos.mpr hne
    have him : (((a : ℂ) * z + (b : ℂ)) / denom).im = z.im / Complex.normSq denom := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
      simp only [denom, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        zero_mul, sub_zero, zero_add, add_zero, mul_zero]
      have hns' : Complex.normSq ((c : ℂ) * z + (d : ℂ)) ≠ 0 := hns_pos.ne'
      field_simp [hns']
      linear_combination z.im * hdet
    have hdw_norm : ‖q / (denom ^ (-2 : ℤ)) ^ 2‖ = ‖q‖ * Complex.normSq denom ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow, zpow_neg, inv_inv, zpow_two, norm_mul, norm_pow, norm_mul, ← sq,
        Complex.normSq_eq_norm_sq]
    have hinv : (((a : ℂ) * z + (b : ℂ)) / denom).im ^ 2 * ‖q / (denom ^ (-2 : ℤ)) ^ 2‖ =
        z.im ^ 2 * ‖q‖ := by
      rw [him, hdw_norm]; field_simp [hns_pos.ne']
    exact ⟨him, hinv⟩
  · -- (3) Unique L^2-norm minimality of harmonic Beltrami representatives
    intro m w μh ν hw horth
    have hnorm_re : ∀ x : Fin m → ℂ, (wpInner m w x x).re =
        ∑ i : Fin m, w i * ((x i).re ^ 2 + (x i).im ^ 2) := fun x => by
      unfold wpInner; simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hconj_orth : (wpInner m w ν μh).re = 0 := by
      have h : star (wpInner m w μh ν) = wpInner m w ν μh := by
        unfold wpInner; rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [star_mul, Complex.conj_ofReal]; ring
      rw [← h, horth, star_zero, Complex.zero_re]
    have hpyth : (wpInner m w (μh + ν) (μh + ν)).re =
        (wpInner m w μh μh).re + (wpInner m w ν ν).re := by
      have hexp : wpInner m w (μh + ν) (μh + ν) =
          wpInner m w μh μh + wpInner m w μh ν + wpInner m w ν μh + wpInner m w ν ν := by
        unfold wpInner
        simp only [Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, horth, hconj_orth]
      simp
    have hnn : 0 ≤ (wpInner m w ν ν).re := by
      rw [hnorm_re]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (by positivity)
    have hle : (wpInner m w μh μh).re ≤ (wpInner m w (μh + ν) (μh + ν)).re := by linarith
    have heq : (wpInner m w (μh + ν) (μh + ν)).re = (wpInner m w μh μh).re ↔ ν = 0 := by
      constructor
      · intro h
        have hz : (wpInner m w ν ν).re = 0 := by linarith
        rw [hnorm_re] at hz
        ext i
        have hle_i := Finset.single_le_sum (f := fun j : Fin m => w j * ((ν j).re ^ 2 + (ν j).im ^ 2))
          (fun j _ => mul_nonneg (hw j).le (by positivity)) (Finset.mem_univ i)
        have hi0 : w i * ((ν i).re ^ 2 + (ν i).im ^ 2) = 0 := by
          nlinarith [mul_nonneg (hw i).le (show 0 ≤ (ν i).re ^ 2 + (ν i).im ^ 2 by positivity)]
        have hsq : (ν i).re ^ 2 + (ν i).im ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (hw i).ne'
        exact Complex.ext (by simp; nlinarith [sq_nonneg (ν i).re, sq_nonneg (ν i).im])
          (by simp; nlinarith [sq_nonneg (ν i).re, sq_nonneg (ν i).im])
      · rintro rfl; simp
    exact ⟨hpyth, hle, heq⟩
