import OMAStatements.S_mo_283355
import Mathlib

private lemma mobius_im (a b c d : ℝ) (z : ℂ) (hdet : a * d - b * c = 1) (hz : 0 < z.im) :
    ((c : ℂ) * z + (d : ℂ)) ≠ 0 ∧
    (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
      z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 ∧
    0 < (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im := by
  have hden_ne : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    rcases him with hc | hzi
    · have hre := congrArg Complex.re h0
      simp [hc] at hre
      simp [hc, hre] at hdet
    · linarith
  have him_eq : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
      z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    have hnum : ((a : ℂ) * z + b).im * ((c : ℂ) * z + d).re -
        ((a : ℂ) * z + b).re * ((c : ℂ) * z + d).im = z.im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
      linear_combination z.im * hdet
    rw [← sub_div, hnum]
  refine ⟨hden_ne, him_eq, ?_⟩
  rw [him_eq]
  exact div_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hden_ne))

theorem OMA.solution : type_of% @OMA.S_mo_283355.main := by
  refine ⟨mobius_im, ?_, ?_, ?_⟩
  · -- 2. Floor inequality iff norm product >= 1
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ z₁ z₂ h1 h2 hz₁ hz₂
    obtain ⟨hn1, hi1, _⟩ := mobius_im a₁ b₁ c₁ d₁ z₁ h1 hz₁
    obtain ⟨hn2, hi2, _⟩ := mobius_im a₂ b₂ c₂ d₂ z₂ h2 hz₂
    rw [hi1, hi2, div_mul_div_comm]
    have hD : 0 < ‖(c₁ : ℂ) * z₁ + d₁‖ ^ 2 * ‖(c₂ : ℂ) * z₂ + d₂‖ ^ 2 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn1)) (sq_pos_of_pos (norm_pos_iff.mpr hn2))
    rw [div_le_iff₀ hD]
    have hP : 0 < z₁.im * z₂.im := mul_pos hz₁ hz₂
    constructor <;> intro h <;> nlinarith
  · -- 3. Unit height invariance
    intro ε₁ ε₂ z₁ z₂ hε
    calc (ε₁ ^ 2 * z₁.im) * (ε₂ ^ 2 * z₂.im)
        = (ε₁ * ε₂) ^ 2 * (z₁.im * z₂.im) := by ring
      _ = z₁.im * z₂.im := by rw [hε]; ring
  · -- 4. Cusp floor product bound for c_1 = c_2 = 1
    intro z₁ z₂ hz₁ hz₂
    have h1 : ‖z₁‖ ^ 2 = z₁.re ^ 2 + z₁.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖z₂‖ ^ 2 = z₂.re ^ 2 + z₂.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, h2]
    refine ⟨by nlinarith [sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₁.im, sq_nonneg z₂.im], ?_⟩
    constructor
    · intro heq
      have hre1 : z₁.re ^ 2 * z₂.im ^ 2 = 0 := by
        nlinarith [sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₁.im, sq_nonneg z₂.im]
      have hre2 : z₂.re ^ 2 * z₁.im ^ 2 = 0 := by
        nlinarith [sq_nonneg z₁.re, sq_nonneg z₂.re, sq_nonneg z₁.im, sq_nonneg z₂.im]
      have h10 : z₁.re = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hre1).resolve_right (ne_of_gt (sq_pos_of_pos hz₂)))
      have h20 : z₂.re = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hre2).resolve_right (ne_of_gt (sq_pos_of_pos hz₁)))
      exact ⟨h10, h20⟩
    · rintro ⟨h10, h20⟩
      rw [h10, h20]; ring
