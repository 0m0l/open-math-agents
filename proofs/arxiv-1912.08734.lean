import OMAStatements.S_arxiv_1912_08734
import Mathlib

namespace OMA.Aux191208734

open OMA.S_arxiv_1912_08734

lemma f_eq (τ ω : ℝ) :
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖ = 2 * |Real.sin (τ * ω / 2)| := by
  have h : -(Complex.I * (τ : ℂ) * (ω : ℂ)) = Complex.I * ((-(τ * ω) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show -(τ * ω) / 2 = -(τ * ω / 2) by ring, Real.sin_neg, abs_neg]
  norm_num

lemma abs_sin_mono {s t : ℝ} (hst : |s| ≤ |t|) (ht : |t| ≤ Real.pi / 2) :
    |Real.sin s| ≤ |Real.sin t| := by
  have hp := Real.pi_pos
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg s]) ht hst

lemma img_eq (τb ω : ℝ) :
    ((fun τ : ℝ => ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖) '' Set.Icc 0 τb)
      = (fun τ : ℝ => 2 * |Real.sin (τ * ω / 2)|) '' Set.Icc 0 τb := by
  congr 1
  funext τ
  exact f_eq τ ω

lemma phi_eq (τb ω : ℝ) :
    phi τb ω = sSup ((fun τ : ℝ => 2 * |Real.sin (τ * ω / 2)|) '' Set.Icc 0 τb) := by
  unfold phi
  rw [img_eq]

lemma bdd (τb ω : ℝ) :
    BddAbove ((fun τ : ℝ => 2 * |Real.sin (τ * ω / 2)|) '' Set.Icc 0 τb) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  have := Real.abs_sin_le_one (τ * ω / 2)
  dsimp only
  linarith

theorem part1 (ω τb : ℝ) (h0 : 0 ≤ τb) (h : |ω * τb| ≤ Real.pi) :
    phi τb ω = 2 * |Real.sin (τb * ω / 2)| := by
  rw [phi_eq]
  apply IsGreatest.csSup_eq
  refine ⟨⟨τb, ⟨h0, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨τ, ⟨h1, h2⟩, rfl⟩
  dsimp only
  have ht : |τb * ω / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two, mul_comm]; linarith
  have hst : |τ * ω / 2| ≤ |τb * ω / 2| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h0]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg ω)
  have := abs_sin_mono hst ht
  linarith

theorem part2 (ω τb : ℝ) (h0 : 0 ≤ τb) (h : Real.pi < |ω * τb|) : phi τb ω = 2 := by
  rw [phi_eq]
  have hp := Real.pi_pos
  have hω : 0 < |ω| := by
    rcases eq_or_ne ω 0 with e | e
    · rw [e, zero_mul, abs_zero] at h; linarith
    · exact abs_pos.mpr e
  apply IsGreatest.csSup_eq
  refine ⟨⟨Real.pi / |ω|, ⟨by positivity, ?_⟩, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hω, mul_comm]
    rw [abs_mul, abs_of_nonneg h0] at h
    linarith
  · dsimp only
    rcases le_or_gt 0 ω with hs | hs
    · rw [abs_of_nonneg hs] at hω ⊢
      rw [show Real.pi / ω * ω / 2 = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
      norm_num
    · rw [abs_of_neg hs] at hω ⊢
      have hne : ω ≠ 0 := hs.ne
      rw [show Real.pi / -ω * ω / 2 = -(Real.pi / 2) by field_simp, Real.sin_neg,
        Real.sin_pi_div_two]
      norm_num
  · rintro _ ⟨τ, _, rfl⟩
    have := Real.abs_sin_le_one (τ * ω / 2)
    dsimp only
    linarith

theorem part3 (ω τb : ℝ) (τ₁ : ℝ) (h1 : 0 ≤ τ₁) (h2 : τ₁ ≤ τb) : phi τ₁ ω ≤ phi τb ω := by
  rw [phi_eq, phi_eq]
  apply csSup_le_csSup (bdd τb ω)
  · exact ⟨_, ⟨0, ⟨le_rfl, h1⟩, rfl⟩⟩
  · exact Set.image_mono (Set.Icc_subset_Icc le_rfl h2)

end OMA.Aux191208734

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08734.main := by
  intro ω τb h0
  exact ⟨OMA.Aux191208734.part1 ω τb h0, OMA.Aux191208734.part2 ω τb h0,
    fun τ₁ h1 h2 => OMA.Aux191208734.part3 ω τb τ₁ h1 h2⟩
