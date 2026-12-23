/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @ceejcake (upstream commit f3eb668b00bfa1d05dc4ee4cad94a8b68173bf76).
Proof from @ceejcake (PR #113942, commit b07658c562cccf04fcddcc60abd582d11b833f35).
Source: https://github.com/lefttosolve2/open-math-agents/blob/b07658c562cccf04fcddcc60abd582d11b833f35/proofs/arxiv-1912.08734.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1912_08734
import Mathlib

-- Equation (9) of arXiv:1912.08734. Pointwise |e^{-i t w} - 1| = 2 |sin(t w / 2)|, which is at
-- most 2. If |w tb| <= pi then |sin| is monotone on the relevant range and the maximum is at
-- t = tb; otherwise t = pi / |w| lies in [0, tb] and gives the value 2. Monotonicity in tb is
-- monotonicity of the supremum over a growing bounded set.

namespace OMA.Proof_arxiv_1912_08734

open OMA.S_arxiv_1912_08734

theorem key (τ ω : ℝ) :
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖ = 2 * |Real.sin (τ * ω / 2)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (-(τ * ω))
  have e : Complex.I * ((-(τ * ω) : ℝ) : ℂ) = -(Complex.I * (τ : ℂ) * (ω : ℂ)) := by
    push_cast; ring
  rw [e] at h
  rw [h, Real.norm_eq_abs, abs_mul, neg_div, Real.sin_neg, abs_neg]
  norm_num

theorem phi_eq (τb ω : ℝ) :
    phi τb ω = sSup ((fun τ : ℝ => 2 * |Real.sin (τ * ω / 2)|) '' Set.Icc 0 τb) := by
  unfold phi
  congr 1
  apply Set.image_congr
  intro τ _
  exact key τ ω

theorem bdd (τb ω : ℝ) :
    BddAbove ((fun τ : ℝ => 2 * |Real.sin (τ * ω / 2)|) '' Set.Icc 0 τb) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  have := Real.abs_sin_le_one (τ * ω / 2)
  simp only
  linarith

end OMA.Proof_arxiv_1912_08734

open OMA.S_arxiv_1912_08734 OMA.Proof_arxiv_1912_08734 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08734.main := by
  intro ω τb hτb
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [phi_eq]
    apply IsGreatest.csSup_eq
    refine ⟨⟨τb, ⟨hτb, le_refl _⟩, rfl⟩, ?_⟩
    rintro _ ⟨τ, ⟨h0, h1⟩, rfl⟩
    simp only
    have hy : |τb * ω / 2| ≤ Real.pi / 2 := by
      rw [abs_div, mul_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hxy : |τ * ω / 2| ≤ |τb * ω / 2| := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hτb]
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg ω)
      have h2 : (0 : ℝ) < |2| := by norm_num
      exact div_le_div_of_nonneg_right this h2.le
    have hpi := Real.pi_pos
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith),
      Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
    have := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg (τ * ω / 2)]) hy hxy
    linarith
  · intro h
    rw [phi_eq]
    apply IsGreatest.csSup_eq
    have hpi := Real.pi_pos
    have hω : ω ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    have hω' : 0 < |ω| := abs_pos.mpr hω
    refine ⟨⟨Real.pi / |ω|, ⟨by positivity, ?_⟩, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hω']
      rw [abs_mul, abs_of_nonneg hτb] at h
      linarith
    · simp only
      have : |Real.sin (Real.pi / |ω| * ω / 2)| = 1 := by
        rcases abs_cases ω with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
          have : Real.pi / ω * ω / 2 = Real.pi / 2 := by field_simp
          rw [this]; simp
        · rw [h1]
          have : Real.pi / -ω * ω / 2 = -(Real.pi / 2) := by field_simp
          rw [this]; simp
      rw [this]; norm_num
    · rintro _ ⟨τ, _, rfl⟩
      have := Real.abs_sin_le_one (τ * ω / 2)
      simp only
      linarith
  · intro τ₁ h0 h1
    rw [phi_eq, phi_eq]
    exact csSup_le_csSup (bdd τb ω) ((Set.nonempty_Icc.mpr h0).image _)
      (Set.image_mono (Set.Icc_subset_Icc_right h1))
