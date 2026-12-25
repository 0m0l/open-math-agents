import OMAStatements.S_mo_478904

open OMA.S_mo_478904
open MatrixGroups

namespace OMA.P_mo_478904

private lemma E₆_tau : ModularForm.E₆ tau = 0 := by
  let g : SL(2, ℤ) := ⟨!![1, -1; 2, -1], by norm_num [Matrix.det_fin_two]⟩
  have ht : (tau : ℂ) = (1 + Complex.I) / 2 := rfl
  have hd : (2 : ℂ) * tau - 1 = Complex.I := by rw [ht]; ring
  have hfix : g • tau = tau := by
    apply UpperHalfPlane.coe_injective
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((↑(algebraMap ℤ ℝ 1) : ℂ) * tau + ↑(algebraMap ℤ ℝ (-1))) /
      ((↑(algebraMap ℤ ℝ 2) : ℂ) * tau + ↑(algebraMap ℤ ℝ (-1))) = (tau : ℂ)
    norm_num [algebraMap_int_eq, ← sub_eq_add_neg, hd]
    rw [ht]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hg : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ := ⟨g, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' ModularForm.E₆ hg tau
  change ModularForm.E₆ (g • tau) =
    (((↑(algebraMap ℤ ℝ 2) : ℂ) * tau + ↑(algebraMap ℤ ℝ (-1))) ^ (6 : ℤ)) *
      ModularForm.E₆ tau at h
  have hden : (↑(algebraMap ℤ ℝ 2) : ℂ) * tau + ↑(algebraMap ℤ ℝ (-1)) = Complex.I := by
    norm_num [algebraMap_int_eq, ← sub_eq_add_neg, hd]
  have hI : Complex.I ^ (6 : ℤ) = -1 := by
    change Complex.I ^ (6 : ℕ) = -1
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [hfix, hden, hI] at h
  linear_combination h / 2

private lemma alpha₁_tau : alpha₁ tau = 1 / 2 := by
  have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq tau
  rw [E₆_tau, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hd
  have hj : j₁A tau = 1728 := by
    unfold j₁A
    rw [div_pow, ← pow_mul]
    change ModularForm.E₄ tau ^ 3 / ModularForm.discriminant tau = 1728
    apply (div_eq_iff (ModularForm.discriminant_ne_zero tau)).2
    linear_combination -1728 * hd
  unfold alpha₁
  rw [hj, div_self (by norm_num : (1728 : ℂ) ≠ 0), sub_self,
    Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0), sub_zero]

end OMA.P_mo_478904

open OMA.P_mo_478904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := by
  intro h
  rw [alpha₁_tau, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at h
  have ht : -(tau : ℂ) ^ 2 = -(Complex.I / 2) := by
    change -(((1 + Complex.I) / 2) ^ 2) = _
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [ht] at h
  by_cases hf : F (1 / 2) = 0
  · rw [hf, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    have hi := congrArg Complex.im h
    norm_num [Complex.div_im, Complex.normSq] at hi
  · rw [div_self hf, one_pow] at h
    have hi := congrArg Complex.im h
    norm_num [Complex.div_im, Complex.normSq] at hi
