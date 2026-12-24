import OMAStatements.S_mo_321353
import Mathlib

open OMA.S_mo_321353

theorem OMA.solution : type_of% @OMA.S_mo_321353.main := by
  refine ⟨?_, ?_⟩
  · -- (1) Complementary orthogonal projections and graph isometry
    intro H _ _ γ x y hsq hsym
    have hp_app : ∀ z : H, projP γ z = (1 / 2 : ℂ) • (z + γ z) := fun z => rfl
    have hm_app : ∀ z : H, projM γ z = (1 / 2 : ℂ) • (z - γ z) := fun z => rfl
    have hPP : projP γ (projP γ x) = projP γ x := by
      simp only [hp_app, map_smul, map_add, hsq]
      rw [← smul_add, smul_smul, show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
      rw [show (x + γ x) + (γ x + x) = (2 : ℂ) • (x + γ x) by module, smul_smul]
      norm_num
    have hMM : projM γ (projM γ x) = projM γ x := by
      simp only [hm_app, map_smul, map_sub, hsq]
      rw [← smul_sub, smul_smul, show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
      rw [show (x - γ x) - (γ x - x) = (2 : ℂ) • (x - γ x) by module, smul_smul]
      norm_num
    have hPM : projP γ (projM γ x) = 0 := by
      simp only [hp_app, hm_app, map_smul, map_sub, hsq]
      rw [← smul_add, show (x - γ x) + (γ x - x) = (0 : H) by abel, smul_zero, smul_zero]
    have hMP : projM γ (projP γ x) = 0 := by
      simp only [hp_app, hm_app, map_smul, map_add, hsq]
      rw [← smul_sub, show (x + γ x) - (γ x + x) = (0 : H) by abel, smul_zero, smul_zero]
    have hsum : projP γ x + projM γ x = x := by
      simp only [hp_app, hm_app]
      rw [← smul_add, show (x + γ x) + (x - γ x) = (2 : ℂ) • x by module, smul_smul]
      norm_num
    have hPsa : inner ℂ (projP γ x) y = inner ℂ x (projP γ y) := by
      simp only [hp_app, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hsym]
      simp [map_ofNat]
    have hMsa : inner ℂ (projM γ x) y = inner ℂ x (projM γ y) := by
      simp only [hm_app, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hsym]
      simp [map_ofNat]
    have hisom : inner ℂ (γ x) x = 0 →
        ‖projM γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 ∧
        ‖projP γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 ∧
        ‖projP γ x‖ = ‖projM γ x‖ := by
      intro horth
      have hgx_norm : ‖γ x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h : inner ℂ (γ x) (γ x) = inner ℂ x x := by rw [hsym, hsq]
        have hr := congrArg RCLike.re h
        rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hr
        exact hr
      have hre_orth' : (inner ℂ x (γ x)).re = 0 := by
        have : inner ℂ x (γ x) = 0 := by rw [← hsym, horth]
        rw [this]; rfl
      have hMsq : ‖projM γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        rw [hm_app, norm_smul, mul_pow]
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h12, norm_sub_sq (𝕜 := ℂ) x (γ x), hgx_norm, show RCLike.re (inner ℂ x (γ x)) = 0 from hre_orth']
        ring
      have hPsq : ‖projP γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        rw [hp_app, norm_smul, mul_pow]
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h12, norm_add_sq (𝕜 := ℂ) x (γ x), hgx_norm, show RCLike.re (inner ℂ x (γ x)) = 0 from hre_orth']
        ring
      have heq : ‖projP γ x‖ = ‖projM γ x‖ := by
        nlinarith [norm_nonneg (projP γ x), norm_nonneg (projM γ x)]
      exact ⟨hMsq, hPsq, heq⟩
    exact ⟨hPP, hMM, hPM, hMP, hsum, hPsa, hMsa, hisom⟩
  · -- (2) Explicit 2D conformal Beurling-Ahlfors symbol
    intro ξ f g hξ
    dsimp only
    have hsq : ∀ x : EuclideanSpace ℂ (Fin 2), chiral2 (chiral2 x) = x := by
      intro x; ext i; fin_cases i <;> simp [chiral2] <;> ring_nf <;> simp [Complex.I_sq]
    have horth : inner ℂ (chiral2 (dSym ξ f)) (dSym ξ g) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, chiral2, dSym]
      ring
    have hz_ne : ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) ≠ 0 := by
      intro hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp at hre him
      apply hξ; ext i; fin_cases i
      · exact hre
      · exact him
    let γ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      { toFun := chiral2
        map_add' := fun a b => by ext i; fin_cases i <;> simp [chiral2] <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [chiral2] <;> ring }
    have hpM : projM γ (dSym ξ 1) =
        (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) • WithLp.toLp 2 ![1, -Complex.I] := by
      ext i; fin_cases i
      · change (1 / 2 : ℂ) * ((ξ 0 : ℂ) * 1 - -(Complex.I * ((ξ 1 : ℂ) * 1))) =
            (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * 1
        ring
      · change (1 / 2 : ℂ) * ((ξ 1 : ℂ) * 1 - Complex.I * ((ξ 0 : ℂ) * 1)) =
            (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * (-Complex.I)
        simp only [mul_one, mul_neg, mul_add, div_mul_eq_mul_div]
        ring_nf; simp [Complex.I_sq]; ring
    have hpP : projP γ (dSym ξ 1) =
        (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) • WithLp.toLp 2 ![1, Complex.I] := by
      ext i; fin_cases i
      · change (1 / 2 : ℂ) * ((ξ 0 : ℂ) * 1 + -(Complex.I * ((ξ 1 : ℂ) * 1))) =
            (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * 1
        simp [Complex.star_def]; ring
      · change (1 / 2 : ℂ) * ((ξ 1 : ℂ) * 1 + Complex.I * ((ξ 0 : ℂ) * 1)) =
            (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) * Complex.I
        simp [Complex.star_def]
        ring_nf; simp [Complex.I_sq]; ring
    have hsym_eq : (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ))) •
        projM γ (dSym ξ 1) =
        (star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / 2) • WithLp.toLp 2 ![1, -Complex.I] := by
      rw [hpM, smul_smul]
      congr 1; field_simp
    have hnorm : ‖star ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) / ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ))‖ = 1 := by
      rw [norm_div, Complex.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hz_ne)]
    exact ⟨hsq, horth, hz_ne, hpM, hpP, hsym_eq, hnorm⟩
