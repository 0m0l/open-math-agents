import OMAStatements.S_mo_413898
import Mathlib

open UpperHalfPlane in
theorem OMA.solution : type_of% @OMA.S_mo_413898.main := by
  intro k hk hk4 S hS z
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  set L : {p : ℤ × ℤ // p ≠ (0, 0)} → ℝ := fun p => ‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖⁻¹ ^ (m + m) with hL
  -- lattice summable
  have h1 : Summable (fun x : Fin 2 → ℤ => ‖EisensteinSeries.eisSummand ((m + m : ℕ) : ℤ) x z‖) :=
    EisensteinSeries.summable_norm_eisSummand (by omega) z
  have h2 : Summable (fun p : ℤ × ℤ => ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖⁻¹ ^ (m + m)) := by
    have := ((finTwoArrowEquiv ℤ).symm.summable_iff).mpr h1
    refine this.congr (fun p => ?_)
    simp only [Function.comp_apply, EisensteinSeries.eisSummand, norm_zpow, inv_pow]
    rw [zpow_neg, zpow_natCast]
    simp
  have hLs : Summable L := h2.subtype _
  -- map
  have hne : ∀ γ : S, ((γ.1 1 0, γ.1 1 1) : ℤ × ℤ) ≠ (0, 0) := by
    intro γ h
    have hd := γ.1.det_coe
    rw [Matrix.det_fin_two] at hd
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2] at hd
    simp at hd
  let f : S → {p : ℤ × ℤ // p ≠ (0, 0)} := fun γ => ⟨(γ.1 1 0, γ.1 1 1), hne γ⟩
  have hf : Function.Injective f := by
    intro γ₁ γ₂ h
    simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨hc, hd⟩ := h
    apply Subtype.ext
    apply hS γ₁.1 γ₁.2 γ₂.1 γ₂.2
    refine ⟨γ₁.1 0 1 * γ₂.1 0 0 - γ₁.1 0 0 * γ₂.1 0 1, ?_⟩
    have d1 := γ₁.1.det_coe
    have d2 := γ₂.1.det_coe
    rw [Matrix.det_fin_two] at d1 d2
    rw [hc, hd] at d1
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
    · linear_combination γ₂.1 0 0 * d1 - γ₁.1 0 0 * d2
    · linear_combination γ₂.1 0 1 * d1 - γ₁.1 0 1 * d2
  have hterm : ∀ γ : S, ‖(deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))‖ ≤ L (f γ) := by
    intro γ
    have hD : deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)
        = 1 / ((γ.1 1 0 : ℂ) * z + (γ.1 1 1 : ℂ)) ^ 2 := by
      have hdet : (Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ.1)).val.det = 1 :=
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ.1).det_coe
      have := UpperHalfPlane.deriv_smul
        (g := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ.1))
        (by rw [hdet]; norm_num) z
      refine this.trans ?_
      rw [hdet]
      simp [UpperHalfPlane.denom]
    have he : ‖Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have := (γ.1 • z).im_pos
      simp
      positivity
    have hp : ‖(1 / ((γ.1 1 0 : ℂ) * z + (γ.1 1 1 : ℂ)) ^ 2) ^ m‖ = L (f γ) := by
      simp only [L, f, norm_pow, norm_div, norm_one, one_div, norm_inv, inv_pow, ← pow_mul]
      ring_nf
    rw [hD, norm_mul, hp]
    have : 0 ≤ L (f γ) := by positivity
    nlinarith
  have hcs := hLs.comp_injective hf
  have hsum : Summable (fun γ : S => ‖(deriv (fun w : ℂ ↦ ((γ.1 • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (z : ℂ)) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * ((γ.1 • z : UpperHalfPlane) : ℂ))‖) :=
    hcs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hb := (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hterm hcs).trans
    (tsum_comp_le_tsum_of_inj hLs (fun p => by positivity) hf))
  refine ⟨hLs, hsum.of_norm, hb, fun him => ?_⟩
  have : ‖Complex.exp (Real.pi + 2 * Real.pi * Complex.I * (z : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [UpperHalfPlane.coe_im, him]
    ring
  rw [this, one_mul]
  exact hb
