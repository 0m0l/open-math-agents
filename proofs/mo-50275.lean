import OMAStatements.S_mo_50275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50275.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ e₁ e₂ e₃ x hsum g₂ g₃
    dsimp only [g₂, g₃]
    have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
    rw [he3]; ring
  · intro K _ h2 e₁ e₂ e₃ p dp ddp ψ dψ ddψ hsum hode1 hode2 hψ2 hdψ1 hdψ2 hψne
    have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hψ2_ne : ψ ^ 2 ≠ 0 := pow_ne_zero 2 hψne
    have hdψ_sq : dψ ^ 2 = (p - e₂) * (p - e₃) := by
      have hmul : (4 : K) * ψ ^ 2 * dψ ^ 2 = (4 : K) * ψ ^ 2 * ((p - e₂) * (p - e₃)) := by
        calc (4 : K) * ψ ^ 2 * dψ ^ 2 = (2 * ψ * dψ) ^ 2 := by ring
          _ = dp ^ 2 := by rw [hdψ1]
          _ = 4 * (p - e₁) * (p - e₂) * (p - e₃) := hode1
          _ = 4 * ψ ^ 2 * ((p - e₂) * (p - e₃)) := by rw [hψ2]; ring
      exact mul_left_cancel₀ (mul_ne_zero h4 hψ2_ne) hmul
    have hddψ_eq : ψ * ddψ = (2 * p + e₁) * (p - e₁) := by
      have hhalf : ddp / 2 = 3 * p ^ 2 + (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) := by
        rw [hode2]; field_simp [h2]; ring
      rw [hhalf, hdψ_sq] at hdψ2
      rw [he3] at hdψ2
      linear_combination hdψ2
    have hmul : ψ * (-ddψ + 2 * p * ψ - (-e₁ * ψ)) = 0 := by
      calc ψ * (-ddψ + 2 * p * ψ - (-e₁ * ψ))
          = -(ψ * ddψ) + (2 * p + e₁) * ψ ^ 2 := by ring
        _ = -((2 * p + e₁) * (p - e₁)) + (2 * p + e₁) * (p - e₁) := by rw [hddψ_eq, hψ2]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hψne)
  · intro x hsin ψ
    have hd1_all : ∀ t : ℝ, Real.sin t ≠ 0 → deriv ψ t = -Real.cos t / Real.sin t ^ 2 := fun t ht ↦ by
      have h : HasDerivAt (fun u : ℝ ↦ (Real.sin u)⁻¹) (-Real.cos t / Real.sin t ^ 2) t := by
        exact ((Real.hasDerivAt_sin t).inv ht).congr_deriv (by ring)
      exact h.deriv
    have hopen : ∀ᶠ t in nhds x, Real.sin t ≠ 0 :=
      (Real.continuous_sin.continuousAt.eventually_ne hsin)
    have hfeq : deriv ψ =ᶠ[nhds x] fun t ↦ -Real.cos t / Real.sin t ^ 2 :=
      hopen.mono fun t ht ↦ hd1_all t ht
    have hd2 : deriv (deriv ψ) x =
        deriv (fun t ↦ -Real.cos t / Real.sin t ^ 2) x := hfeq.deriv_eq
    have hnum : HasDerivAt (fun t ↦ -Real.cos t) (Real.sin x) x :=
      ((Real.hasDerivAt_cos x).neg).congr_deriv (neg_neg _)
    have hden : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x :=
      ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by ring)
    have hquot : HasDerivAt (fun t ↦ -Real.cos t / Real.sin t ^ 2)
        ((Real.sin x * Real.sin x ^ 2 - -Real.cos x * (2 * Real.sin x * Real.cos x)) /
          (Real.sin x ^ 2) ^ 2) x := hnum.div hden (pow_ne_zero 2 hsin)
    rw [hd2, hquot.deriv]
    dsimp only [ψ]
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    field_simp [hsin]
    nlinarith [hsc]
  · intro p g₂ g₃ x hp hdp hddp
    have h1 : HasDerivAt (fun t ↦ (deriv p t) ^ 2) (2 * deriv p x * deriv (deriv p) x) x :=
      ((hdp.hasDerivAt.mul hdp.hasDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (sq _))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ 4 * p t ^ 3) (12 * p x ^ 2 * deriv p x) x :=
      (((hp.hasDerivAt.fun_mul (hp.hasDerivAt.fun_mul hp.hasDerivAt)).const_mul (4 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t ↦ g₂ * p t) (g₂ * deriv p x) x :=
      hp.hasDerivAt.const_mul g₂
    have h4 : HasDerivAt (fun _ : ℝ ↦ g₃) 0 x := hasDerivAt_const x g₃
    have htot : HasDerivAt (fun t ↦ (deriv p t) ^ 2 - 4 * p t ^ 3 + g₂ * p t + g₃)
        (2 * deriv p x * deriv (deriv p) x - 12 * p x ^ 2 * deriv p x + g₂ * deriv p x + 0) x :=
      ((h1.fun_sub h2).fun_add h3).fun_add h4
    rw [htot.deriv, hddp]
    ring
