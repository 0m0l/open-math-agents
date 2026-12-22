import OMAStatements.S_mo_422294

open OMA.S_mo_422294

namespace OMA.P_mo_422294

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) x := h1.const_mul c
  rw [mul_one] at h2
  simpa [mul_comm] using h2.cexp

end OMA.P_mo_422294

open OMA.S_mo_422294 OMA.P_mo_422294 in
theorem OMA.solution : type_of% @OMA.S_mo_422294.main := by
  refine ⟨?_, ?_⟩
  · intro V E u v hu hv hdu hdv x y
    have hW : ∀ t : ℝ, HasDerivAt (wronskian u v) 0 t := by
      intro t
      have h1 : HasDerivAt (fun s => u s * deriv v s)
          (deriv u t * deriv v t + u t * ((V t - E) * v t)) t :=
        (hu t).hasDerivAt.mul (hdv t)
      have h2 : HasDerivAt (fun s => deriv u s * v s)
          (((V t - E) * u t) * v t + deriv u t * deriv v t) t :=
        (hdu t).mul (hv t).hasDerivAt
      have hsub := h1.sub h2
      have hzero : deriv u t * deriv v t + u t * ((V t - E) * v t) -
          (((V t - E) * u t) * v t + deriv u t * deriv v t) = 0 := by ring
      rw [hzero] at hsub
      exact hsub
    exact is_const_of_deriv_eq_zero (fun t => (hW t).differentiableAt)
      (fun t => (hW t).deriv) x y
  · intro V₀ E hE hVE
    dsimp only
    set k₁ : ℝ := Real.sqrt E
    set k₂ : ℝ := Real.sqrt (E - V₀)
    set R : ℝ := (k₁ - k₂) / (k₁ + k₂)
    set T : ℝ := (2 * k₁) / (k₁ + k₂)
    have hk₁_pos : 0 < k₁ := Real.sqrt_pos.2 hE
    have hk₂_pos : 0 < k₂ := Real.sqrt_pos.2 (sub_pos.2 hVE)
    have hk₁_ne : k₁ ≠ 0 := hk₁_pos.ne'
    have hsum_ne : k₁ + k₂ ≠ 0 := (add_pos hk₁_pos hk₂_pos).ne'
    have hk₁_sq : k₁ ^ 2 = E := Real.sq_sqrt hE.le
    have hk₂_sq : k₂ ^ 2 = E - V₀ := Real.sq_sqrt (sub_pos.2 hVE).le
    let ψ₁ : ℝ → ℂ := fun x =>
      Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ)) +
      (R : ℂ) * Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ)))
    let ψ₂ : ℝ → ℂ := fun x =>
      (T : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ))
    have hψ₁_d1 : ∀ x : ℝ, HasDerivAt ψ₁
        (Complex.I * (k₁ : ℂ) * Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ)) +
          (R : ℂ) * (-(Complex.I * (k₁ : ℂ)) *
            Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ))))) x := by
      intro x
      have ha := hasDerivAt_cexp_mul (Complex.I * (k₁ : ℂ)) x
      have hb0 := hasDerivAt_cexp_mul (-(Complex.I * (k₁ : ℂ))) x
      have hb : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp (-(Complex.I * (k₁ : ℂ) * (t : ℂ))))
          ((R : ℂ) * (-(Complex.I * (k₁ : ℂ)) *
            Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ))))) x := by
        simpa [neg_mul] using hb0.const_mul (R : ℂ)
      exact ha.add hb
    have hψ₂_d1 : ∀ x : ℝ, HasDerivAt ψ₂
        ((T : ℂ) * (Complex.I * (k₂ : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ)))) x := by
      intro x
      exact (hasDerivAt_cexp_mul (Complex.I * (k₂ : ℂ)) x).const_mul (T : ℂ)
    have hψ₁_deriv_eq : deriv ψ₁ = fun (x : ℝ) =>
        Complex.I * (k₁ : ℂ) * Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ)) +
        (R : ℂ) * (-(Complex.I * (k₁ : ℂ)) *
          Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ)))) :=
      funext fun x => (hψ₁_d1 x).deriv
    have hψ₂_deriv_eq : deriv ψ₂ = fun (x : ℝ) =>
        (T : ℂ) * (Complex.I * (k₂ : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ))) :=
      funext fun x => (hψ₂_d1 x).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [hψ₁_deriv_eq]
      have ha := (hasDerivAt_cexp_mul (Complex.I * (k₁ : ℂ)) x).const_mul (Complex.I * (k₁ : ℂ))
      have hb0 := (hasDerivAt_cexp_mul (-(Complex.I * (k₁ : ℂ))) x).const_mul (-(Complex.I * (k₁ : ℂ)))
      have hb1 : HasDerivAt (fun t : ℝ => (R : ℂ) * (-(Complex.I * (k₁ : ℂ)) *
            Complex.exp (-(Complex.I * (k₁ : ℂ) * (t : ℂ)))))
          ((R : ℂ) * (-(Complex.I * (k₁ : ℂ)) * (-(Complex.I * (k₁ : ℂ)) *
            Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ)))))) x := by
        have h := hb0.const_mul (R : ℂ)
        simpa only [neg_mul] using h
      have hab := ha.add hb1
      have hk1c : (k₁ : ℂ) ^ 2 = (E : ℂ) := by exact_mod_cast hk₁_sq
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hval : Complex.I * (k₁ : ℂ) * (Complex.I * (k₁ : ℂ) * Complex.exp (Complex.I * (k₁ : ℂ) * (x : ℂ))) +
          (R : ℂ) * (-(Complex.I * (k₁ : ℂ)) * (-(Complex.I * (k₁ : ℂ)) *
            Complex.exp (-(Complex.I * (k₁ : ℂ) * (x : ℂ))))) = -(E : ℂ) * ψ₁ x := by
        simp only [ψ₁]
        linear_combination (Complex.exp (Complex.I * ↑k₁ * ↑x) +
          ↑R * Complex.exp (-(Complex.I * ↑k₁ * ↑x))) * (↑k₁ ^ 2 * hI2 - hk1c)
      rw [hval] at hab
      exact hab
    · intro x
      rw [hψ₂_deriv_eq]
      have h := ((hasDerivAt_cexp_mul (Complex.I * (k₂ : ℂ)) x).const_mul
        (Complex.I * (k₂ : ℂ))).const_mul (T : ℂ)
      have hk2c : (k₂ : ℂ) ^ 2 = (E : ℂ) - (V₀ : ℂ) := by exact_mod_cast hk₂_sq
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hval : (T : ℂ) * (Complex.I * (k₂ : ℂ) *
          (Complex.I * (k₂ : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (x : ℂ)))) =
          ((V₀ : ℂ) - (E : ℂ)) * ψ₂ x := by
        simp only [ψ₂]
        linear_combination (↑T * Complex.exp (Complex.I * ↑k₂ * ↑x)) * (↑k₂ ^ 2 * hI2 - hk2c)
      rw [hval] at h
      exact h
    · simp only [ψ₁, ψ₂, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      have hRT : 1 + R = T := by
        simp only [R, T]
        field_simp [hsum_ne]
        ring
      exact_mod_cast hRT
    · rw [hψ₁_deriv_eq, hψ₂_deriv_eq]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      have hmatch : k₁ * (1 - R) = k₂ * T := by
        simp only [R, T]
        field_simp [hsum_ne]
        ring
      have hmatchC : (k₁ : ℂ) * (1 - (R : ℂ)) = (k₂ : ℂ) * (T : ℂ) := by exact_mod_cast hmatch
      linear_combination Complex.I * hmatchC
    · simp only [R, T]
      field_simp [hk₁_ne, hsum_ne]
      ring
