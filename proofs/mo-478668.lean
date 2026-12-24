import OMAStatements.S_mo_478668

open OMA.S_mo_478668

private lemma hasDerivAt_ofReal_rpow {r y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun v : ℝ => ((v ^ r : ℝ) : ℂ)) (((r * y ^ (r - 1) : ℝ) : ℂ)) y := by
  have h1 : HasDerivAt (fun v : ℝ => v ^ r) (r * y ^ (r - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  exact h1.ofReal_comp

theorem OMA.solution : type_of% @OMA.S_mo_478668.main := by
  intro k f x y hy hf_ev hfy_diff
  dsimp only
  set g : ℝ → ℝ → ℂ := fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v
  have hg_x : ∀ u : ℝ, partialX g u y = ((y ^ (k / 2) : ℝ) : ℂ) * partialX f u y := by
    intro u
    simp only [partialX, g]
    exact deriv_const_mul_field _
  have hg_xx : partialX (partialX g) x y = ((y ^ (k / 2) : ℝ) : ℂ) * partialX (partialX f) x y := by
    have hfun : (fun u : ℝ => partialX g u y) =
        fun u : ℝ => ((y ^ (k / 2) : ℝ) : ℂ) * partialX f u y := funext hg_x
    change deriv (fun u : ℝ => partialX g u y) x =
      ((y ^ (k / 2) : ℝ) : ℂ) * deriv (fun u : ℝ => partialX f u y) x
    rw [hfun]
    exact deriv_const_mul_field _
  have hg_y_ev : (fun v : ℝ => partialY g x v) =ᶠ[nhds y]
      fun v : ℝ => (((k / 2 * v ^ (k / 2 - 1) : ℝ) : ℂ) * f x v +
        ((v ^ (k / 2) : ℝ) : ℂ) * partialY f x v) := by
    filter_upwards [hf_ev, lt_mem_nhds hy] with v hfv hv0
    simp only [partialY, g]
    have hpow := hasDerivAt_ofReal_rpow (r := k / 2) hv0
    exact (hpow.mul hfv.hasDerivAt).deriv
  have hg_yy : partialY (partialY g) x y =
      ((k / 2 * (k / 2 - 1) * y ^ (k / 2 - 2) : ℝ) : ℂ) * f x y +
      ((k * y ^ (k / 2 - 1) : ℝ) : ℂ) * partialY f x y +
      ((y ^ (k / 2) : ℝ) : ℂ) * partialY (partialY f) x y := by
    change deriv (fun v : ℝ => partialY g x v) y = _
    rw [hg_y_ev.deriv_eq]
    have hfy_at : DifferentiableAt ℝ (fun t : ℝ => f x t) y := hf_ev.self_of_nhds
    have hd1 : HasDerivAt (fun v : ℝ => ((k / 2 * v ^ (k / 2 - 1) : ℝ) : ℂ))
        ((k / 2 * ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) : ℝ) : ℂ) y := by
      have h1 : HasDerivAt (fun v : ℝ => v ^ (k / 2 - 1)) ((k / 2 - 1) * y ^ (k / 2 - 1 - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy.ne')
      exact (h1.const_mul (k / 2)).ofReal_comp
    have hd2 : HasDerivAt (fun v : ℝ => ((v ^ (k / 2) : ℝ) : ℂ))
        ((k / 2 * y ^ (k / 2 - 1) : ℝ) : ℂ) y :=
      hasDerivAt_ofReal_rpow (r := k / 2) hy
    have hterm1 := hd1.fun_mul hfy_at.hasDerivAt
    have hterm2 := hd2.fun_mul hfy_diff.hasDerivAt
    rw [(hterm1.fun_add hterm2).deriv]
    have hsub : k / 2 - 1 - 1 = k / 2 - 2 := by ring
    rw [hsub]
    change _ = _
    simp only [partialY]
    push_cast
    ring
  have hy_pow1 : y * y ^ (k / 2 - 1) = y ^ (k / 2) := by
    nth_rw 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1; ring
  have hy_pow2 : y ^ 2 * y ^ (k / 2 - 2) = y ^ (k / 2) := by
    have hsq : y ^ 2 = y ^ (2 : ℝ) := (Real.rpow_natCast y 2).symm
    rw [hsq, ← Real.rpow_add hy]
    congr 1; ring
  have hy_pow1_c : (y : ℂ) * ((y ^ (k / 2 - 1) : ℝ) : ℂ) = ((y ^ (k / 2) : ℝ) : ℂ) := by
    exact_mod_cast hy_pow1
  have hy_pow2_c : (y : ℂ) ^ 2 * ((y ^ (k / 2 - 2) : ℝ) : ℂ) = ((y ^ (k / 2) : ℝ) : ℂ) := by
    exact_mod_cast hy_pow2
  have h_conj : maassLaplacian k g x y =
      ((y ^ (k / 2) : ℝ) : ℂ) *
        (hypLaplacian k f x y + ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * f x y) := by
    simp only [maassLaplacian, hypLaplacian, hg_x x, hg_xx, hg_yy]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -((y : ℂ) ^ 2) *
          (((y ^ (k / 2) : ℝ) : ℂ) * partialX (partialX f) x y +
            (((k : ℂ) / 2 * ((k : ℂ) / 2 - 1) * ((y ^ (k / 2 - 2) : ℝ) : ℂ)) * f x y +
              ((k : ℂ) * ((y ^ (k / 2 - 1) : ℝ) : ℂ)) * partialY f x y +
              ((y ^ (k / 2) : ℝ) : ℂ) * partialY (partialY f) x y)) +
          Complex.I * (k : ℂ) * (y : ℂ) * (((y ^ (k / 2) : ℝ) : ℂ) * partialX f x y)
        = -((y : ℂ) ^ 2) * ((y ^ (k / 2) : ℝ) : ℂ) * (partialX (partialX f) x y + partialY (partialY f) x y) -
          (k : ℂ) / 2 * ((k : ℂ) / 2 - 1) * ((y : ℂ) ^ 2 * ((y ^ (k / 2 - 2) : ℝ) : ℂ)) * f x y -
          (k : ℂ) * (y : ℂ) * ((y : ℂ) * ((y ^ (k / 2 - 1) : ℝ) : ℂ)) * partialY f x y +
          Complex.I * (k : ℂ) * (y : ℂ) * ((y ^ (k / 2) : ℝ) : ℂ) * partialX f x y := by ring
      _ = -((y : ℂ) ^ 2) * ((y ^ (k / 2) : ℝ) : ℂ) * (partialX (partialX f) x y + partialY (partialY f) x y) -
          (k : ℂ) / 2 * ((k : ℂ) / 2 - 1) * ((y ^ (k / 2) : ℝ) : ℂ) * f x y -
          (k : ℂ) * (y : ℂ) * ((y ^ (k / 2) : ℝ) : ℂ) * partialY f x y +
          Complex.I * (k : ℂ) * (y : ℂ) * ((y ^ (k / 2) : ℝ) : ℂ) * partialX f x y := by
          rw [hy_pow2_c, hy_pow1_c]
      _ = ((y ^ (k / 2) : ℝ) : ℂ) *
            (-((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
              Complex.I * (k : ℂ) * (y : ℂ) * partialX f x y +
              (Complex.I * Complex.I) * (k : ℂ) * (y : ℂ) * partialY f x y +
              (k : ℂ) / 2 * (1 - (k : ℂ) / 2) * f x y) := by
          rw [hI2]; ring
      _ = ((y ^ (k / 2) : ℝ) : ℂ) *
            (-((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
              Complex.I * (k : ℂ) * (y : ℂ) * (partialX f x y + Complex.I * partialY f x y) +
              (k : ℂ) / 2 * (1 - (k : ℂ) / 2) * f x y) := by ring
  refine ⟨h_conj, ?_⟩
  intro hcr hharm
  have hhyp : hypLaplacian k f x y = 0 := by
    simp only [hypLaplacian, hcr, hharm, mul_zero, add_zero]
  refine ⟨hhyp, ?_⟩
  rw [h_conj, hhyp, zero_add]
  ring
