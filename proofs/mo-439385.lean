import OMAStatements.S_mo_439385

open OMA.S_mo_439385
open Filter
open scoped Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_439385.main := by
  let u : ℂ → ℂ × ℂ := fun z => (z ^ 2, z ^ 3)
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.pow 2).prodMk (contDiff_id.pow 3)
  · intro x y h
    have h2 : x ^ 2 = y ^ 2 := congrArg Prod.fst h
    have h3 : x ^ 3 = y ^ 3 := congrArg Prod.snd h
    by_cases hx : x = 0
    · subst x
      have hy : y ^ 2 = 0 := by simpa using h2.symm
      exact ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hy).symm
    · apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      calc
        x ^ 2 * x = x ^ 3 := by ring
        _ = y ^ 3 := h3
        _ = y ^ 2 * y := by ring
        _ = x ^ 2 * y := by rw [h2]
  · intro z hz
    have hi : z.im = 0 := hz.2
    have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    change ((z ^ 2).im = 0 ∧ (z ^ 3).im = 0)
    rw [he]
    norm_cast
  · intro w hw hI
    change w.1.im = 0 ∧ w.2.im = 0 at hw
    change (Complex.I * w.1).im = 0 ∧ (Complex.I * w.2).im = 0 at hI
    simp only [Complex.I_mul_im] at hI
    exact Prod.ext (Complex.ext (by simpa using hI.1) (by simpa using hw.1))
      (Complex.ext (by simpa using hI.2) (by simpa using hw.2))
  · refine ⟨0, ?_, ?_⟩
    · simp [boundary, puncturedHalfPlane, Complex.I_ne_zero, Ne.symm Complex.I_ne_zero]
    · simp [u]
  · intro γ v h0 hd hh
    have hc (L : (ℂ × ℂ) →L[ℝ] ℝ) : HasDerivAt (fun t => L (γ t)) (L v) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hd
    let a : ℝ → ℝ := fun t => (γ t).1.re
    let b : ℝ → ℝ := fun t => (γ t).2.re
    let c : ℝ → ℝ := fun t => (γ t).1.im
    let d : ℝ → ℝ := fun t => (γ t).2.im
    have ha : HasDerivAt a v.1.re 0 := hc (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    have hb : HasDerivAt b v.2.re 0 := hc (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    have hcd : HasDerivAt c v.1.im 0 := hc (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    have hdd : HasDerivAt d v.2.im 0 := hc (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    have hav : a 0 = 0 := by simp [a, h0]
    have hbv : b 0 = 0 := by simp [b, h0]
    have hcv : c 0 = 0 := by simp [c, h0]
    have hdv : d 0 = 0 := by simp [d, h0]
    have hr : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : ℝ, a t = r ^ 2 ∧ b t = r ^ 3 ∧ c t = 0 ∧ d t = 0 := by
      filter_upwards [hh] with t ht
      obtain ⟨z, hz, he⟩ := ht
      have hi : z.im = 0 := hz.2
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
      refine ⟨z.re, ?_⟩
      dsimp [a, b, c, d]
      rw [← he]
      change (z ^ 2).re = z.re ^ 2 ∧ (z ^ 3).re = z.re ^ 3 ∧
        (z ^ 2).im = 0 ∧ (z ^ 3).im = 0
      rw [congrArg (fun w : ℂ => w ^ 2) hz', congrArg (fun w : ℂ => w ^ 3) hz']
      simp [← Complex.ofReal_pow]
    have hamin : IsLocalMin a 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), a 0 ≤ a t
      filter_upwards [hr] with t ht
      obtain ⟨r, hr, _, _, _⟩ := ht
      rw [hav, hr]
      positivity
    have hve : v.1.re = 0 := hamin.hasDerivAt_eq_zero ha
    have hmin : IsLocalMin (fun t => a t + b t + a t ^ 2) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), a 0 + b 0 + a 0 ^ 2 ≤ a t + b t + a t ^ 2
      filter_upwards [hr] with t ht
      obtain ⟨r, hr, hs, _, _⟩ := ht
      rw [hav, hbv, hr, hs]
      nlinarith [sq_nonneg (r + r ^ 2), sq_nonneg r, sq_nonneg (r ^ 2)]
    have hab := (ha.add hb).add (ha.pow 2)
    have hvb := hmin.hasDerivAt_eq_zero hab
    simp [hav, hve] at hvb
    have hmc : IsLocalMin c 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), c 0 ≤ c t
      filter_upwards [hr] with t ht
      obtain ⟨_, _, _, hh, _⟩ := ht
      rw [hcv, hh]
    have hmd : IsLocalMin d 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ), d 0 ≤ d t
      filter_upwards [hr] with t ht
      obtain ⟨_, _, _, _, hh⟩ := ht
      rw [hdv, hh]
    exact Prod.ext (Complex.ext (by simpa using hve) (by simpa using hmc.hasDerivAt_eq_zero hcd))
      (Complex.ext (by simpa using hvb) (by simpa using hmd.hasDerivAt_eq_zero hdd))
