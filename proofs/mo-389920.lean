import OMAStatements.S_mo_389920
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open OMA.S_mo_389920

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
    simpa using h1.const_mul c
  exact h2.cexp

private lemma ode_sol (lam : ℝ) (u : ℝ → ℂ) (hu : Differentiable ℝ u)
    (hode : ∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) :
    ∀ t : ℝ, u t = u 0 * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by
  have hdu : ∀ t : ℝ, deriv u t = Complex.I * (lam : ℂ) * u t := by
    intro t
    have h := congrArg (fun z => Complex.I * z) (hode t)
    calc
      deriv u t = (Complex.I * (-Complex.I)) * deriv u t := by simp
      _ = Complex.I * (-Complex.I * deriv u t) := by ring
      _ = Complex.I * ((lam : ℂ) * u t) := h
      _ = Complex.I * (lam : ℂ) * u t := by ring
  let c : ℂ := -(Complex.I * (lam : ℂ))
  let f : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) * u t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hexp := hasDerivAt_cexp_const_mul c t
    have hu' : HasDerivAt u (Complex.I * (lam : ℂ) * u t) t := by
      rw [← hdu t]
      exact (hu t).hasDerivAt
    have hprod := hexp.mul hu'
    have hval : Complex.exp (c * (t : ℂ)) * c * u t +
        Complex.exp (c * (t : ℂ)) * (Complex.I * (lam : ℂ) * u t) = 0 := by
      dsimp only [c]
      ring
    rw [← hval]
    exact hprod
  have hf_const : ∀ t : ℝ, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
      (fun s => (hf_deriv s).deriv) t 0
  intro t
  have hft : Complex.exp (-(Complex.I * (lam : ℂ)) * (t : ℂ)) * u t = u 0 := by
    simpa [f, c] using hf_const t
  calc
    u t = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) *
        (Complex.exp (-(Complex.I * (lam : ℂ)) * (t : ℂ)) * u t) := by
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * (lam : ℂ) * (t : ℂ) + -(Complex.I * (lam : ℂ)) * (t : ℂ) = 0 := by
        ring
      rw [h0, Complex.exp_zero, one_mul]
    _ = Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * u 0 := by rw [hft]
    _ = u 0 * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := mul_comm _ _

private lemma plane_wave_ode (lam : ℝ) :
    Differentiable ℝ (fun t : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) ∧
    (∀ t : ℝ,
      -Complex.I * deriv (fun s : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ))) t =
        (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
  refine ⟨fun t => (hasDerivAt_cexp_const_mul (Complex.I * (lam : ℂ)) t).differentiableAt, ?_⟩
  intro t
  rw [(hasDerivAt_cexp_const_mul (Complex.I * (lam : ℂ)) t).deriv]
  calc
    -Complex.I * (Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) * (Complex.I * (lam : ℂ)))
      = (-(Complex.I * Complex.I)) * ((lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
        ring
    _ = (lam : ℂ) * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) := by simp

theorem OMA.solution : type_of% @OMA.S_mo_389920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam
    constructor
    · rintro ⟨u, hu, hode, hbc, t₀, ht₀⟩
      have hsol := ode_sol lam u hu hode
      have hu0 : u 0 ≠ 0 := by
        intro h0
        apply ht₀
        rw [hsol t₀, h0, zero_mul]
      have h1 : u 0 * Complex.exp (Complex.I * (lam : ℂ)) = u 0 := by
        simpa using (hsol 1).symm.trans hbc
      have hexp1 : Complex.exp (Complex.I * (lam : ℂ)) = 1 :=
        mul_left_cancel₀ hu0 (h1.trans (mul_one (u 0)).symm)
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      refine ⟨n, ?_⟩
      have hcast : (lam : ℂ) = (2 * Real.pi * (n : ℝ) : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_left_cancel₀ hI
        rw [hn]
        push_cast
        ring
      exact_mod_cast hcast
    · rintro ⟨n, rfl⟩
      refine ⟨fun t => Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)),
        (plane_wave_ode _).1, (plane_wave_ode _).2, ?_, 0, by simp⟩
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      push_cast
      ring
  · intro lam
    constructor
    · rintro ⟨u, hu, hode, hbc, t₀, ht₀⟩
      have hsol := ode_sol lam u hu hode
      have hu0 : u 0 ≠ 0 := by
        intro h0
        apply ht₀
        rw [hsol t₀, h0, zero_mul]
      have h1 : u 0 * Complex.exp (Complex.I * (lam : ℂ)) = u 0 * (-1) := by
        simpa [mul_neg_one] using (hsol 1).symm.trans hbc
      have hexp_neg1 : Complex.exp (Complex.I * (lam : ℂ)) = -1 :=
        mul_left_cancel₀ hu0 h1
      have hexp1 : Complex.exp (Complex.I * (lam : ℂ) - Real.pi * Complex.I) = 1 := by
        rw [Complex.exp_sub, hexp_neg1, Complex.exp_pi_mul_I]
        norm_num
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      refine ⟨n, ?_⟩
      have hcast : (lam : ℂ) = ((2 * (n : ℝ) + 1) * Real.pi : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_left_cancel₀ hI
        have h2 : Complex.I * (lam : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I :=
          eq_add_of_sub_eq hn
        rw [h2]
        push_cast
        ring
      exact_mod_cast hcast
    · rintro ⟨n, rfl⟩
      refine ⟨fun t => Complex.exp (Complex.I * (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * (t : ℂ)),
        (plane_wave_ode _).1, (plane_wave_ode _).2, ?_, 0, by simp⟩
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have heq :
          Complex.I * (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩, one_mul, Complex.exp_pi_mul_I]
  · intro lam
    refine ⟨fun t => Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)),
      (plane_wave_ode lam).1, (plane_wave_ode lam).2, ?_⟩
    intro t
    have heq : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp only
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I (lam * t)
