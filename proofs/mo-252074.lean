import OMAStatements.S_mo_252074
import Mathlib

open OMA.S_mo_252074

private lemma hasDerivAt_thetaMode_tau (n : ℤ) (z τ : ℂ) :
    HasDerivAt (fun t : ℂ => thetaMode n z t)
      (Complex.I * Real.pi * (n : ℂ) ^ 2 * thetaMode n z τ) τ := by
  unfold thetaMode
  have hin : HasDerivAt
      (fun t : ℂ => Complex.I * Real.pi * (n : ℂ) ^ 2 * t + 2 * Real.pi * Complex.I * (n : ℂ) * z)
      (Complex.I * Real.pi * (n : ℂ) ^ 2) τ := by
    have h1 := ((hasDerivAt_id' τ).const_mul (Complex.I * Real.pi * (n : ℂ) ^ 2)).add_const
      (2 * Real.pi * Complex.I * (n : ℂ) * z)
    rwa [mul_one] at h1
  exact (hin.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by congr 1)).congr_deriv
    (mul_comm _ _)

private lemma hasDerivAt_thetaMode_z (n : ℤ) (z τ : ℂ) :
    HasDerivAt (fun w : ℂ => thetaMode n w τ)
      (2 * Real.pi * Complex.I * (n : ℂ) * thetaMode n z τ) z := by
  unfold thetaMode
  have hin : HasDerivAt
      (fun w : ℂ => Complex.I * Real.pi * (n : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (n : ℂ) * w)
      (2 * Real.pi * Complex.I * (n : ℂ)) z := by
    have h1 := ((hasDerivAt_id' z).const_mul (2 * Real.pi * Complex.I * (n : ℂ))).const_add
      (Complex.I * Real.pi * (n : ℂ) ^ 2 * τ)
    rwa [mul_one] at h1
  exact (hin.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by congr 1)).congr_deriv
    (mul_comm _ _)

theorem OMA.solution : type_of% @OMA.S_mo_252074.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Abelian theta heat equation on finite Fourier sums
    intro m coef freq z τ
    dsimp only
    have htau : HasDerivAt (fun t : ℂ => ∑ j : Fin m, coef j * thetaMode (freq j) z t)
        (∑ j : Fin m, coef j * (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * thetaMode (freq j) z τ)) τ :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_thetaMode_tau (freq j) z τ).const_mul (coef j)
    have hdz_fn : (fun s : ℂ => deriv (fun w : ℂ => ∑ j : Fin m, coef j * thetaMode (freq j) w τ) s) =
        fun s : ℂ => ∑ j : Fin m, coef j * (2 * Real.pi * Complex.I * (freq j : ℂ) * thetaMode (freq j) s τ) :=
      funext fun s => (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_thetaMode_z (freq j) s τ).const_mul (coef j)).deriv
    have hdzz : HasDerivAt
        (fun s : ℂ => ∑ j : Fin m, coef j * (2 * Real.pi * Complex.I * (freq j : ℂ) * thetaMode (freq j) s τ))
        (∑ j : Fin m, coef j * ((2 * Real.pi * Complex.I * (freq j : ℂ)) ^ 2 * thetaMode (freq j) z τ)) z := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h := ((hasDerivAt_thetaMode_z (freq j) z τ).const_mul (2 * Real.pi * Complex.I * (freq j : ℂ))).const_mul (coef j)
      have hval : coef j * (2 * Real.pi * Complex.I * (freq j : ℂ) *
          (2 * Real.pi * Complex.I * (freq j : ℂ) * thetaMode (freq j) z τ)) =
          coef j * ((2 * Real.pi * Complex.I * (freq j : ℂ)) ^ 2 * thetaMode (freq j) z τ) := by ring
      rwa [hval] at h
    rw [htau.deriv, hdz_fn, hdzz.deriv, Finset.mul_sum]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hpi, hI]
    ring_nf
  · -- (2) Projective flatness and scalar 1-form curvature shift
    intro m α φ ψ dφ dψ A B dA dB X
    refine ⟨?_, ?_⟩
    · simp
    · simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        smul_smul, sub_eq_add_neg, add_smul, neg_smul, mul_comm ψ φ]
      abel
  · -- (3) Atiyah algebra commutator [D(a₁,b₁), D(a₂,b₂)] = D(a₁a₂'-a₂a₁', a₁b₂'-a₂b₁')
    intro a₁ b₁ a₂ b₂ f x ha₁ ha₂ hb₁ hb₂ hf
    have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
    have hd_at : ∀ (a b : ℝ → ℂ), DifferentiableAt ℝ a x → DifferentiableAt ℝ b x →
        HasDerivAt (atiyahOp a b f)
          (deriv a x * deriv f x + a x * deriv (deriv f) x + deriv b x * f x + b x * deriv f x) x :=
      fun a b ha hb => by
        unfold atiyahOp
        have h := (ha.hasDerivAt.fun_mul (hf2 x).hasDerivAt).add (hb.hasDerivAt.fun_mul (hf1 x).hasDerivAt)
        have hval : deriv a x * deriv f x + a x * deriv (deriv f) x + (deriv b x * f x + b x * deriv f x) =
            deriv a x * deriv f x + a x * deriv (deriv f) x + deriv b x * f x + b x * deriv f x := by ring
        rwa [hval] at h
    change a₁ x * deriv (atiyahOp a₂ b₂ f) x + b₁ x * atiyahOp a₂ b₂ f x -
        (a₂ x * deriv (atiyahOp a₁ b₁ f) x + b₂ x * atiyahOp a₁ b₁ f x) = _
    rw [(hd_at a₂ b₂ ha₂ hb₂).deriv, (hd_at a₁ b₁ ha₁ hb₁).deriv]
    unfold atiyahOp
    ring
  · -- (4) Central-charge scaling Lie-algebra homomorphism
    intro c a₁ b₁ a₂ b₂ x hb₁ hb₂
    rw [deriv_const_mul (c / 2) hb₂, deriv_const_mul (c / 2) hb₁]
    ring
