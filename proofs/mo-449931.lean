import OMAStatements.S_mo_449931
import Mathlib

open OMA.S_mo_449931

theorem OMA.solution : type_of% @OMA.S_mo_449931.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Covariant d'Alembertian expansion and Lorenz gauge equivalence
    intro A φ x m hd
    have hexp : (∑ μ : Fin 4, (minkSign μ : ℂ) * covD A μ (covD A μ φ) x) =
        boxOp φ x + Complex.I * (lorenzDiv A x : ℂ) * φ x +
          2 * Complex.I * (∑ μ : Fin 4, (minkSign μ : ℂ) * (A μ x : ℂ) * pderivC μ φ x) -
          ((∑ μ : Fin 4, minkSign μ * (A μ x) ^ 2 : ℝ) : ℂ) * φ x := by
      have hterm : ∀ μ : Fin 4, covD A μ (covD A μ φ) x =
          pderivC μ (pderivC μ φ) x + Complex.I * (pderivR μ (A μ) x : ℂ) * φ x +
            2 * Complex.I * (A μ x : ℂ) * pderivC μ φ x - ((A μ x) ^ 2 : ℂ) * φ x := fun μ => by
        obtain ⟨hA, hφ, hdφ⟩ := hd μ
        have hAc : HasDerivAt (fun t : ℝ => (A μ (Function.update x μ t) : ℂ))
            ((pderivR μ (A μ) x : ℝ) : ℂ) (x μ) := by
          have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x μ) hA.hasDerivAt
          simpa [pderivR, Function.comp_def] using hc
        have hprod : HasDerivAt (fun t : ℝ => Complex.I * (A μ (Function.update x μ t) : ℂ) *
              φ (Function.update x μ t))
            (Complex.I * ((pderivR μ (A μ) x : ℂ) * φ (Function.update x μ (x μ)) +
              (A μ (Function.update x μ (x μ)) : ℂ) * pderivC μ φ x)) (x μ) := by
          have h := (hAc.fun_mul hφ.hasDerivAt).const_mul Complex.I
          have hfn : (fun t : ℝ => Complex.I * ((A μ (Function.update x μ t) : ℂ) * φ (Function.update x μ t))) =
              fun t : ℝ => Complex.I * (A μ (Function.update x μ t) : ℂ) * φ (Function.update x μ t) :=
            funext fun t => by ring
          rw [hfn] at h
          exact h
        have hupd : Function.update x μ (x μ) = x := Function.update_eq_self μ x
        rw [hupd] at hprod
        have hpd : pderivC μ (covD A μ φ) x =
            pderivC μ (pderivC μ φ) x +
              Complex.I * ((pderivR μ (A μ) x : ℂ) * φ x + (A μ x : ℂ) * pderivC μ φ x) := by
          unfold pderivC covD
          have hadd := hdφ.hasDerivAt.fun_add hprod
          have hfn : (fun t : ℝ => pderivC μ φ (Function.update x μ t) +
                Complex.I * (A μ (Function.update x μ t) : ℂ) * φ (Function.update x μ t)) =
              fun t : ℝ => pderivC μ φ (Function.update x μ t) +
                Complex.I * (A μ (Function.update x μ t) : ℂ) * φ (Function.update x μ t) := rfl
          have hup : ∀ t : ℝ, Function.update (Function.update x μ t) μ t = Function.update x μ t :=
            fun t => Function.update_idem t t x
          have hconv : (fun t : ℝ => pderivC μ (covD A μ φ) x) = _ := rfl
          -- Wait: covD A μ φ (update x μ t) has A μ (update x μ t), pderivC μ φ (update x μ t), φ (update x μ t)
          exact hadd.deriv
        unfold covD at hpd ⊢
        rw [hpd]
        linear_combination (A μ x : ℂ) ^ 2 * φ x * Complex.I_sq
      unfold boxOp lorenzDiv
      simp_rw [hterm]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    refine ⟨hexp, fun hdiv => ?_⟩
    rw [hexp, hdiv]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  · -- (2) U(1) gauge covariance
    intro A φ χ μ x hφ hχ
    have hupd : Function.update x μ (x μ) = x := Function.update_eq_self μ x
    have hχc : HasDerivAt (fun t : ℝ => -Complex.I * (χ (Function.update x μ t) : ℂ))
        (-Complex.I * (pderivR μ χ x : ℂ)) (x μ) := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x μ) hχ.hasDerivAt
      have h := (by simpa [pderivR, Function.comp_def] using hc :
        HasDerivAt (fun t : ℝ => (χ (Function.update x μ t) : ℂ)) (pderivR μ χ x : ℂ) (x μ)).const_mul (-Complex.I)
      exact h
    have hexp_d := hχc.cexp
    have hmul := hexp_d.fun_mul hφ.hasDerivAt
    rw [hupd] at hmul
    refine ⟨?_, ?_⟩
    · unfold covD pderivC
      have hd_eq : deriv (fun t : ℝ => Complex.exp (-Complex.I * (χ (Function.update x μ t) : ℂ)) *
            φ (Function.update x μ t)) (x μ) =
          Complex.exp (-Complex.I * (χ x : ℂ)) * (-Complex.I * (pderivR μ χ x : ℂ)) * φ x +
            Complex.exp (-Complex.I * (χ x : ℂ)) * pderivC μ φ x := hmul.deriv
      rw [hd_eq]; unfold pderivC; push_cast; ring
    · rw [map_mul]
      have hn : Complex.normSq (Complex.exp (-Complex.I * (χ x : ℂ))) = 1 := by
        have h : -Complex.I * (χ x : ℂ) = ((-(χ x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [hn, one_mul]
  · -- (3) Null form skew-symmetry and vanishing
    intro a b c d; unfold nullQ; exact ⟨by ring, by ring⟩
  · -- (4) 3D curl-potential null form expansion
    intro dB dφ; unfold nullQ; ring
