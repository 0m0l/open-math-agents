import OMAStatements.S_mo_252074
import Mathlib

namespace OMA_H_S

lemma hz (a b w : ℂ) : HasDerivAt (fun w => Complex.exp (a + b * w)) (Complex.exp (a + b * w) * b) w := by
  have h := (((hasDerivAt_id w).const_mul b).const_add a).cexp
  simpa using h

lemma ht (a b t : ℂ) : HasDerivAt (fun t => Complex.exp (a * t + b)) (Complex.exp (a * t + b) * a) t := by
  have h := (((hasDerivAt_id t).const_mul a).add_const b).cexp
  simpa using h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_252074.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m coef freq z τ
    dsimp only
    unfold OMA.S_mo_252074.thetaMode
    have h1 : HasDerivAt (fun t => ∑ j : Fin m, coef j * Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * t + 2 * Real.pi * Complex.I * (freq j : ℂ) * z))
        (∑ j : Fin m, coef j * (Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (freq j : ℂ) * z) * (Complex.I * Real.pi * (freq j : ℂ) ^ 2))) τ :=
      HasDerivAt.fun_sum fun j _ => (OMA_H_S.ht _ _ _).const_mul _
    have h2 : (fun s => deriv (fun w => ∑ j : Fin m, coef j * Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (freq j : ℂ) * w)) s)
        = fun s => ∑ j : Fin m, coef j * (Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (freq j : ℂ) * s) * (2 * Real.pi * Complex.I * (freq j : ℂ))) := by
      funext s
      exact (HasDerivAt.fun_sum fun j _ => (OMA_H_S.hz _ _ _).const_mul _).deriv
    have h3 : HasDerivAt (fun s => ∑ j : Fin m, coef j * (Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (freq j : ℂ) * s) * (2 * Real.pi * Complex.I * (freq j : ℂ))))
        (∑ j : Fin m, coef j * (Complex.exp (Complex.I * Real.pi * (freq j : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (freq j : ℂ) * z) * (2 * Real.pi * Complex.I * (freq j : ℂ)) * (2 * Real.pi * Complex.I * (freq j : ℂ)))) z :=
      HasDerivAt.fun_sum fun j _ => ((OMA_H_S.hz _ _ _).mul_const _).const_mul _
    rw [h1.deriv, h2, h3.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
  · intro m α φ ψ dφ dψ A B dA dB X
    constructor
    · simp
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_smul, smul_add, smul_smul]
      rw [mul_comm ψ φ]
      abel
  · intro a₁ b₁ a₂ b₂ f x ha1 ha2 hb1 hb2 hf
    have hf1 : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)) x
    have hf2 : DifferentiableAt ℝ (deriv f) x := by
      have : ContDiff ℝ (1+1) f := by simpa [one_add_one_eq_two] using hf
      exact ((contDiff_succ_iff_deriv.mp this).2.2.differentiable (by norm_num)) x
    have key : ∀ a b : ℝ → ℂ, DifferentiableAt ℝ a x → DifferentiableAt ℝ b x →
        deriv (OMA.S_mo_252074.atiyahOp a b f) x = deriv a x * deriv f x + a x * deriv (deriv f) x + (deriv b x * f x + b x * deriv f x) := by
      intro a b ha hb
      exact ((ha.hasDerivAt.mul hf2.hasDerivAt).add (hb.hasDerivAt.mul hf1.hasDerivAt)).deriv
    have k1 := key a₁ b₁ ha1 hb1
    have k2 := key a₂ b₂ ha2 hb2
    unfold OMA.S_mo_252074.atiyahOp at k1 k2 ⊢
    rw [k1, k2]
    ring
  · intro c a₁ b₁ a₂ b₂ x h1 h2
    rw [deriv_const_mul _ h2, deriv_const_mul _ h1]
    ring
