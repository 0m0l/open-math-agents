import OMAStatements.S_mo_429367
import Mathlib

open Polynomial Matrix

/-- The derivative of the determinant along a curve with given entrywise derivatives. -/
theorem OMA.detDeriv429367 (n : ℕ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (B i j) t₀) :
    HasDerivAt (fun s => (M s).det)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ)
        * ∑ i, (∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j) • B (σ i) i) t₀ := by
  simp only [Matrix.det_apply']
  refine HasDerivAt.fun_sum fun σ _ => ?_
  refine HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_finsetProd fun i _ => h (σ i) i

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro n A B t hA
  obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = ((X : ℝ[X]) • B.map C + (A t).map C).det := ⟨_, rfl⟩
  have hev : ∀ u : ℝ, P.eval u = (A t + u • B).det := by
    intro u
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
    ring
  refine ⟨P, hev, ?_, ?_, ?_⟩
  · rw [hP]
    exact Polynomial.coeff_det_X_add_C_zero B (A t)
  · have h1 := OMA.detDeriv429367 n A B t hA
    have h2 := OMA.detDeriv429367 n (fun u => A t + u • B) B 0 (fun i j => by
      have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (A t i j)
      simpa using h3)
    have e : A t + (0 : ℝ) • B = A t := by simp
    simp only [e] at h2
    have hc : P.coeff 1 = (derivative P).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    have hfun : (fun u : ℝ => P.eval u) = fun u : ℝ => (A t + u • B).det := funext hev
    rw [hc, ← Polynomial.deriv, hfun, h1.deriv, h2.deriv]
  · have h4 := Polynomial.coeff_det_X_add_C_card B (A t)
    rw [Fintype.card_fin] at h4
    rw [hP]
    exact h4
