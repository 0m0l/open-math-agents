import OMAStatements.S_mo_73538
import Mathlib

namespace OMA.P_mo_73538
open OMA.S_mo_73538

theorem key (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (fun i => x i + v i * t) p := by
  show Polynomial.evalRingHom t (MvPolynomial.eval₂ _ _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  show _ = MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => x i + v i * t) p
  congr 1
  · ext r; simp
  · funext i; simp

end OMA.P_mo_73538

open OMA.S_mo_73538 OMA.P_mo_73538 in
theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp a x hx y hy s t hs ht hst
  set q := linePolynomial p x (y - x) with hq
  have hd : deriv (fun u => q.eval u) = fun u => q.derivative.eval u := by
    funext u; exact Polynomial.deriv q
  have hc : ConvexOn ℝ Set.univ (fun u => q.eval u) := by
    apply convexOn_univ_of_deriv2_nonneg (Polynomial.differentiable q)
    · rw [hd]; exact Polynomial.differentiable _
    · intro u
      rw [Function.iterate_succ_apply, Function.iterate_one, hd]
      rw [Polynomial.deriv]
      exact hp _ _ u
  have h := hc.2 (Set.mem_univ 0) (Set.mem_univ 1) hs ht hst
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  simp only [hq, key] at h
  have e0 : (fun i => x i + (y - x) i * 0) = x := by funext i; simp
  have e1 : (fun i => x i + (y - x) i * 1) = y := by funext i; simp
  have et : (fun i => x i + (y - x) i * t) = s • x + t • y := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : s = 1 - t := by linarith
    subst this; ring
  rw [e0, e1, et] at h
  show MvPolynomial.eval (s • x + t • y) p ≤ a
  have hx' : MvPolynomial.eval x p ≤ a := hx
  have hy' : MvPolynomial.eval y p ≤ a := hy
  have hsa : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx' hs, mul_le_mul_of_nonneg_left hy' ht]
