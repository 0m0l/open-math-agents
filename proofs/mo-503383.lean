import OMAStatements.S_mo_503383
import Mathlib

open NormedSpace

lemma hasDerivAt_exp_neg_smul_const {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (x : A) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((-u) • x)) (exp ((-t) • x) * (-x)) t := by
  simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-x) t

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  let a : ℝ → A := fun t => exp (t • X)
  let b : ℝ → A := fun t => exp (t • Y)
  let c : ℝ → A := fun t => exp ((-t) • X)
  let d : ℝ → A := fun t => exp ((-t) • Y)
  have ha : ∀ t, HasDerivAt a (a t * X) t := fun t => hasDerivAt_exp_smul_const X t
  have hb : ∀ t, HasDerivAt b (b t * Y) t := fun t => hasDerivAt_exp_smul_const Y t
  have hc : ∀ t, HasDerivAt c (c t * (-X)) t := fun t => hasDerivAt_exp_neg_smul_const X t
  have hd : ∀ t, HasDerivAt d (d t * (-Y)) t := fun t => hasDerivAt_exp_neg_smul_const Y t
  let f : ℝ → A := fun t => a t * b t * c t * d t
  let f' : ℝ → A := fun t =>
    (((a t * X) * b t + a t * (b t * Y)) * c t + (a t * b t) * (c t * (-X))) * d t +
    (a t * b t * c t) * (d t * (-Y))
  have hf' : ∀ t, HasDerivAt f (f' t) t := fun t =>
    (((ha t).mul (hb t)).mul (hc t)).mul (hd t)
  have hderiv : deriv f = f' := funext fun t => (hf' t).deriv
  rw [show (fun t : ℝ => exp (t • X) * exp (t • Y) * exp ((-t) • X) * exp ((-t) • Y)) = f from rfl]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  have ha' : HasDerivAt (fun t => a t * X) (a 0 * X * X) 0 := (ha 0).mul_const X
  have hb' : HasDerivAt (fun t => b t * Y) (b 0 * Y * Y) 0 := (hb 0).mul_const Y
  have hc' : HasDerivAt (fun t => c t * (-X)) (c 0 * (-X) * (-X)) 0 := (hc 0).mul_const (-X)
  have hd' : HasDerivAt (fun t => d t * (-Y)) (d 0 * (-Y) * (-Y)) 0 := (hd 0).mul_const (-Y)
  have hf'' :=
    let h1 := (ha'.mul (hb 0)).add ((ha 0).mul hb')
    let h2 := (ha 0).mul (hb 0)
    let h3 := (h1.mul (hc 0)).add (h2.mul hc')
    let h4 := h2.mul (hc 0)
    (h3.mul (hd 0)).add (h4.mul hd')
  erw [hf''.deriv]
  simp only [Pi.add_apply, Pi.mul_apply, a, b, c, d, neg_zero, zero_smul, exp_zero, one_mul,
    mul_one]
  rw [two_smul]
  noncomm_ring
