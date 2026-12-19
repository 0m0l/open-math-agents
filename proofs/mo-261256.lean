import OMAStatements.S_mo_261256
import Mathlib

open OMA.S_mo_261256
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261256.main) := by
  intro h
  let c : ℂ := 2 * Real.pi * Complex.I
  let g : ℝ → ℂ := fun x => Complex.exp ((x : ℂ) * c)
  have hs : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hp : Function.Periodic g 1 := by
    intro x
    simp [g, Complex.ofReal_add, add_mul, Complex.exp_add, c, Complex.exp_two_pi_mul_I]
  have hn : ∀ x, g x ≠ 0 := fun _ => Complex.exp_ne_zero _
  obtain ⟨z, hz⟩ := h g hs hp hn
  have hd (x : ℝ) : HasDerivAt g (g x * c) x := by
    have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
    simpa [g] using (hr.mul_const c).cexp
  have hf : (fun x => (g x)⁻¹ * deriv g x) = fun _ : ℝ => c := by
    funext x
    rw [(hd x).deriv, ← mul_assoc, inv_mul_cancel₀ (hn x), one_mul]
  unfold oddPairing at hz
  rw [hf, intervalIntegral.integral_const] at hz
  simp at hz
  have him := congrArg Complex.im hz
  simp [c, Complex.mul_im] at him
