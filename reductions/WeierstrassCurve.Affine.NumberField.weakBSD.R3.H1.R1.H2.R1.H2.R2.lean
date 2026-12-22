import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2
-- Credit: @AssamTx

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2

open Filter MeasureTheory Set
open scoped Topology Asymptotics

/-- Mellin inversion on a right ray and decay at infinity for the gamma-smoothed coefficients. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    let f := mellinInv 4 (fun s : ℂ => Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s)
    LocallyIntegrableOn f (Ioi 0) ∧
    (∀ a : ℝ, f =O[atTop] (fun t : ℝ => t ^ (-a))) ∧
    ∀ x : ℝ, 4 < x → mellin f (x : ℂ) =
      Complex.Gamma x ^ Module.finrank ℚ K * E.LSeries x

/-- Rapid decay at zero of the same explicit inverse Mellin kernel. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 1 < Module.finrank ℚ K →
    let f := mellinInv 4 (fun s : ℂ => Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s)
    ∀ b : ℝ, f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro right left K _ _ _ E _ degree
  let f := mellinInv 4 (fun s : ℂ => Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s)
  obtain ⟨localInt, topDecay, inversion⟩ := right K E degree
  have entire : Differentiable ℂ (mellin f) := fun z =>
    mellin_differentiableAt_of_isBigO_rpow localInt (topDecay (z.re + 1)) (by linarith)
      (left K E degree (z.re - 1)) (by linarith)
  refine ⟨fun z => mellin f z * (Complex.Gamma z)⁻¹ ^ Module.finrank ℚ K, ?_, 4, ?_⟩
  · exact fun z => ((entire.mul (Complex.differentiable_one_div_Gamma.pow _)).analyticAt z).meromorphicAt
  · intro x hx
    have nz : Complex.Gamma (x : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      change 0 < x
      linarith)
    change mellin f (x : ℂ) * _ = _
    rw [show mellin f (x : ℂ) = _ from inversion x hx, inv_pow]
    rw [mul_comm (Complex.Gamma (x : ℂ) ^ _), mul_inv_cancel_right₀ (pow_ne_zero _ nz)]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R2
