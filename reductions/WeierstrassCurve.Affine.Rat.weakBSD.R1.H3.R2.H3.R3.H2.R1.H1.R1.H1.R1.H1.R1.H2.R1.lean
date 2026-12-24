import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ModularForms.LFunction

/-
The Fourier-series estimate reduces to the coefficient form of elliptic modularity and
cusp decay for the exponential $q$-series of an arithmetic cusp form. The latter
follows by combining Mathlib's strong functional-equation pair and $q$-expansion
theorems.
-/

open Asymptotics Filter MatrixGroups UpperHalfPlane
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- A width-one weight-two cusp form realizes the elliptic L-series coefficients.
This is the coefficient statement of elliptic modularity, also isolated in the
sibling Hecke–Mellin reduction. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The exponential series of a weight-two $q$-expansion at width one remains
bounded near zero. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (fun t : ℝ ↦ ∑' n : ℕ, (qExpansion 1 f).coeff n * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hmod hdecay E _
  obtain ⟨N, hN, f, hf⟩ := hmod E
  let : NeZero N := ⟨hN.ne'⟩
  have hperiod :
      (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  have hcoeff (n : ℕ) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f one_pos hperiod]
    · exact hf n hn
  exact ⟨0, zero_lt_one, by simpa only [hcoeff, neg_zero, Real.rpow_zero] using hdecay N f⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
