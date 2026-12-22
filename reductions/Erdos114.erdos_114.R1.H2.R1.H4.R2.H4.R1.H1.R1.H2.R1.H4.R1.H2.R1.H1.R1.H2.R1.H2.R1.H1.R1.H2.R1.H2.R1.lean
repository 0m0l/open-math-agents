import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Universal length bound in degree nine, from the general-degree Möbius flow,
boundary mass bound, and length maximizer (Zhang `length_le_mobiusUniversalBound`).
The three hypotheses have the same text as those of the accepted step
`H4.R2.H3.R1.H1.R1.H3.R1.H1.R1`, so their proofs apply unchanged.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

/-- The Möbius polynomial flow (Zhang `exists_global_mobius_polynomial_flow`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) ∧
      ∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
        (((F β) ^ 2 % (F β).derivative).coeff j) β

/-- Boundary mass bound along the flow, keeping the first coefficient excess
(Zhang `mobius_boundary_mass_bound`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * ((F 0) ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- A length maximizer with critical values on the unit circle
(Zhang `exists_length_maximizer_on_unit_circle`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ q.coeff (n-1) = 0 ∧
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength q

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hflow hmass hmax Q hQ hdQ
  obtain ⟨q, hq, hdq, hcq, hcv, hm⟩ := hmax 9 (by norm_num)
  obtain ⟨F, hF0, hF, hder⟩ := hflow 9 (by norm_num) q hq hdq hcq (fun z hz => (hcv z hz).le)
  subst hF0
  have H := hmass 9 (by norm_num) F hF hder hcv _ (fun _ _ => rfl)
  exact (hm Q hQ hdQ).trans ((le_add_right (le_add_right le_rfl)).trans H)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
